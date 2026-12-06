#!/usr/bin/env bash
# Complete CloakChain flow on a private Monero regtest chain:
#   hidden wallet (this repo, --e2e)  ->  public wallets (CloakChain Monero fork,
#   one monero-wallet-rpc per sender, --cloak-dir)  ->  chain  ->  cloakchain-scan
#   ->  hidden wallet of the recipient.
#
# Usage (from anywhere):
#   MONERO_BIN=~/projects/monero/build/release/bin script/e2e/run_regtest.sh
# Knobs (environment):
#   WORK            working directory, wiped at start      (default ~/cloak-e2e)
#   CARRIER_AMOUNT  atomic units per carrier transfer      (default 1 XMR -> 1-input carriers;
#                   ~50 XMR forces 2-input carriers: regtest coinbase outputs are ~35 XMR)
#   CARRIER_MODE    transfer (wallet picks inputs, prefers 2) or
#                   sweep-single (1-input, 2-output carriers)   (default transfer)
#   CONF            confirmations before the root          (default 10)
#   FEATURES        hidden-wallet cargo features           (default single-output,groth16)
#   DAEMON_PORT     monerod RPC port                       (default 18181)
#   E2E_ARGS        extra driver arguments, e.g. "--transport-only" for the
#                   transport alone (no proving, any FEATURES)
set -euo pipefail

REPO=$(cd "$(dirname "$0")/../.." && pwd)
MONERO_BIN=${MONERO_BIN:-$HOME/projects/monero/build/release/bin}
WORK=${WORK:-$HOME/cloak-e2e}
CARRIER_AMOUNT=${CARRIER_AMOUNT:-1000000000000}
CONF=${CONF:-10}
CARRIER_MODE=${CARRIER_MODE:-transfer}
FEATURES=${FEATURES:-single-output,groth16}
DAEMON_PORT=${DAEMON_PORT:-18181}

for b in monerod monero-wallet-rpc cloakchain-scan; do
  [ -x "$MONERO_BIN/$b" ] || { echo "missing $MONERO_BIN/$b (build the fork first)"; exit 1; }
done

rm -rf "$WORK"
mkdir -p "$WORK"
PIDS=()
cleanup() { for p in "${PIDS[@]}"; do kill "$p" 2>/dev/null || true; done; wait 2>/dev/null || true; }
trap cleanup EXIT

"$MONERO_BIN/monerod" --regtest --offline --fixed-difficulty 1 --non-interactive \
  --data-dir "$WORK/daemon" --rpc-bind-port "$DAEMON_PORT" --p2p-bind-port $((DAEMON_PORT - 1)) \
  --no-zmq --disable-dns-checkpoints --check-updates disabled --rpc-ssl disabled \
  --log-file "$WORK/monerod.log" --log-level 0 >/dev/null &
PIDS+=($!)

wait_rpc() { # host:port method
  for _ in $(seq 120); do
    if curl -s -X POST "http://$1/json_rpc" -H 'Content-Type: application/json' \
         -d "{\"jsonrpc\":\"2.0\",\"id\":\"0\",\"method\":\"$2\"}" | grep -q '"result"'; then return 0; fi
    sleep 1
  done
  echo "RPC $1 did not come up"; exit 1
}
wait_rpc "127.0.0.1:$DAEMON_PORT" get_block_count

WALLET_ARGS=()
port=$((DAEMON_PORT + 10))
for p in genesis alice bob; do
  mkdir -p "$WORK/$p/cloak" "$WORK/wallets/$p"
  "$MONERO_BIN/monero-wallet-rpc" --wallet-dir "$WORK/wallets/$p" --rpc-bind-port "$port" \
    --disable-rpc-login --daemon-address "127.0.0.1:$DAEMON_PORT" --trusted-daemon \
    --allow-mismatched-daemon-version --rpc-ssl disabled --daemon-ssl disabled \
    --cloak-dir "$WORK/$p/cloak" --cloak-confirmations "$CONF" \
    --log-file "$WORK/$p/wallet-rpc.log" --log-level 1 >/dev/null &
  PIDS+=($!)
  wait_rpc "127.0.0.1:$port" get_version
  WALLET_ARGS+=(--wallet-rpc "$p=127.0.0.1:$port")
  port=$((port + 1))
done

cd "$REPO"
RUST_LOG=info cargo run --release --locked -p cloakkchain-script --features "$FEATURES" -- \
  --e2e --regtest --e2e-work "$WORK" --scan-bin "$MONERO_BIN/cloakchain-scan" \
  --daemon "127.0.0.1:$DAEMON_PORT" "${WALLET_ARGS[@]}" \
  --confirmations "$CONF" --carrier-amount "$CARRIER_AMOUNT" --carrier-mode "$CARRIER_MODE" ${E2E_ARGS:-} 2>&1 | tee "$WORK/e2e.log"
