#!/usr/bin/env bash
# Every measurement behind the paper's Evaluation, on a fresh machine (the paper's
# numbers are from an AWS c7a.2xlarge: 8 cores, 16 GiB). Ubuntu 22.04/24.04.
#
#   git clone -b gm17-port https://github.com/sandeepkiranp/cloakchain.git
#   MONERO_REPO=https://github.com/<account>/monero.git cloakchain/script/e2e/aws_all.sh
#
# Stages (run a subset with STAGES="monero e2e"):
#   deps     apt packages, rustup, a 16 GB swap file
#   monero   clone + build the CloakChain Monero fork (branch cloakchain-datahide)
#   unit     transport unit tests                       -> correctness
#   bench    cloakchain-scan bench                      -> Session Overhead (per-candidate check)
#   e2e      full flow, 2-input carriers                -> Table 2b (2in,2out row), Fig. 5 public bars
#   e2e1     full flow, 1-input carriers (sweep_single)  -> Table 2b (1in,2out row), Fig. 5 public bars
#   grid     --grid-cell for the four spend shapes      -> Table 1
#   copies   --prove --copies 1 / 50 / 100              -> Table 2a
#   state    --state-bench                              -> Session Overhead (keys, B/slot, ms/slot)
#
# Everything goes to $RESULTS (default ~/cloak-results/<date>); summary.txt at the end.
set -euo pipefail

REPO=$(cd "$(dirname "$0")/../.." && pwd)
STAGES=${STAGES:-"deps monero unit bench e2e e2e1 grid copies state"}
MONERO_REPO=${MONERO_REPO:-}
MONERO_DIR=${MONERO_DIR:-$HOME/monero}
MONERO_BRANCH=${MONERO_BRANCH:-cloakchain-datahide}
JOBS=${JOBS:-4}
RESULTS=${RESULTS:-$HOME/cloak-results/$(date +%Y%m%d-%H%M)}
mkdir -p "$RESULTS"
want() { [[ " $STAGES " == *" $1 "* ]]; }
log() { echo; echo "=== $* ===" | tee -a "$RESULTS/summary.txt"; }
cargo_run() { # features, log name, args...
  local feat=$1 name=$2; shift 2
  (cd "$REPO" && RUST_LOG=info cargo run --release -p cloakkchain-script --features "$feat" -- "$@") 2>&1 | tee "$RESULTS/$name.log"
}

{
  echo "machine: $(nproc) cores, $(free -g | awk '/Mem:/{print $2}') GB RAM"
  grep -m1 "model name" /proc/cpuinfo || true
  echo "cloakchain: $(git -C "$REPO" rev-parse --short HEAD)"
} | tee "$RESULTS/summary.txt"

if want deps; then
  log "deps"
  sudo apt-get update
  sudo apt-get install -y build-essential cmake pkg-config git curl \
    libssl-dev libzmq3-dev libunbound-dev libsodium-dev libunwind8-dev liblzma-dev \
    libreadline-dev libexpat1-dev libpgm-dev libhidapi-dev libusb-1.0-0-dev \
    libprotobuf-dev protobuf-compiler libudev-dev libgtest-dev ccache python3 \
    libboost-chrono-dev libboost-date-time-dev libboost-filesystem-dev libboost-locale-dev \
    libboost-program-options-dev libboost-regex-dev libboost-serialization-dev \
    libboost-system-dev libboost-thread-dev
  command -v cargo >/dev/null || { curl -sSf https://sh.rustup.rs | sh -s -- -y; }
  if ! swapon --show | grep -q .; then
    sudo fallocate -l 16G /swapfile && sudo chmod 600 /swapfile && sudo mkswap /swapfile && sudo swapon /swapfile
  fi
fi
[ -f "$HOME/.cargo/env" ] && source "$HOME/.cargo/env"

MONERO_BIN=$MONERO_DIR/build/release/bin
if want monero; then
  log "monero ($MONERO_BRANCH)"
  if [ ! -d "$MONERO_DIR/.git" ]; then
    [ -n "$MONERO_REPO" ] || { echo "set MONERO_REPO to your fork's URL"; exit 1; }
    git clone -b "$MONERO_BRANCH" "$MONERO_REPO" "$MONERO_DIR"
  fi
  git -C "$MONERO_DIR" fetch origin && git -C "$MONERO_DIR" checkout "$MONERO_BRANCH" && git -C "$MONERO_DIR" pull
  git -C "$MONERO_DIR" submodule update --init --force
  echo "monero: $(git -C "$MONERO_DIR" rev-parse --short HEAD)" | tee -a "$RESULTS/summary.txt"
  mkdir -p "$MONERO_DIR/build/release"
  (cd "$MONERO_DIR/build/release" && cmake -D CMAKE_BUILD_TYPE=Release -D BUILD_TESTS=ON ../.. \
    && nice make -j"$JOBS" cloakchain_scan daemon wallet_rpc_server simplewallet unit_tests) 2>&1 | tee "$RESULTS/monero-build.log" | tail -3
fi

if want unit; then
  log "transport unit tests"
  "$MONERO_DIR/build/release/tests/unit_tests/unit_tests" --gtest_filter='cloakchain.*:ringct.*' 2>&1 \
    | tee "$RESULTS/unit.log" | grep -E "PASSED|FAILED" | tee -a "$RESULTS/summary.txt"
fi

if want bench; then
  log "cloakchain-scan bench"
  "$MONERO_BIN/cloakchain-scan" bench --n 50000 | tee "$RESULTS/bench.log" | tee -a "$RESULTS/summary.txt"
fi

if want e2e; then
  log "e2e, transfer carriers (wallet prefers 2 inputs)"
  WORK=$HOME/cloak-e2e MONERO_BIN=$MONERO_BIN CARRIER_MODE=transfer "$REPO/script/e2e/run_regtest.sh" >/dev/null 2>&1 || true
  cp "$HOME/cloak-e2e/e2e.log" "$RESULTS/e2e-transfer.log"
  cut -d' ' -f3 "$HOME/cloak-e2e/carol/scan/candidates.txt" | uniq -c | awk '{print $1/2}' | sort | uniq -c \
    | awk '{print "  carriers with " $2 " input(s): " $1}' > "$RESULTS/e2e-transfer-inputs.txt"
  sed -n '/Public transport/,$p' "$RESULTS/e2e-transfer.log" | tee -a "$RESULTS/summary.txt"
  grep -E "accepted coin|End of chain" "$RESULTS/e2e-transfer.log" | tee -a "$RESULTS/summary.txt"
fi

if want e2e1; then
  log "e2e, sweep_single carriers (1 input, 2 outputs)"
  WORK=$HOME/cloak-e2e1 MONERO_BIN=$MONERO_BIN CARRIER_MODE=sweep-single DAEMON_PORT=18281 "$REPO/script/e2e/run_regtest.sh" >/dev/null 2>&1 || true
  cp "$HOME/cloak-e2e1/e2e.log" "$RESULTS/e2e-sweep.log"
  sed -n '/Public transport/,$p' "$RESULTS/e2e-sweep.log" | tee -a "$RESULTS/summary.txt"
  grep -E "accepted coin|End of chain" "$RESULTS/e2e-sweep.log" | tee -a "$RESULTS/summary.txt"
fi

if want grid; then
  for shape in "single-output:1in,1out" ":1in,2out" "two-inputs,single-output:2in,1out" "two-inputs:2in,2out"; do
    feat=${shape%%:*}; name=${shape##*:}
    log "Table 1 grid cell $name"
    cargo_run "groth16${feat:+,$feat}" "grid-${name/,/-}" --grid-cell >/dev/null
    grep -A 12 "Proof Statistics" "$RESULTS/grid-${name/,/-}.log" | tee -a "$RESULTS/summary.txt"
  done
fi

if want copies; then
  for n in 1 50 100; do
    log "Table 2a: --prove --copies $n"
    cargo_run groth16 "copies-$n" --prove --copies "$n" >/dev/null
    grep -E "^Fold|^Wrap fold|^TOTAL" "$RESULTS/copies-$n.log" | tee -a "$RESULTS/summary.txt"
  done
fi

if want state; then
  log "Session Overhead: --state-bench"
  cargo_run groth16 state-bench --state-bench >/dev/null
  tail -20 "$RESULTS/state-bench.log" | tee -a "$RESULTS/summary.txt"
fi

log "done: $RESULTS"
