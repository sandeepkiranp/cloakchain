#!/usr/bin/env bash
# Reproduces the paper's evaluation (see ARTIFACT-APPENDIX.md).
#
#   artifact/run.sh quick        # ~20 min on 8 cores: every claim at reduced scale
#   artifact/run.sh full         # ~85 min on 8 cores: every number in the paper, plus a GM17 check
#   artifact/run.sh <stage>...   # individual stages, e.g. "artifact/run.sh bench grid"
#
# Stages:
#   test       unit tests (transport, ring signatures, hidden wallet) and a constraint check
#   bench      per-candidate receiver cost, sender cost              -> Session Overhead
#   transport  918 B and 1371 B payloads over 1- and 2-input carriers -> Table 2b, Fig. 5 (public)
#   e2e        hidden wallet -> public wallet -> chain -> recipient, 2-input carriers
#   e2e1       the same with 1-input carriers                          (full only)
#   grid1      spend proof, 1 input / 1 output                         -> Table 1 row 1 (quick)
#   grid       spend proofs, all four shapes                           -> Table 1, Fig. 5 (hidden)
#   copies     fold proofs for 1, 50 and 100 duplicate serial numbers  -> Table 2a
#   state      wallet state and replay cost                            -> Session Overhead
#   gm17       one spend proof with GM17 instead of Groth16             (full only; functional check)
#   report     compare every log with the paper                        -> results/<run>/report.md
#
# Environment: MONERO_BIN (default: the submodule build, or $HOME/monero/build/release/bin),
# RESULTS (default results/<date>-<time>).
set -euo pipefail

REPO=$(cd "$(dirname "$0")/.." && pwd)
cd "$REPO"
if [ -z "${MONERO_BIN:-}" ]; then
  for d in "$REPO/monero/build/release/bin" "$HOME/monero/build/release/bin"; do
    [ -x "$d/cloakchain-scan" ] && MONERO_BIN=$d && break
  done
fi
: "${MONERO_BIN:?build the Monero fork first (see ARTIFACT-APPENDIX.md) or set MONERO_BIN}"
MONERO_BUILD=$(cd "$MONERO_BIN/.." && pwd)
RESULTS=${RESULTS:-$REPO/results/$(date +%Y%m%d-%H%M)}
mkdir -p "$RESULTS"
export MONERO_BIN
# In Docker the logs are written as root; hand them to the owner of the mounted results directory.
[ "$(id -u)" = 0 ] && trap 'chown -R --reference="$(dirname "$RESULTS")" "$RESULTS" 2>/dev/null || true' EXIT

case "${1:-quick}" in
  quick) STAGES="test bench transport e2e grid1 state report" ;;
  full)  STAGES="test bench transport e2e e2e1 grid copies state gm17 report" ;;
  *)     STAGES="$*" ;;
esac

log() { echo; echo "=== $(date +%T) $* ==="; }
prove() { # features, log name, driver args...
  local feat=$1 name=$2; shift 2
  RUST_LOG=info cargo run --release --locked -p cloakkchain-script --features "$feat" -- "$@" 2>&1 | tee "$RESULTS/$name.log"
}
regtest() { # log name, then environment assignments for run_regtest.sh
  local name=$1; shift
  env WORK="$HOME/cloak-$name" "$@" "$REPO/script/e2e/run_regtest.sh" >/dev/null 2>&1 || { echo "  $name FAILED, see $RESULTS/$name.log"; }
  cp "$HOME/cloak-$name/e2e.log" "$RESULTS/$name.log" 2>/dev/null || echo "  no log for $name"
  tail -n 12 "$RESULTS/$name.log" 2>/dev/null || true
}

{
  echo "machine: $(nproc) cores, $(free -g | awk '/Mem:/{print $2}') GB RAM, $(grep -m1 'model name' /proc/cpuinfo | cut -d: -f2)"
  echo "cloakchain: $(git -C "$REPO" rev-parse --short HEAD 2>/dev/null || echo "${CLOAKCHAIN_COMMIT:-unknown}")"
  echo "monero: $(git -C "$REPO/monero" rev-parse --short HEAD 2>/dev/null || echo "${MONERO_COMMIT:-unknown}")"
  echo "stages: $STAGES"
} | tee "$RESULTS/machine.txt"

for stage in $STAGES; do
  case $stage in
    test)
      log "unit tests"
      "$MONERO_BUILD/tests/unit_tests/unit_tests" --gtest_filter='cloakchain.*:ringct.*' 2>&1 | tee "$RESULTS/unit.log" | grep -E "^\[  (PASSED|FAILED)" || true
      cargo test --release --locked -p cloakkchain-lib 2>&1 | tee "$RESULTS/lib-tests.log" | grep -E "^test result" || true
      prove groth16 execute --execute | tail -n 3 || true ;;
    bench)
      log "cloakchain-scan bench"
      "$MONERO_BIN/cloakchain-scan" bench --n 50000 | tee "$RESULTS/bench.log" ;;
    transport)
      log "transport only, 2-input carriers"
      regtest transport-transfer FEATURES=groth16 CARRIER_MODE=transfer DAEMON_PORT=18381 E2E_ARGS=--transport-only
      log "transport only, 1-input carriers"
      regtest transport-sweep FEATURES=groth16 CARRIER_MODE=sweep-single DAEMON_PORT=18481 E2E_ARGS=--transport-only ;;
    e2e)
      log "end to end, 2-input carriers"
      regtest e2e-transfer CARRIER_MODE=transfer DAEMON_PORT=18181 ;;
    e2e1)
      log "end to end, 1-input carriers"
      regtest e2e-sweep CARRIER_MODE=sweep-single DAEMON_PORT=18281 ;;
    grid1)
      log "Table 1, 1 input / 1 output"
      prove groth16,single-output grid-1in-1out --grid-cell | grep -A 8 "Proof Statistics" || true ;;
    grid)
      for shape in "single-output:1in-1out" ":1in-2out" "two-inputs,single-output:2in-1out" "two-inputs:2in-2out"; do
        feat=${shape%%:*}; name=${shape##*:}
        log "Table 1, $name"
        prove "groth16${feat:+,$feat}" "grid-$name" --grid-cell | grep -A 10 "Proof Statistics" || true
      done ;;
    copies)
      for n in 1 50 100; do
        log "Table 2a, $n duplicate serial number(s)"
        prove groth16 "copies-$n" --prove --copies "$n" | grep -E "^Fold|^Wrap fold|^TOTAL" || true
      done ;;
    state)
      log "state benchmark"
      prove groth16 state-bench --state-bench | tail -n 16 || true ;;
    gm17)
      # The security analysis relies on GM17; the paper's numbers use Groth16. This
      # builds without the groth16 feature, so it compiles the GM17 prover first.
      log "GM17 spend proof, 1 input / 1 output"
      prove single-output gm17-1in-1out --grid-cell | grep -A 8 "Proof Statistics" || true ;;
    report)
      log "report"
      python3 "$REPO/artifact/report.py" "$RESULTS" ;;
    *) echo "unknown stage $stage"; exit 1 ;;
  esac
done
echo; echo "results: $RESULTS"
