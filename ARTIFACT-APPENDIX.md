# Artifact Appendix

Paper title: **Plausibly Deniable Payments over Public Blockchains under Coercion**

Requested Badge(s):
  - [x] **Available**
  - [x] **Functional**
  - [x] **Reproduced**

## Description

Paper: *Plausibly Deniable Payments over Public Blockchains under Coercion*.
Proceedings on Privacy Enhancing Technologies (PoPETs), 2027.

The artifact is the complete implementation evaluated in the paper:

- **Hidden wallet** (this repository): hidden transfers proven with recursive zk-SNARKs (Groth16
  or GM17) over the MNT4-753/MNT6-753 curve cycle, with Poseidon commitments and Merkle
  accumulators (paper §5, §7.1, Appendices F–H).
- **Public wallet** (submodule [`monero/`](monero), a fork of Monero): the covert transport
  DataHide/DataRecover, which embeds a hidden transaction in the free responses of ordinary CLSAG
  ring signatures, and the receiver `cloakchain-scan` (paper §7.2, Appendix B).
- **Evaluation harness** (`artifact/`, `script/`): one script that runs every experiment of the
  paper's §9 on a private Monero chain, and a report that compares each result with the paper.

### Security/Privacy Issues and Ethical Concerns

None for the evaluator's machine. The experiments run inside a Docker container and start a
**private, offline** Monero chain (`monerod --regtest --offline`) with wallets bound to
`127.0.0.1` (ports 18180–18500 inside the container). They use no real funds, contact no Monero
network, and disable no security mechanism. Mining on the private chain uses fixed difficulty 1
and costs negligible CPU. There are no human subjects.

## Basic Requirements

### Hardware Requirements

1. **Minimal hardware:** an x86-64 machine. The quick run needs 8 GB of RAM (build with
   `--build-arg JOBS=2`). The full run needs **16 GB of RAM**: a 2-input spend proof peaks at
   5.3 GB. No special hardware is needed.
2. **Hardware used for the paper:** an AWS `c7a.2xlarge` instance: AMD EPYC 9R14, 8 vCPUs
   (1 thread per core), 16 GiB RAM, Ubuntu 22.04. The paper's times and memory figures come from
   this machine, and the 5% reproduction tolerance applies on it. The instance can be rented on
   demand.
3. **Reduced-scale option:** `artifact/run.sh quick` covers every claim with one proof shape and
   one end-to-end run (see Experiments).

### Software Requirements

1. **OS:** any Linux host that runs Docker. The container is Ubuntu 22.04, pinned by digest in
   `artifact/Dockerfile`.
2. **OS packages:** installed by the Dockerfile from the Ubuntu 22.04 archive: GCC 11, CMake 3.22,
   Boost 1.74, OpenSSL 3, libsodium, ZeroMQ, libunbound, Python 3.10.
3. **Container runtime:** Docker Engine (tested with recent versions; 20.10 or later).
4. **Compilers:** Rust 1.96.0 (pinned in `rust-toolchain` and the Dockerfile); GCC 11 for the
   Monero fork.
5. **Dependencies:** Rust crates pinned in `Cargo.lock` (built with `--locked`); the Monero fork
   and its own submodules pinned as git submodule commits.
6. **ML models:** none.
7. **Datasets:** none. All inputs are generated: coins and keys by the driver, payloads
   deterministically, and the public chain by the private regtest daemon.

### Estimated Time and Storage Consumption

Estimated for an 8-core, 16 GB machine like the paper's.

| Step | Human time | Compute time | Disk |
|---|---|---|---|
| Clone and `docker build` | 5 min | 45–60 min (Monero fork about 35 min at 4 jobs) | about 2.5 GB image |
| `artifact/run.sh quick` | 5 min | about 20 min | under 3 GB |
| `artifact/run.sh full` | 5 min | about 80 min | under 6 GB |

Each experiment's time is listed under Experiments.

## Environment

### Accessibility

All components are reachable from this repository: the hidden wallet and harness are here, and
the public wallet is the git submodule `monero/`, a Monero fork in the same GitHub account.
Both repositories are public. The hidden wallet is under the MIT license (`LICENSE-MIT`); the
Monero fork keeps Monero's BSD 3-clause license.

- Hidden wallet and harness: https://github.com/sandeepkiranp/cloakchain/tree/gm17-port
- Public wallet (submodule): https://github.com/sandeepkiranp/monero/tree/cloakchain-datahide

The evaluated version is tagged `popets27-artifact-v2` in both repositories (cloakchain commit
`79ddd68`, Monero fork commit `b7e68d1d3`) and archived on Zenodo:

- Hidden wallet and harness: https://doi.org/10.5281/zenodo.25606967
- Public wallet: https://doi.org/10.5281/zenodo.25606939

The cloakchain tag `popets27-artifact-v3` has the same code and harness as v2. It only adds
documentation notes to this appendix and the README, and it pins the same Monero commit. It is
archived at https://doi.org/10.5281/zenodo.25618060.

The cloakchain archive does not contain the Monero fork (Zenodo's GitHub archives omit
submodules); the fork is archived separately, as above.

**Checking which version a run used.** Every run prints the commits the image was built from,
at the top of the console output and in `results/<run>/machine.txt`. A v2 run prints
`monero: b7e68d1d3` and `cloakchain: 79ddd68`. A v3 run prints the v3 commit instead, and
`git diff --stat 79ddd68 popets27-artifact-v3` lists only `ARTIFACT-APPENDIX.md` and
`README.md`. Commit `0b72116` is the first evaluated version (v1). Its quick run skips the
`state` stage and measures each verification once, not as the median of 15 calls. If a run
prints `0b72116` or `unknown`, rebuild the image from the tag with the two build arguments
below.

### Set Up the Environment

```bash
git clone --recursive -b popets27-artifact-v3 https://github.com/sandeepkiranp/cloakchain cloakchain
cd cloakchain
git submodule update --init --recursive     # the Monero fork and its own submodules
docker build -f artifact/Dockerfile -t cloakchain-artifact \
  --build-arg CLOAKCHAIN_COMMIT=$(git rev-parse --short HEAD) \
  --build-arg MONERO_COMMIT=$(git -C monero rev-parse --short HEAD) .
```

The two build arguments only record which commits the image was built from; every run prints
them. On a machine with 8 GB of RAM, add `--build-arg JOBS=2` to `docker build`. The build ends with
`Successfully tagged cloakchain-artifact:latest` (or `naming to docker.io/library/cloakchain-artifact`).
Rootless Podman works too: use `podman build` and `podman run` with the same arguments (the
Dockerfile already sets the apt option a single-uid user namespace needs).

### Testing the Environment

```bash
mkdir -p results
docker run --rm -it -v "$PWD/results:/artifact/results" cloakchain-artifact artifact/run.sh test bench
```

This takes about 5 minutes. Expected output:

```
=== unit tests ===
[  PASSED  ] 144 tests.
test result: ok. ...                         (hidden-wallet library tests)
--execute: checking GenesisSpendCircuit's constraints only (no proving)
  constraints: ...
  satisfied:   true
=== cloakchain-scan bench ===
candidate check (not addressed to us): 0.19 ms per candidate (n=50000, false accepts=0)
...
```

The 144 unit tests cover the covert transport (scalar lifts, Elligator-2 key agreement, root
authentication, data nodes, and an end-to-end run over real CLSAG signing and verification) and
Monero's ring signatures, which check that the signing hook leaves ordinary signing unchanged.

## Artifact Evaluation

### Main Results and Claims

#### Main Result 1: Spend proof cost (Table 1, abstract)

For each hidden-transaction shape (1 or 2 inputs, 1 or 2 outputs), the spend proof has the
constraint count, generation time, verification time, proof size, published size and peak memory
of Table 1. Proofs are a constant 380 bytes and verify in under 55 ms, while generation takes
40–83 s and grows with the number of inputs: a second input doubles it (2.05×), and a second
output adds about 1% (§9 "Results").

#### Main Result 2: Duplicate serial numbers (Table 2a)

A recipient proves copies of a serial number harmless with fold proofs of up to 64 copies each:
1 and 50 copies need one fold proof, and 100 copies need two, at a constant cost per fold proof
(§9 "Duplicate serial numbers").

#### Main Result 3: Carriers per hidden transaction (Table 2b, abstract)

A 918-byte (1-in/1-out) hidden transaction needs 6 public transactions with 1 input or 4 with
2 inputs; a 1371-byte (2-in/2-out) one needs 8 or 5. Overall, 4 to 8 carriers (§9, Appendix B.5).

#### Main Result 4: Transaction generation time (Fig. 5)

A CloakChain public transaction takes as long as a vanilla one (about 0.35 s with 1 input and
0.45 s with 2), since embedding adds under 1 ms. A hidden transaction takes 40.4 s with 1 input
and 82.7 s with 2 (§9, Fig. 5).

#### Main Result 5: Session overhead (§9 "Session Overhead")

The proving keys take 529 MB, the hidden state grows by 475 B per history slot, replaying a slot
costs 7.6 ms on 8 cores, and checking a candidate for a payment costs 0.19 ms.

#### Main Result 6: Complete system (§7)

Hidden transactions travel hidden wallet → public wallet → Monero chain → recipient's scanner →
recipient's hidden wallet, which verifies the proof and accepts the coin. The transport delivers
every payload byte for byte, and no cover candidate is accepted.

### Experiments

All experiments are stages of `artifact/run.sh`, run inside the container:

```bash
docker run --rm -it -v "$PWD/results:/artifact/results" cloakchain-artifact artifact/run.sh quick   # or: full
```

Each stage writes a log to `results/<date>-<time>/`. The final `report` stage compares every value
with the paper and writes `report.md`: exact values (constraint counts, sizes, carrier and
fold-proof counts) must match, and times and memory must be within 5% on the paper's hardware.
A value as printed in the paper stands for the interval its last digit implies (0.19 ms means
0.185 to 0.195 ms), and the 5% tolerance applies to that interval.

On other hardware the report also does the following. It measures the machine's **slowdown**:
the median ratio of measured to paper times, computed separately for proving and for
verification, which scale differently. It then re-checks every time that misses 5% on the
absolute clock at that speed, so a row reads, e.g., "differs by +210%; within 5% at this
machine's speed (3.10x)". It also checks the paper's **relative claims**, which hold on any
machine: 2-in vs. 1-in generation time, the cost of a second output, and 50 and 100 vs. 1
duplicate serial numbers. Verification is the median of 15 calls per proof; each call also
prepares the verifying key, and its pairings use every core.
**Quick vs. full.** The quick run skips four stages, and `report.md` lists their rows as
`not run`. This is intended, not a failure:

| Stage skipped in `quick` | Rows reported as `not run` |
|---|---|
| `grid` (only `grid1` runs) | Table 1 rows for 2-in/1-out, 1-in/2-out and 2-in/2-out; Fig. 5 hidden-wallet bars; the ratio rows 2-in vs. 1-in and the second output |
| `copies` | Table 2a (1, 50 and 100 duplicates), fold peak memory, and the ratio rows for 50 and 100 vs. 1 |
| `gm17` | "GM17 spend proof proved and verified" |
| `e2e1` | none: the end-to-end row with 1-input carriers is simply absent, and Table 2b's 1-input carrier counts still come from `transport` |

The quick run includes `state`: state per history slot, replay per slot and proving-key size. In
v1, `state` ran only in the full run, so v1's quick report lists those rows as `not run` too.

Single stages can be run as `artifact/run.sh <stage> ... report`; for the report to find their
logs, pass the same directory with `-e RESULTS=/artifact/results/<dir>`.

#### Experiment 1: Unit tests and constraint check (stage `test`)
- Time: about 1 compute-minute
- Supports: Main Result 6
- Expected: all transport and ring-signature unit tests pass; the hidden-wallet library tests
  pass; the genesis circuit's constraints are satisfied.

#### Experiment 2: Per-candidate cost (stage `bench`)
- Time: under 1 compute-minute
- Supports: Main Results 4 and 5
- Expected: the candidate check costs about 0.19 ms with 0 false accepts, and the sender's extra
  work per 918-byte payload is under 1 ms.

#### Experiment 3: Public transport (stage `transport`)
- Time: about 2 compute-minutes (two runs)
- Supports: Main Results 3, 4 and 6
- Starts a private chain and sends pseudo-random 918-byte and 1371-byte payloads through the
  public wallet, once with 2-input carriers (`transfer`) and once with 1-input carriers
  (`sweep_single`). The recipient's `cloakchain-scan` must recover each payload byte for byte.
- Expected: carriers 6/8 (1-input) and 4/5 (2-input) for 918/1371 bytes; vanilla and carrier
  transactions take the same time (Fig. 5 public bars).
- The table's `Scan` and `Candidates` columns give the wall time of the recipient's walk over the
  chain via RPC (mostly fetching blocks from the daemon) and the candidates it checked. They are
  not paper numbers; the per-candidate cost itself is Experiment 2's.

#### Experiment 4: End-to-end flow (stages `e2e`, and `e2e1` in the full run)
- Time: about 8 compute-minutes per run
- Supports: Main Results 3, 4 and 6
- Genesis mints a coin to Alice, Alice pays Bob, and Bob pays Carol, all as 1-input/1-output
  hidden transactions. Every proof is real, and every entry travels through the public wallet,
  the chain and the scanner before the recipient verifies and accepts it.
- Expected: three coins accepted, 4 carriers per hidden transaction with 2-input carriers (`e2e`)
  and 6 with 1-input carriers (`e2e1`), and Table 1's 1-in/1-out numbers in the proof table.

#### Experiment 5: Spend proofs (stage `grid1` in the quick run, `grid` in the full run)
- Time: about 4 compute-minutes per 1-input shape and 7 per 2-input shape (the full run does
  all four, about 22 minutes)
- Supports: Main Results 1 and 4
- Proves a spend for each shape with Groth16, in a subprocess that reports its own peak memory.
- Expected: Table 1, row by row.

#### Experiment 6: Fold proofs (stage `copies`, full run only)
- Time: about 23 compute-minutes
- Supports: Main Result 2
- Runs the whole proof chain with 1, 50 and 100 copies of Alice's serial number ordered before
  her transaction; Bob folds them before spending.
- Expected: 1, 1 and 2 fold proofs; total fold-and-wrap time 87.8, 87.9 and 175.8 s.

#### Experiment 7: Wallet state (stage `state`, quick and full runs)
- Time: about 6 compute-minutes
- Supports: Main Result 5
- Replays 20,000 fresh history slots in parallel (checked against a sequential replay) and
  measures the persisted state per slot and the size of the proving keys.
- Expected: 475 B per slot, about 7.6 ms per slot on 8 cores, proving keys 529 MB.

#### Experiment 8: GM17 (stage `gm17`, full run only)
- Time: about 10 compute-minutes, including compiling the GM17 prover
- Supports: §7.1 (the security analysis relies on GM17; the paper's numbers use Groth16)
- Sets up all four circuits with GM17 and proves and verifies one 1-input/1-output spend, the
  same steps as Experiment 5 without the `groth16` feature.
- Expected: the report's "GM17 spend proof proved and verified" row reads `yes`. The paper gives
  no GM17 numbers, so this is a functional check only.

## Limitations

- **Timing depends on hardware.** Constraint counts, sizes and carrier and fold-proof counts are
  exact on any machine. Times and memory reproduce within 5% only on hardware like the paper's
  (8-core AMD EPYC 9R14, 16 GB); on other machines they scale with CPU speed. The report then
  re-checks each time at the machine's own speed and checks the paper's ratios (see
  Experiments). Verification depends on the core count as well as on clock speed, because its
  pairings use every core. On a 4-core VM, expect roughly 1.5–2× the paper's verification
  times. For example, a 4-core Intel Xeon VM measured 78.8 ms for the 1-in/1-out proof, against
  44.5 ms on the paper's 8-core machine (1.77×). The report's verification slowdown absorbs this.
- **Private regtest chain instead of a public test network.** The chain enforces Monero's mainnet
  consensus rules (hard fork v16: CLSAG over 16-member rings, Bulletproofs+), but blocks are mined
  on demand, so the experiments take minutes instead of hours. Network propagation is not part of
  any claim.
- **End-to-End Latency (§9) is an analytical estimate.** It depends on how often a user issues
  public transactions, so it is not measured. The confirmation wait before the root
  (`--cloak-confirmations`, 10 blocks) is exercised.
- **Session Overhead's storage throughput (4.5 MB/s) and transaction rate (28,000 per day) are
  cited figures.** The artifact measures the quantities they multiply: key size, state per slot,
  replay time and check time.
- **Shapes carried end to end.** The end-to-end flow uses 1-input/1-output hidden transactions.
  The other shapes are proven standalone (Experiment 5), and the transport of a 1371-byte payload
  is checked with a pseudo-random payload of that size (Experiment 3).
- **History slots.** The hidden wallet replays its history from the hidden transactions it
  recovers; the paper's construction treats every candidate on the chain as a slot. The replay
  cost per slot (Experiment 7) is the same either way. The entry ρ is carried as 96 bytes
  (the low 32 bytes of the serial number, commitment and tag) and is not checked against the
  hidden wallet's 753-bit values.
- **Carriers are self-transfers issued by the harness**, and the "vanilla" baseline is the same
  wallet binary with nothing queued (its code path then never touches the transport).
- **GM17.** The paper reports Groth16 numbers, and the artifact measures Groth16
  (`--features groth16`). Building without that feature uses GM17; the full run proves and
  verifies one spend with it (Experiment 8), but the paper gives no GM17 numbers to compare.
- **Providers and ProxySpend (§8)** are protocol designs with no evaluation in the paper and are
  not part of this artifact. The transport they would use is DataHide, which the artifact includes.

## Notes on Reusability

- **Covert transport as a library:** `monero/src/cloakchain/datahide.{h,cpp}` depends only on
  Monero's C crypto. It can carry any payload, such as ProxySpend's signed transactions: write a
  job file with `Y`, an optional `rho`, and a `payload` into a wallet's `--cloak-dir` outbox.
- **Receiver:** `cloakchain-scan scan` recovers payloads for a key from any Monero daemon (regtest,
  stagenet or mainnet) and can dump every candidate in chain order (`--candidates`) for other
  scanners.
- **Harness:** `cloakkchain --e2e` drives any number of wallets through `monero-wallet-rpc`, on
  regtest or on a live network (omit `--regtest`), and `--transport-only` tests the transport
  with arbitrary payload sizes.
- **Proof system:** the circuits in `circuit-spend/` and `circuit-wrap/` are plain arkworks R1CS
  and can be re-targeted to other recursion-friendly cycles or extended to more inputs and outputs.
- **Report:** `artifact/report.py` holds the paper's values in one place, so a re-run on other
  hardware shows each deviation directly.
