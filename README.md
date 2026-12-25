# CloakChain

Plausibly deniable payments carried by ordinary Monero transactions. This
repository is the artifact of the PoPETs paper *Plausibly Deniable Payments over
Public Blockchains under Coercion*. To reproduce the paper's results, follow
**[ARTIFACT-APPENDIX.md](ARTIFACT-APPENDIX.md)**.

It has two parts:

| Part | Where | What it is |
|---|---|---|
| Hidden wallet | this repository | Hidden transfers proven with recursive Groth16/GM17 proofs over the MNT4-753/MNT6-753 cycle (paper §5, §7.1) |
| Public wallet | [`monero/`](monero) (git submodule) | A Monero fork whose wallet hides the hidden wallet's transactions in the free responses of CLSAG ring signatures, plus the `cloakchain-scan` receiver (paper §7.2, Appendix B) |

## Layout

- `lib/`: coins, board entries, history and serial-number accumulators, Poseidon hashing
- `circuit-spend/`: the mint, spend and fold circuits
- `circuit-wrap/`: the MNT6 wrapper that lets the next spend verify a proof recursively
- `vendor/ark-gm17/`: the GM17 prover (arkworks, MIT/Apache-2.0)
- `script/`: the `cloakkchain` driver: proof benchmarks (`--grid-cell`, `--prove`,
  `--state-bench`) and the end-to-end flow through the public wallet (`--e2e`)
- `artifact/`: Dockerfile, `run.sh` (reproduces the evaluation) and `report.py`
  (compares a run with the paper)

## Quick start

```sh
git clone --recursive -b popets27-artifact-v3 https://github.com/sandeepkiranp/cloakchain.git
cd cloakchain
docker build -f artifact/Dockerfile -t cloakchain-artifact \
  --build-arg CLOAKCHAIN_COMMIT=$(git rev-parse --short HEAD) \
  --build-arg MONERO_COMMIT=$(git -C monero rev-parse --short HEAD) .
docker run --rm -it -v "$PWD/results:/artifact/results" cloakchain-artifact artifact/run.sh quick
```

`quick` (about 20 minutes on 8 cores) skips the `grid` (all but 1-in/1-out), `copies`, `e2e1`
and `gm17` stages, so `report.md` lists Table 1's other three shapes, Fig. 5's hidden-wallet
bars, Table 2a and the GM17 check as `not run`. `full` (about 80 minutes) runs everything. Each
run prints the commits it was built from: v2 is cloakchain `79ddd68` with Monero `b7e68d1d3`,
and `0b72116` is the earlier v1. See the appendix's "Quick vs. full" and "Checking which version
a run used".

## License

The hidden wallet is MIT-licensed ([LICENSE-MIT](LICENSE-MIT)); `vendor/ark-gm17` keeps its
MIT/Apache-2.0 license. The Monero fork keeps Monero's BSD 3-clause license.
