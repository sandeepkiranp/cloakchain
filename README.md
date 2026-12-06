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
git clone --recursive -b gm17-port https://github.com/sandeepkiranp/cloakchain.git
cd cloakchain
docker build -f artifact/Dockerfile -t cloakchain-artifact .
docker run --rm -it -v "$PWD/results:/artifact/results" cloakchain-artifact artifact/run.sh quick
```

## License

The hidden wallet is MIT-licensed ([LICENSE-MIT](LICENSE-MIT)); `vendor/ark-gm17` keeps its
MIT/Apache-2.0 license. The Monero fork keeps Monero's BSD 3-clause license.
