#!/usr/bin/env python3
"""Compare an artifact run with the paper.

    python3 artifact/report.py results/<run>

Reads the stage logs written by artifact/run.sh, prints a table of every
evaluation number in the paper next to the measured value, and writes it to
results/<run>/report.md. Hardware-independent values (constraint counts, sizes,
carrier and fold-proof counts) must match exactly; times and memory are checked
against the 5% tolerance of the PoPETs artifact guidelines, which applies on the
paper's hardware (8-core AMD EPYC 9R14, 16 GB; AWS c7a.2xlarge).
"""
import os
import re
import sys

RUN = sys.argv[1] if len(sys.argv) > 1 else "."
TOL = 0.05
rows = []  # (item, quantity, paper, measured, status)


def read(name):
    path = os.path.join(RUN, name)
    return open(path, errors="replace").read() if os.path.exists(path) else None


def exact(item, qty, paper, measured):
    if measured is None:
        rows.append((item, qty, paper, "not run", "-"))
    else:
        rows.append((item, qty, paper, measured, "match" if measured == paper else "MISMATCH"))


def close(item, qty, paper, measured, unit="", half=None):
    """`paper` is the value as printed in the paper. A printed value stands for the
    interval its last digit implies (0.19 means 0.185 to 0.195); `half` overrides
    that half-width when the paper prints the value in another unit. The 5%
    tolerance is applied to that interval."""
    if measured is None:
        rows.append((item, qty, f"{paper}{unit}", "not run", "-"))
        return
    text = str(paper)
    if half is None:
        decimals = len(text.split(".")[1]) if "." in text else 0
        half = 0.5 * 10 ** -decimals
    value = float(paper)
    lo, hi = (value - half) * (1 - TOL), (value + half) * (1 + TOL)
    if lo <= measured <= hi:
        status = "within 5%"
    else:
        edge = value - half if measured < lo else value + half
        status = f"differs by {(measured - edge) / edge:+.1%}"
    rows.append((item, qty, f"{text}{unit}", f"{measured:g}{unit}", status))


def at_most(item, qty, bound, measured, unit=""):
    if measured is None:
        rows.append((item, qty, f"< {bound}{unit}", "not run", "-"))
    else:
        rows.append((item, qty, f"< {bound}{unit}", f"{measured:g}{unit}", "match" if measured < bound else "MISMATCH"))


# ---- Table 1: spend proofs (grid cells) ---------------------------------------------
TABLE1 = {  # shape: constraints (K), prove (s), verify (ms), proof (B), total (B), peak (MB), as printed
    "1in-1out": ("280.5", "40.0", "44.5", 380, 918, "2370"),
    "2in-1out": ("632.2", "82.0", "49.0", 380, 1203, "5220"),
    "1in-2out": ("286.0", "40.4", "46.8", 380, 1086, "2400"),
    "2in-2out": ("642.5", "82.7", "51.1", 380, 1371, "5260"),
}
SPEND_ROW = re.compile(r"^Alice's spend \(([^)]*)\)\s+\d+\s+([\d.]+)K\s+([\d.]+) s\s+([\d.]+) ms\s+(\d+) B\s+(\d+) B\s+([\d.]+) MB", re.M)
measured_prove = {}
verify_times = []
for shape, (k, prove, verify, proof, total, peak) in TABLE1.items():
    log = read(f"grid-{shape}.log")
    m = SPEND_ROW.search(log) if log else None
    item = f"Table 1 ({shape.replace('-', ', ')})"
    if not m:
        for q in ("constraints", "generation time", "verification time", "proof size", "total size", "peak memory"):
            rows.append((item, q, "", "not run", "-"))
        continue
    mk, mp, mv, mproof, mtotal, mpeak = float(m[2]), float(m[3]), float(m[4]), int(m[5]), int(m[6]), float(m[7])
    measured_prove[shape] = mp
    verify_times.append(mv)
    exact(item, "constraints", f"{k}K", f"{mk}K")
    close(item, "generation time", prove, mp, " s")
    close(item, "verification time", verify, mv, " ms")
    exact(item, "proof size", f"{proof} B", f"{mproof} B")
    exact(item, "total size", f"{total} B", f"{mtotal} B")
    close(item, "peak memory", peak, mpeak, " MB")

# ---- Table 2a: fold proofs for duplicate serial numbers ----------------------------
TABLE2A = {1: (1, "87.8"), 50: (1, "87.9"), 100: (2, "175.8")}
FOLD = re.compile(r"^Fold copies \S+\s+\d+\s+[\d.]+K\s+([\d.]+) s\s+[\d.]+ ms\s+\d+ B\s+\S+\s+([\d.]+) MB", re.M)
WRAPF = re.compile(r"^Wrap fold \S+\s+\d+\s+[\d.]+K\s+([\d.]+) s", re.M)
fold_peaks = []
for n, (folds, total) in TABLE2A.items():
    log = read(f"copies-{n}.log")
    item = f"Table 2a ({n} duplicate SN{'s' if n > 1 else ''})"
    if not log:
        exact(item, "fold proofs", folds, None)
        close(item, "total time", total, None, " s")
        continue
    f = FOLD.findall(log)
    w = WRAPF.findall(log)
    fold_peaks += [float(p) for _, p in f]
    exact(item, "fold proofs", folds, len(f))
    close(item, "total time (fold + wrap)", total, round(sum(float(t) for t, _ in f) + sum(float(t) for t in w), 1), " s")
if fold_peaks:
    close("Table 2a", "fold peak memory", "2500", max(fold_peaks), " MB", half=50)  # printed as 2.5 GB

# ---- Table 2b and Fig. 5 (public wallet): transport and end-to-end runs ------------
TABLE2B = {(918, "1in,2out"): 6, (918, "2in,2out"): 4, (1371, "1in,2out"): 8, (1371, "2in,2out"): 5}
FIG5_PUBLIC = {"1in,2out": ("0.35", "0.35"), "2in,2out": ("0.45", "0.46")}  # bar labels
TRANSPORT_ROW = re.compile(r"^(\S.*?)\s{2,}(\d+)\s+(\d+)\s+(\d+)\s+([\d.]+)s\s+", re.M)
TIMES = re.compile(r"vanilla ([\d.]+)s.*?carrying hidden data ([\d.]+)s")
seen_2b = {}
fig5 = {}
for name, shape in (("transport-sweep", "1in,2out"), ("transport-transfer", "2in,2out"),
                    ("e2e-sweep", "1in,2out"), ("e2e-transfer", "2in,2out")):
    log = read(f"{name}.log")
    if not log:
        continue
    for label, nbytes, nodes, carriers, _ in TRANSPORT_ROW.findall(log):
        seen_2b.setdefault((int(nbytes), shape), int(carriers))
    t = TIMES.search(log)
    if t and shape not in fig5:
        fig5[shape] = (float(t[1]), float(t[2]))
    if name.startswith("e2e"):
        ok = len(re.findall(r"accepted coin", log))
        exact(f"End to end ({shape} carriers)", "coins accepted by recipients", 3, ok)
    else:
        ok = len(re.findall(r"recovered byte for byte", log))
        exact(f"Transport ({shape} carriers)", "payloads recovered byte for byte", 2, ok)
for (nbytes, shape), carriers in TABLE2B.items():
    exact(f"Table 2b ({nbytes} B hidden tx)", f"carriers over {shape} public txs", carriers, seen_2b.get((nbytes, shape)))
for shape, (vanilla, cloak) in FIG5_PUBLIC.items():
    got = fig5.get(shape)
    close(f"Fig. 5 ({shape})", "vanilla public wallet", vanilla, got[0] if got else None, " s")
    close(f"Fig. 5 ({shape})", "CloakChain public wallet", cloak, got[1] if got else None, " s")
    if got:
        rows.append((f"Fig. 5 ({shape})", "CloakChain vs vanilla", "same time",
                     f"{(got[1] - got[0]) / got[0]:+.1%}", "match" if abs(got[1] - got[0]) / got[0] <= TOL else "MISMATCH"))
close("Fig. 5 (1in,2out)", "hidden wallet", "40.4", measured_prove.get("1in-2out"), " s")
close("Fig. 5 (2in,2out)", "hidden wallet", "82.7", measured_prove.get("2in-2out"), " s")

# ---- Session Overhead -------------------------------------------------------------
bench = read("bench.log")
m = re.search(r"candidate check \(not addressed to us\): ([\d.]+) ms", bench or "")
close("Session Overhead", "candidate check", "0.19", round(float(m[1]), 3) if m else None, " ms")
if bench:
    exact("Session Overhead", "false accepts of cover candidates", 0, int(re.search(r"false accepts=(\d+)", bench)[1]))
state = read("state-bench.log")
if state:
    exact("Session Overhead", "state per history slot", "475 B", re.search(r"Persisted state.*?(\d+) B/slot", state)[1] + " B")
    close("Session Overhead", "proving keys", "529", float(re.search(r"Proving keys\s+([\d.]+) MB", state)[1]), " MB")
    close("Session Overhead", "replay per slot", "7.6", float(re.search(r"append_batch\)\s+([\d.]+) ms/slot", state)[1]), " ms")
else:
    for q in ("state per history slot", "proving keys", "replay per slot"):
        rows.append(("Session Overhead", q, "", "not run", "-"))

# ---- headline claims (abstract, introduction, conclusion) --------------------------
if verify_times:
    at_most("Abstract", "verification, all shapes", 55, max(verify_times), " ms")
if seen_2b:
    counts = [c for (n, _), c in seen_2b.items() if n in (918, 1371)]
    rows.append(("Abstract", "carriers per hidden tx", "4 to 8", f"{min(counts)} to {max(counts)}",
                 "match" if min(counts) >= 4 and max(counts) <= 8 else "MISMATCH"))

# ---- tests ------------------------------------------------------------------------
unit = read("unit.log")
if unit:
    passed = re.search(r"\[  PASSED  \] (\d+) tests?", unit)
    failed = "[  FAILED  ]" in unit
    rows.append(("Tests", "transport and ring-signature unit tests", "all pass",
                 f"{passed[1] if passed else 0} passed" + (", FAILURES" if failed else ""),
                 "match" if passed and not failed else "MISMATCH"))
lib = read("lib-tests.log")
if lib:
    ok = "test result: ok" in lib and "FAILED" not in lib
    rows.append(("Tests", "hidden-wallet library tests", "all pass", "ok" if ok else "FAILURES", "match" if ok else "MISMATCH"))

# ---- output -----------------------------------------------------------------------
machine = (read("machine.txt") or "").strip()
widths = [max(len(str(r[i])) for r in rows + [("Paper item", "Quantity", "Paper", "Measured", "Status")]) for i in range(5)]
lines = ["# Artifact run vs. paper", "", "```", machine, "```", "",
         "| Paper item | Quantity | Paper | Measured | Status |", "|---|---|---|---|---|"]
lines += [f"| {a} | {b} | {c} | {d} | {e} |" for a, b, c, d, e in rows]
bad = [r for r in rows if r[4] == "MISMATCH"]
far = [r for r in rows if r[4].startswith("differs")]
summary = (f"{sum(r[4] in ('match', 'within 5%') for r in rows)} of {sum(r[4] != '-' for r in rows)} measured values "
           f"agree with the paper; {len(far)} timing value(s) outside 5%; {len(bad)} mismatch(es).")
lines += ["", summary,
          "", "Times and memory are hardware-dependent: the 5% tolerance applies on the paper's machine "
          "(8-core AMD EPYC 9R14, 16 GB). Exact values (constraints, sizes, counts) must match on any machine.",
          "", "A value printed in the paper stands for the interval its last digit implies (0.19 ms means "
          "0.185 to 0.195 ms), and the 5% tolerance is applied to that interval."]
text = "\n".join(lines) + "\n"
open(os.path.join(RUN, "report.md"), "w").write(text)
for a, b, c, d, e in rows:
    print(f"{a:<{widths[0]}}  {b:<{widths[1]}}  {str(c):<{widths[2]}}  {str(d):<{widths[3]}}  {e}")
print("\n" + summary)
print(f"written to {os.path.join(RUN, 'report.md')}")
