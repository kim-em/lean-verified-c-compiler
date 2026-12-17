# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""The micro suite's measurement (docs/design/OPT.md, section 4.1).

bench/micro/measure.sh [--cc LEAN-CC] [--base-cc LEAN-CC] [--reps N] [--out FILE] [PROGRAM...]

Builds each program of bench/micro (default: all six) with `lean-cc -O0`,
`lean-cc -O1`, `gcc -O0` and `gcc -O1` (and, with `--base-cc`, a second
lean-cc at both levels, labelled `base-O0` and `base-O1`). Every
executable must exit successfully and print exactly what the `gcc -O0`
executable prints, or its row's status is `mismatch` (or `build-failed`)
and it is not measured. For each executable that passes, it reports
user-space instructions and cycles (`perf stat -e
instructions:u,cycles:u`, one run), the median wall time of N runs
(default 5) after a warm-up run, and the `.text` size (`size -A`).

Instruction counts are the primary local metric: they barely depend on
the host's load. Wall times on a shared host are indicative only, and the
report labels them so. The suite is not part of the benchmark protocol
(docs/BENCHMARKS.md).

Output: TSV with a header, one row per (program, build): program, build,
status, instructions, cycles, wall_ns_median (indicative), text_bytes. Then
a summary on standard error: per lean-cc build, the geometric mean over
the programs of instructions against `gcc -O1`; with `--base-cc`, per
level, the geometric mean of instructions against the base build at the
same level (the deciding metric of an enablement, section 7).
"""

import argparse
import math
import os
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PROGRAMS = ["fib", "sieve", "matmul", "collatz", "interp", "isort"]


def build(cmd, out):
    r = subprocess.run(cmd + ["-o", out], capture_output=True, text=True)
    return r.returncode == 0, r.stderr


def run(exe):
    r = subprocess.run([exe], capture_output=True)
    return r.returncode, r.stdout


def perf(exe):
    r = subprocess.run(["perf", "stat", "-x,", "-e", "instructions:u,cycles:u", exe],
                       capture_output=True, text=True)
    vals = {}
    for line in r.stderr.splitlines():
        f = line.split(",")
        if len(f) > 2 and f[0].isdigit():
            vals[f[2]] = int(f[0])
    return vals.get("instructions:u"), vals.get("cycles:u")


def wall(exe, reps):
    run(exe)  # warm-up
    ts = []
    for _ in range(reps):
        t = time.monotonic_ns()
        run(exe)
        ts.append(time.monotonic_ns() - t)
    return int(statistics.median(ts))


def text_bytes(exe):
    r = subprocess.run(["size", "-A", exe], capture_output=True, text=True, check=True)
    return sum(int(l.split()[1]) for l in r.stdout.splitlines() if l.split()[:1] == [".text"])


def geomean(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs)) if xs else float("nan")


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--cc", default=os.path.join(HERE, "..", "..", ".lake", "build", "bin", "lean-cc"))
    ap.add_argument("--base-cc")
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--out")
    ap.add_argument("programs", nargs="*")
    a = ap.parse_args()
    if not 1 <= a.reps <= 100:
        ap.error("--reps is from 1 to 100")
    progs = a.programs or PROGRAMS
    for p in progs:
        if p not in PROGRAMS:
            ap.error(f"no program '{p}' (the programs: {' '.join(PROGRAMS)})")
    for tool in ("gcc", "perf", "size"):
        if shutil.which(tool) is None:
            sys.exit(f"measure: '{tool}' is not on PATH")
    builds = [("lean-cc-O0", [a.cc, "-O0"]), ("lean-cc-O1", [a.cc, "-O1"]),
              ("gcc-O0", ["gcc", "-O0", "-w"]), ("gcc-O1", ["gcc", "-O1", "-w"])]
    if a.base_cc:
        builds += [("base-O0", [a.base_cc, "-O0"]), ("base-O1", [a.base_cc, "-O1"])]
    rows = []
    insns = {}
    with tempfile.TemporaryDirectory(prefix="vcc-micro-") as d:
        for p in progs:
            src = os.path.join(HERE, p + ".c")
            ref_exe = os.path.join(d, p + "-ref")
            ok, err = build(["gcc", "-O0", "-w", src], ref_exe)
            if not ok:
                sys.exit(f"measure: gcc -O0 cannot build {p}: {err.strip()}")
            rc, ref = run(ref_exe)
            if rc != 0:
                sys.exit(f"measure: the gcc -O0 build of {p} exits {rc}")
            for name, cmd in builds:
                exe = os.path.join(d, f"{p}-{name}")
                ok, err = build(cmd + [src], exe)
                if not ok:
                    rows.append([p, name, "build-failed", "", "", "", ""])
                    print(f"measure: {p} {name}: {err.strip().splitlines()[-1] if err.strip() else 'failed'}", file=sys.stderr)
                    continue
                rc, outp = run(exe)
                if rc != 0 or outp != ref:
                    rows.append([p, name, "mismatch", "", "", "", ""])
                    continue
                i, c = perf(exe)
                w = wall(exe, a.reps)
                t = text_bytes(exe)
                insns[(p, name)] = i
                rows.append([p, name, "ok", str(i or ""), str(c or ""), str(w), str(t)])
    hdr = ["program", "build", "status", "instructions", "cycles", "wall_ns_median_indicative", "text_bytes"]
    text = "\n".join("\t".join(r) for r in [hdr] + rows) + "\n"
    if a.out:
        with open(a.out, "w") as f:
            f.write(text)
    else:
        sys.stdout.write(text)
    def ratio(num, den):
        xs = [insns[(p, num)] / insns[(p, den)] for p in progs
              if insns.get((p, num)) and insns.get((p, den))]
        return geomean(xs), len(xs)
    for name, _ in builds:
        if name == "gcc-O1":
            continue
        g, n = ratio(name, "gcc-O1")
        print(f"measure: {name} instructions / gcc-O1, geometric mean over {n} programs: {g:.3f}", file=sys.stderr)
    if a.base_cc:
        for lvl in ("O0", "O1"):
            g, n = ratio(f"lean-cc-{lvl}", f"base-{lvl}")
            print(f"measure: lean-cc-{lvl} instructions / base-{lvl}, geometric mean over {n} programs: {g:.4f}", file=sys.stderr)
    print("measure: wall times are indicative only (not protocol-grade)", file=sys.stderr)
    if any(r[2] != "ok" for r in rows):
        sys.exit(1)


if __name__ == "__main__":
    main()
