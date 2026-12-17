# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""The micro suite's measurement (docs/design/OPT.md, sections 4.1 and 7).

bench/micro/measure.sh [--cc LEAN-CC] [--base-cc LEAN-CC] [--levels L,...]
                       [--reps N] [--timeout SECS] [--out FILE] [PROGRAM...]

Builds each program of bench/micro (default: all six; a program named
twice is refused) with `lean-cc` at each level of `--levels` (default
`O0,O1`; any of O0, O1, O2, O3, Os, Og), labelled `lean-cc-<L>`, with
`gcc -O0` and `gcc -O1`, and, with `--base-cc`, with a second lean-cc at
the same levels, labelled `base-<L>`.

Every execution of every build (the output check, the profiled run, the
warm-up and each timed repetition) must exit with status 0 within
`--timeout` seconds (default 300) and print exactly what the `gcc -O0`
executable prints. A build whose compile fails is `build-failed`; one
whose execution fails is `mismatch` or `timeout`; one whose counters
`perf` cannot read (`perf_event_paranoid`, a missing PMU) or reads as
zero is `no-counters`; one whose counters were multiplexed (counted over
less than the whole run, so scaled) is `scaled-counters`; one whose size
`size` cannot read is `no-size`. A launch failure (a missing compiler)
is `build-failed`. On a timeout the whole process group of the run is
killed (`perf`'s child too). Such a row has no measurements, enters no comparison,
and makes the script exit 1, so a partial report is never a successful
one.

Per build that passes, the row reports user-space instructions and
cycles (`perf stat -e instructions:u,cycles:u`, one run), the median wall
time of N runs (default 5, at most 100) after a warm-up run, and the
`.text` size (`size -A`).

The comparisons, on standard error:
* per lean-cc build, the geometric mean over the programs of its
  instructions against `gcc -O1`;
* with `--base-cc`, per level, the geometric mean over the programs of
  the candidate's instructions against the base's at the same level:
  the deciding metric of an enablement (section 7), measured at the
  level the optimisation is enabled at (pass it in `--levels`). The
  verdict is `fewer` when that mean is below 0.999, `more` above
  1.001, and `tie` otherwise; a tie is not a positive result, and a
  comparison lacking any selected program is `inconclusive`. The
  geometric mean over the programs of the per-program median wall-time
  ratios is printed beside it, labelled indicative: wall time never decides, since on the
  shared development host it moves with the host's load.

Instruction counts are the primary local metric: they barely depend on
the host's load. The suite is not part of the benchmark protocol
(docs/BENCHMARKS.md).

Output: TSV with a header, one row per (program, build): program, build,
status, instructions, cycles, wall_ns_median (indicative), text_bytes.
"""

import argparse
import math
import os
import shutil
import signal
import statistics
import subprocess
import sys
import tempfile
import time

HERE = os.path.dirname(os.path.abspath(__file__))
PROGRAMS = ["fib", "sieve", "matmul", "collatz", "interp", "isort"]
LEVELS = ["O0", "O1", "O2", "O3", "Os", "Og"]


class Failed(Exception):
    """An execution that did not exit 0 with the reference output in time."""

    def __init__(self, status):
        super().__init__(status)
        self.status = status


def build(cmd, out):
    try:
        r = subprocess.run(cmd + ["-o", out], capture_output=True, text=True)
    except OSError as e:  # a missing compiler or interpreter
        return False, f"cannot run {cmd[0]}: {e}"
    return r.returncode == 0, r.stderr


def run_group(argv, timeout):
    """Run argv in its own process group; on timeout kill the whole group
    (perf's child too) and reap it."""
    p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE, start_new_session=True)
    try:
        out, _ = p.communicate(timeout=timeout)
    except subprocess.TimeoutExpired:
        os.killpg(p.pid, signal.SIGKILL)
        p.communicate()
        raise Failed("timeout")
    return p.returncode, out


def run_checked(argv, ref, timeout):
    """Run argv; it must exit 0 within timeout and print ref."""
    rc, out = run_group(argv, timeout)
    if rc != 0 or out != ref:
        raise Failed("mismatch")


def perf(exe, ref, timeout, d):
    """User-space instructions and cycles of one checked run."""
    csv = os.path.join(d, "perf.csv")
    if os.path.exists(csv):
        os.remove(csv)
    rc, out = run_group(["perf", "stat", "-x,", "-o", csv, "-e", "instructions:u,cycles:u", exe], timeout)
    vals = {}
    if os.path.exists(csv):
        with open(csv) as f:
            for line in f:
                # value,unit,event,running time,running percentage,...
                fs = line.strip().split(",")
                if len(fs) > 4 and fs[0].isdigit():
                    try:
                        pct = float(fs[4])
                    except ValueError:
                        pct = 0.0
                    vals[fs[2]] = (int(fs[0]), pct)
    i, c = vals.get("instructions:u"), vals.get("cycles:u")
    # Positive counts, each counted over the whole run: a multiplexed
    # (scaled) reading is an estimate, not a count.
    if i is None or c is None or i[0] <= 0 or c[0] <= 0:
        raise Failed("no-counters")
    if i[1] < 100.0 or c[1] < 100.0:
        raise Failed("scaled-counters")
    # perf stat exits with the child's status and passes its output through.
    if rc != 0 or out != ref:
        raise Failed("mismatch")
    return i[0], c[0]


def wall(exe, ref, reps, timeout):
    run_checked([exe], ref, timeout)  # warm-up
    ts = []
    for _ in range(reps):
        t = time.monotonic_ns()
        run_checked([exe], ref, timeout)
        ts.append(time.monotonic_ns() - t)
    return int(statistics.median(ts))


def text_bytes(exe):
    r = subprocess.run(["size", "-A", exe], capture_output=True, text=True)
    if r.returncode != 0:
        raise Failed("no-size")
    return sum(int(l.split()[1]) for l in r.stdout.splitlines() if l.split()[:1] == [".text"])


def geomean(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs))


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--cc", default=os.path.join(HERE, "..", "..", ".lake", "build", "bin", "lean-cc"))
    ap.add_argument("--base-cc")
    ap.add_argument("--levels", default="O0,O1")
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--timeout", type=int, default=300)
    ap.add_argument("--out")
    ap.add_argument("programs", nargs="*")
    a = ap.parse_args()
    if not 1 <= a.reps <= 100:
        ap.error("--reps is from 1 to 100")
    if not 1 <= a.timeout <= 86400:
        ap.error("--timeout is a number of seconds from 1 to 86400")
    levels = a.levels.split(",")
    if any(l not in LEVELS for l in levels) or len(set(levels)) != len(levels):
        ap.error(f"--levels is a list of distinct levels among {','.join(LEVELS)}")
    progs = a.programs or PROGRAMS
    for p in progs:
        if p not in PROGRAMS:
            ap.error(f"no program '{p}' (the programs: {' '.join(PROGRAMS)})")
    if len(set(progs)) != len(progs):
        ap.error("a program is named twice")
    for tool in ("gcc", "perf", "size"):
        if shutil.which(tool) is None:
            sys.exit(f"measure: '{tool}' is not on PATH")
    builds = [(f"lean-cc-{l}", [a.cc, f"-{l}"]) for l in levels]
    builds += [("gcc-O0", ["gcc", "-O0", "-w"]), ("gcc-O1", ["gcc", "-O1", "-w"])]
    if a.base_cc:
        builds += [(f"base-{l}", [a.base_cc, f"-{l}"]) for l in levels]
    rows = []
    meas = {}
    with tempfile.TemporaryDirectory(prefix="vcc-micro-") as d:
        for p in progs:
            src = os.path.join(HERE, p + ".c")
            ref_exe = os.path.join(d, p + "-ref")
            ok, err = build(["gcc", "-O0", "-w", src], ref_exe)
            if not ok:
                sys.exit(f"measure: gcc -O0 cannot build {p}: {err.strip()}")
            try:
                rc, ref = run_group([ref_exe], a.timeout)
            except Failed:
                sys.exit(f"measure: the gcc -O0 build of {p} does not finish in {a.timeout} s")
            if rc != 0:
                sys.exit(f"measure: the gcc -O0 build of {p} exits {rc}")
            for name, cmd in builds:
                exe = os.path.join(d, f"{p}-{name}")
                ok, err = build(cmd + [src], exe)
                if not ok:
                    rows.append([p, name, "build-failed", "", "", "", ""])
                    print(f"measure: {p} {name}: {err.strip().splitlines()[-1] if err.strip() else 'failed'}", file=sys.stderr)
                    continue
                try:
                    run_checked([exe], ref, a.timeout)
                    i, c = perf(exe, ref, a.timeout, d)
                    w = wall(exe, ref, a.reps, a.timeout)
                    t = text_bytes(exe)
                except Failed as e:
                    rows.append([p, name, e.status, "", "", "", ""])
                    print(f"measure: {p} {name}: {e.status}", file=sys.stderr)
                    continue
                meas[(p, name)] = (i, w)
                rows.append([p, name, "ok", str(i), str(c), str(w), str(t)])
    hdr = ["program", "build", "status", "instructions", "cycles", "wall_ns_median_indicative", "text_bytes"]
    text = "\n".join("\t".join(r) for r in [hdr] + rows) + "\n"
    if a.out:
        with open(a.out, "w") as f:
            f.write(text)
    else:
        sys.stdout.write(text)
    complete = all(r[2] == "ok" for r in rows)

    def ratio(num, den, k):
        # Only over the programs both builds measured; a partial
        # comparison is named so (and the script exits 1).
        xs = [meas[(p, num)][k] / meas[(p, den)][k] for p in progs if (p, num) in meas and (p, den) in meas]
        if not xs:
            return "no programs measured by both"
        part = "" if len(xs) == len(progs) else f" (PARTIAL: {len(xs)} of {len(progs)} programs)"
        return geomean(xs), part
    for name, _ in builds:
        if name == "gcc-O1":
            continue
        r = ratio(name, "gcc-O1", 0)
        print(f"measure: {name} instructions / gcc-O1, geometric mean: " +
              (r if isinstance(r, str) else f"{r[0]:.3f}{r[1]}"), file=sys.stderr)
    if a.base_cc:
        for l in levels:
            r = ratio(f"lean-cc-{l}", f"base-{l}", 0)
            if isinstance(r, str):
                print(f"measure: {l}: candidate / base instructions: {r}", file=sys.stderr)
                continue
            g, part = r
            # A verdict only over every selected program: a partial
            # comparison is diagnostic data, not a decision.
            verdict = "inconclusive" if part else "fewer" if g < 0.999 else "more" if g > 1.001 else "tie"
            w = ratio(f"lean-cc-{l}", f"base-{l}", 1)
            ws = w if isinstance(w, str) else f"{w[0]:.3f}"
            print(f"measure: {l}: candidate / base instructions, geometric mean {g:.4f}{part}: {verdict}; "
                  f"wall time, geometric mean of the per-program median ratios, {ws} (indicative only, never deciding)", file=sys.stderr)
    print("measure: wall times are indicative only (not protocol-grade)", file=sys.stderr)
    if not complete:
        print("measure: some builds were not measured; the report is incomplete", file=sys.stderr)
        sys.exit(1)


if __name__ == "__main__":
    main()
