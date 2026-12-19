# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""The compile-time cap calculator (docs/design/OPT.md, sections 3.3 and 5;
docs/OPTIMISATIONS.md, *Compile-time caps*).

python3 -I scripts/compile_caps.py --p0 FILE STATUS
                                  --pr LEVEL FILE STATUS [--pr ...]
                                  --base LEVEL FILE STATUS [--base ...]

Each FILE is a table that `scripts/codegen-baseline.sh --out FILE` wrote,
and STATUS the exit status that run of the script had (the table does not
record it: a run that exited 1 for a failed file still writes its table).

* `--p0`: the PR build at `--level O0` (`P_0`: no optional pass or
  selection rule).
* `--pr L`: the PR build at level L (`P_L`), once for each distinct
  pipeline of the PR build other than -O0's.
* `--base L`: the base build at level L (`B_L`), for each level whose
  pipeline the PR's pass joins (at least one); each needs the `--pr L` of
  the same level.

Each table's `TOTAL` row must name the level it is given for (O0 for
`--p0`). Which levels share a pipeline, so that one run stands for
several, is the caller's to decide (*Compile-time caps*: levels may
share a measurement only where their pipelines agree in every build the
figure uses); the calculator cannot see pipelines.

The figures, each taken from sums of `wall_ns` over a set's paired
inputs (the files `ok` in every run the figure uses), separately for the
two timing sets, the corpus's `tests/` files and the generated programs
(`gen/`), never on the combined `TOTAL`:

* per pass, at each level L given with `--base`: `(P_L - B_L) / P_0`,
  with the cap 5 %;
* all passes, at each level L given with `--pr`: `(P_L - P_0) / P_0`,
  with the cap 20 %.

A set's figure decides only if every run it uses exited 0, its paired
inputs are not empty, every file of the set `ok` in one of those runs is
`ok` in all of them, and the denominator is positive; otherwise the set
is inconclusive (its figure, if any, is still reported). A cap at one
level *fails* if a set's conclusive figure exceeds it (whatever the other
set gives); it *holds* if both sets are conclusive and neither figure
exceeds it; otherwise it is *inconclusive*. A cap holds only if it holds
at every level it is checked at, and fails if it fails at any. The same
figures of `compileUnit_ns` are reported beside, and decide nothing.
Arithmetic is exact (fractions): a figure equal to its cap holds.

Exit status: 0 if every cap holds; 1 if one fails; 3 if none fails and
one is inconclusive; 2 for a usage or input error (a table that is not
`codegen-baseline.sh`'s, a level that does not match, a level given
twice, no `--pr` or no `--base`, a `--base` without its `--pr`).
"""
import argparse
import sys
from fractions import Fraction

LEVELS = ("O1", "O2", "O3", "Os", "Og")
HEADER = ["file", "status", "text_bytes", "compileUnit_ns", "wall_ns"]
SETS = (("tests", "tests/"), ("gen", "gen/"))
PER_PASS_CAP = Fraction(5, 100)
ALL_PASSES_CAP = Fraction(20, 100)


class InputError(Exception):
    pass


def nat(s, what):
    if not s.isdigit() or not s.isascii():
        raise InputError(f"{what}: not a whole number: {s!r}")
    return int(s)


def read_table(path, level, status):
    """Rows `{file: (status, compileUnit_ns, wall_ns)}` of a table, checked."""
    try:
        with open(path, encoding="utf-8", newline="") as fh:
            text = fh.read()
    except (OSError, UnicodeDecodeError) as e:
        raise InputError(f"{path}: cannot be read: {e}")
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    if not lines or lines[0].split("\t") != HEADER:
        raise InputError(f"{path}: not a codegen-baseline.sh table (its header is not {chr(9).join(HEADER)!r})")
    if len(lines) < 2 or not lines[-1].startswith("TOTAL("):
        raise InputError(f"{path}: no TOTAL row at its end (an incomplete table)")
    total = lines[-1].split("\t")
    if len(total) != 5:
        raise InputError(f"{path}: a malformed TOTAL row")
    if total[1] != level:
        raise InputError(f"{path}: its TOTAL row names level {total[1]}, but it is given for {level}")
    rows = {}
    for n, line in enumerate(lines[1:-1], start=2):
        f = line.split("\t")
        if len(f) != 5:
            raise InputError(f"{path}:{n}: not five fields")
        name, st = f[0], f[1]
        if name in rows:
            raise InputError(f"{path}:{n}: {name} appears twice")
        if not any(name.startswith(p) for _, p in SETS):
            raise InputError(f"{path}:{n}: {name} is in neither timing set (tests/ or gen/)")
        if st == "ok":
            nat(f[2], f"{path}:{n}: text_bytes")
            rows[name] = ("ok", nat(f[3], f"{path}:{n}: compileUnit_ns"), nat(f[4], f"{path}:{n}: wall_ns"))
        elif st in ("rejected", "failed"):
            if f[2:] != ["-", "-", "-"]:
                raise InputError(f"{path}:{n}: a {st} row with figures")
            rows[name] = (st, None, None)
        else:
            raise InputError(f"{path}:{n}: unknown status {st!r}")
    return {"path": path, "level": level, "status": status, "rows": rows}


def set_figure(runs, num_plus, num_minus, den, prefix, col):
    """The figure `(sum num_plus - sum num_minus) / sum den` over a set's
    paired inputs, and whether it decides. `runs` are the runs it uses."""
    files = set()
    for r in runs:
        files |= {f for f, v in r["rows"].items() if f.startswith(prefix) and v[0] == "ok"}
    paired = sorted(f for f in files if all(r["rows"].get(f, ("absent",))[0] == "ok" for r in runs))
    reasons = []
    bad = [r["path"] for r in runs if r["status"] != 0]
    if bad:
        reasons.append("a run did not exit 0 (" + ", ".join(bad) + ")")
    if not paired:
        reasons.append("no paired inputs")
    unpaired = sorted(files - set(paired))
    if unpaired:
        reasons.append(f"{len(unpaired)} file(s) ok in one run but not in all (first {unpaired[0]})")

    def total(r):
        return sum(r["rows"][f][col] for f in paired)
    d = total(den) if paired else 0
    if paired and d <= 0:
        reasons.append("the denominator is not positive")
    fig = None
    if paired and d > 0:
        fig = Fraction(total(num_plus) - total(num_minus), d)
    return fig, (not reasons), reasons, len(paired)


def pct(x):
    return "-" if x is None else f"{float(x) * 100:+.2f} %"


def check(name, cap, runs, num_plus, num_minus, den, out):
    """One cap at one level, on both sets: 'holds', 'fails' or 'inconclusive'."""
    conclusive = []
    exceeds = False
    for set_name, prefix in SETS:
        fig, ok, reasons, n = set_figure(runs, num_plus, num_minus, den, prefix, 2)
        cu, _, _, _ = set_figure(runs, num_plus, num_minus, den, prefix, 1)
        state = "conclusive" if ok else "inconclusive: " + "; ".join(reasons)
        out.append(f"{name} {set_name}: wall_ns {pct(fig)} over {n} paired file(s), {state}"
                   f" (compileUnit_ns {pct(cu)}, not deciding)")
        conclusive.append(ok)
        if ok and fig > cap:
            exceeds = True
    if exceeds:
        verdict = "fails"
    elif all(conclusive):
        verdict = "holds"
    else:
        verdict = "inconclusive"
    out.append(f"{name}: the {float(cap) * 100:.0f} % cap {verdict}")
    return verdict


def combine(verdicts):
    if "fails" in verdicts:
        return "fails"
    if all(v == "holds" for v in verdicts):
        return "holds"
    return "inconclusive"


def main(argv):
    ap = argparse.ArgumentParser(prog="compile_caps.py", description="The compile-time caps (docs/OPTIMISATIONS.md).")
    ap.add_argument("--p0", nargs=2, metavar=("FILE", "STATUS"), required=True)
    ap.add_argument("--pr", nargs=3, metavar=("LEVEL", "FILE", "STATUS"), action="append", default=[])
    ap.add_argument("--base", nargs=3, metavar=("LEVEL", "FILE", "STATUS"), action="append", default=[])
    try:
        a = ap.parse_args(argv)
    except SystemExit as e:
        return 2 if e.code else 0
    try:
        def status(s):
            return nat(s, "STATUS")
        p0 = read_table(a.p0[0], "O0", status(a.p0[1]))
        pr, base = {}, {}
        for kind, given, into in (("--pr", a.pr, pr), ("--base", a.base, base)):
            for lv, path, st in given:
                if lv not in LEVELS:
                    raise InputError(f"{kind} {lv}: not one of {', '.join(LEVELS)}")
                if lv in into:
                    raise InputError(f"{kind} {lv}: given twice")
                into[lv] = read_table(path, lv, status(st))
        if not pr:
            raise InputError("no --pr run: nothing to check")
        if not base:
            raise InputError("no --base run: the per-pass cap needs one, at each level the pass joins")
        for lv in base:
            if lv not in pr:
                raise InputError(f"--base {lv}: no --pr {lv} to compare it with")
    except InputError as e:
        print(f"compile_caps: {e}", file=sys.stderr)
        return 2
    out = []
    per = [check(f"per pass at {lv}", PER_PASS_CAP, [pr[lv], base[lv], p0], pr[lv], base[lv], p0, out)
           for lv in sorted(base, key=LEVELS.index)]
    allp = [check(f"all passes at {lv}", ALL_PASSES_CAP, [pr[lv], p0], pr[lv], p0, p0, out)
            for lv in sorted(pr, key=LEVELS.index)]
    out.append(f"per-pass cap: {combine(per)}")
    out.append(f"all-passes cap: {combine(allp)}")
    overall = combine([combine(per), combine(allp)])
    out.append(f"compile_caps: {overall}")
    print("\n".join(out))
    return {"holds": 0, "fails": 1, "inconclusive": 3}[overall]


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
