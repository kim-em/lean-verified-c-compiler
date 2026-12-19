# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""The compile-time cap calculator (docs/design/OPT.md, sections 3.3 and 5;
docs/OPTIMISATIONS.md, *Compile-time caps*).

python3 -I scripts/compile_caps.py --p0 FILE STATUS [--p0-levels LEVELS]
                                  [--pr LEVELS FILE STATUS ...]
                                  --base LEVELS FILE STATUS [--base ...]

Each FILE is a table that `scripts/codegen-baseline.sh --out FILE` wrote,
and STATUS the exit status that run of the script had (the table does not
record it: a run that exited 1 for a failed file still writes its table).
LEVELS is a level or a comma-separated list of levels (`O1,O2`): one run
standing for every level listed, which the caller declares share a
pipeline in that build.

* `--p0` (exactly once): the PR build at `--level O0` (`P_0`: no optional
  pass or selection rule).
* `--p0-levels LEVELS` (at most once): the levels other than O0 whose PR
  pipeline is -O0's, so that `P_0` stands for them too (no all-passes
  check there: their figure would be 0).
* `--pr LEVELS`: the PR build, one run for each distinct pipeline of the
  PR build other than -O0's (never O0: that is `--p0`). The all-passes
  cap is checked once for each `--pr`. Every level O1, O2, O3, Os and Og
  is in exactly one `--pr` or in `--p0-levels`, so that every pipeline is
  accounted for. Only where every level's PR pipeline is -O0's (no
  optional pass or selection rule enabled at any level, so all of them
  in `--p0-levels`) is no `--pr` given; a baseline change in a build
  that still enables optional work at a level needs that level's
  `--pr`.
* `--base LEVELS` (at least once): the base build, for the levels whose
  pipeline the PR's pass joins, O0 included (a baseline change at -O0).
  The per-pass cap is checked at each level listed, against the PR run
  standing for that level (`--p0` at O0 and at `--p0-levels`), once for
  each distinct pair of runs.

Each table's `TOTAL` row must name one of the levels it is given for
(O0 for `--p0`), and agree with its rows (their count and sums). A level
may appear in one `--pr` and one `--base` only. Which levels share a
pipeline, so that one run stands for several, is the caller's to decide
(*Compile-time caps*: levels may share a measurement only where their
pipelines agree in every build the figure uses); the calculator cannot
see pipelines.

The figures, each taken from sums of `wall_ns` over a set's paired
inputs (the files `ok` in every run the figure uses), separately for the
two timing sets, the corpus's `tests/` files and the generated programs
(`gen/`), never on the combined `TOTAL`:

* per pass, at each level L given with `--base`: `(P_L - B_L) / P_0`,
  with the cap 5 % (`P_L` is `P_0` at O0);
* all passes, for each `--pr` run: `(P_L - P_0) / P_0`, with the cap
  20 %.

A set's figure decides only if every run it uses exited 0, its paired
inputs are not empty, every file of the set `ok` in one of those runs is
`ok` in all of them, and the denominator is positive; otherwise the set
is inconclusive (its figure, if any, is still reported). A cap at one
level *fails* if a set's conclusive figure exceeds it (whatever the other
set gives); it *holds* if both sets are conclusive and neither figure
exceeds it; otherwise it is *inconclusive*. A cap holds only if it holds
at every level it is checked at, and fails if it fails at any. The same
figures of `compileUnit_ns` are reported beside, and decide nothing.
Arithmetic is exact (fractions): a figure equal to its cap holds. A
figure is printed to three decimals, marked "above the cap" or "below
the cap" where that rounding would print the cap itself.

Exit status: 0 if every cap holds; 1 if one fails; 3 if none fails and
one is inconclusive; 2 for a usage or input error (a table that is not
`codegen-baseline.sh`'s or whose `TOTAL` row is malformed or disagrees
with its rows, a `failed` row in a table whose run is given status 0, a level that does not match, a level given twice, `--p0`
not given exactly once, a level other than O0 in no `--pr` and not in
`--p0-levels` or in both, no `--base`, `--pr O0`).
"""
import argparse
import re
import sys
from fractions import Fraction

LEVELS = ("O1", "O2", "O3", "Os", "Og")
BASE_LEVELS = ("O0",) + LEVELS
HEADER = ["file", "status", "text_bytes", "compileUnit_ns", "wall_ns"]
SETS = (("tests", "tests/"), ("gen", "gen/"))
PER_PASS_CAP = Fraction(5, 100)
ALL_PASSES_CAP = Fraction(20, 100)


TOTAL_RE = re.compile(r"TOTAL\(([0-9]+) ok\)")


class InputError(Exception):
    pass


def nat(s, what):
    if not s.isdigit() or not s.isascii():
        raise InputError(f"{what}: not a whole number: {s!r}")
    return int(s)


def read_table(path, level, status):
    """Rows `{file: (status, compileUnit_ns, wall_ns)}` of a table, checked."""
    try:
        with open(path, encoding="utf-8", errors="surrogateescape", newline="") as fh:
            text = fh.read()
    except OSError as e:
        raise InputError(f"{path}: cannot be read: {e}")
    lines = text.split("\n")
    if lines and lines[-1] == "":
        lines.pop()
    if not lines or lines[0].split("\t") != HEADER:
        raise InputError(f"{path}: not a codegen-baseline.sh table (its header is not {chr(9).join(HEADER)!r})")
    if len(lines) < 2 or not lines[-1].startswith("TOTAL("):
        raise InputError(f"{path}: no TOTAL row at its end (an incomplete table)")
    total = lines[-1].split("\t")
    m = TOTAL_RE.fullmatch(total[0])
    if len(total) != 5 or not m:
        raise InputError(f"{path}: a malformed TOTAL row")
    levels = level if isinstance(level, tuple) else (level,)
    if total[1] not in levels:
        raise InputError(f"{path}: its TOTAL row names level {total[1]}, but it is given for {','.join(levels)}")
    sums = [nat(x, f"{path}: TOTAL row") for x in total[2:]]
    rows = {}
    text = [0]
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
            text[0] += nat(f[2], f"{path}:{n}: text_bytes")
            rows[name] = ("ok", nat(f[3], f"{path}:{n}: compileUnit_ns"), nat(f[4], f"{path}:{n}: wall_ns"))
        elif st in ("rejected", "failed"):
            if f[2:] != ["-", "-", "-"]:
                raise InputError(f"{path}:{n}: a {st} row with figures")
            rows[name] = (st, None, None)
        else:
            raise InputError(f"{path}:{n}: unknown status {st!r}")
    if status == 0 and any(v[0] == "failed" for v in rows.values()):
        raise InputError(f"{path}: a failed row, but its run is given exit status 0 (codegen-baseline.sh exits 1 then)")
    oks = [v for v in rows.values() if v[0] == "ok"]
    if int(m.group(1)) != len(oks) or sums != [text[0], sum(v[1] for v in oks), sum(v[2] for v in oks)]:
        raise InputError(f"{path}: its TOTAL row does not agree with its rows (a truncated or edited table)")
    return {"path": path, "level": total[1], "status": status, "rows": rows}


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


def fmt3(x):
    """`x` as a percentage, rounded exactly to three decimals, with the
    sign of `x` itself (a small saving shows as -0.000)."""
    q = round(x * 100000)
    return f"{'-' if x < 0 else '+'}{abs(q) // 1000}.{abs(q) % 1000:03d} %"


def pct(x, cap=None):
    if x is None:
        return "-"
    shown = fmt3(x)
    if cap is not None and x != cap and shown == fmt3(cap):
        shown += " (above the cap)" if x > cap else " (below the cap)"
    return shown


def check(name, cap, runs, num_plus, num_minus, den, out):
    """One cap at one level, on both sets: 'holds', 'fails' or 'inconclusive'."""
    conclusive = []
    exceeds = False
    for set_name, prefix in SETS:
        fig, ok, reasons, n = set_figure(runs, num_plus, num_minus, den, prefix, 2)
        cu, _, _, _ = set_figure(runs, num_plus, num_minus, den, prefix, 1)
        state = "conclusive" if ok else "inconclusive: " + "; ".join(reasons)
        out.append(f"{name} {set_name}: wall_ns {pct(fig, cap)} over {n} paired file(s), {state}"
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


def parse_levels(kind, spec, allowed):
    lvs = tuple(spec.split(","))
    for lv in lvs:
        if lv not in allowed:
            raise InputError(f"{kind} {spec}: {lv} is not one of {', '.join(allowed)}")
    if len(set(lvs)) != len(lvs):
        raise InputError(f"{kind} {spec}: a level listed twice")
    return lvs


def name_of(lvs):
    return ",".join(lvs)


def main(argv):
    # File names are bytes the producer took as they were: report them
    # with their undecodable bytes escaped.
    for stream in (sys.stdout, sys.stderr):
        stream.reconfigure(errors="backslashreplace")
    ap = argparse.ArgumentParser(prog="compile_caps.py", description="The compile-time caps (docs/OPTIMISATIONS.md).")
    ap.add_argument("--p0", nargs=2, metavar=("FILE", "STATUS"), action="append", default=[])
    ap.add_argument("--p0-levels", metavar="LEVELS", action="append", default=[])
    ap.add_argument("--pr", nargs=3, metavar=("LEVELS", "FILE", "STATUS"), action="append", default=[])
    ap.add_argument("--base", nargs=3, metavar=("LEVELS", "FILE", "STATUS"), action="append", default=[])
    try:
        a = ap.parse_args(argv)
    except SystemExit as e:
        return 2 if e.code else 0
    try:
        def status(s):
            return nat(s, "STATUS")
        if len(a.p0) != 1:
            raise InputError(f"--p0 given {len(a.p0)} times: it is needed exactly once")
        p0 = read_table(a.p0[0][0], "O0", status(a.p0[0][1]))
        if len(a.p0_levels) > 1:
            raise InputError("--p0-levels given twice")
        p0_also = parse_levels("--p0-levels", a.p0_levels[0], LEVELS) if a.p0_levels else ()
        p0["levels"] = ("O0",) + p0_also
        runs = {}
        for kind, given, allowed in (("--pr", a.pr, LEVELS), ("--base", a.base, BASE_LEVELS)):
            runs[kind] = []
            seen = set()
            for spec, path, st in given:
                lvs = parse_levels(kind, spec, allowed)
                for lv in lvs:
                    if lv in seen:
                        raise InputError(f"{kind} {lv}: given twice")
                    seen.add(lv)
                r = read_table(path, lvs, status(st))
                r["levels"] = lvs
                runs[kind].append(r)
        pr, base = runs["--pr"], runs["--base"]
        pr_levels = {lv for r in pr for lv in r["levels"]}
        both = sorted(pr_levels & set(p0_also), key=LEVELS.index)
        if both:
            raise InputError(f"{','.join(both)}: in a --pr and in --p0-levels")
        missing = [lv for lv in LEVELS if lv not in pr_levels and lv not in p0_also]
        if missing:
            raise InputError(f"{','.join(missing)}: in no --pr and not in --p0-levels (every pipeline is to be accounted for)")
        if not base:
            raise InputError("no --base run: the per-pass cap needs one, at each level the pass joins")
        pr_at = {lv: r for r in pr for lv in r["levels"]}
        for lv in p0["levels"]:
            pr_at[lv] = p0
        # The per-pass checks: one for each distinct pair of runs.
        pairs = []
        for b in base:
            for lv in b["levels"]:
                if lv not in pr_at:
                    raise InputError(f"--base {lv}: no --pr stands for {lv}")
                p = pr_at[lv]
                for q in pairs:
                    if q[0] is p and q[1] is b:
                        q[2].append(lv)
                        break
                else:
                    pairs.append((p, b, [lv]))
    except InputError as e:
        print(f"compile_caps: {e}", file=sys.stderr)
        return 2
    out = []
    per = [check(f"per pass at {name_of(lvs)}", PER_PASS_CAP, [p, b, p0] if p is not p0 else [b, p0], p, b, p0, out)
           for p, b, lvs in pairs]
    allp = [check(f"all passes at {name_of(r['levels'])}", ALL_PASSES_CAP, [r, p0], r, p0, p0, out) for r in pr]
    out.append(f"per-pass cap: {combine(per)}")
    out.append(f"all-passes cap: {combine(allp)}")
    overall = combine([combine(per), combine(allp)])
    out.append(f"compile_caps: {overall}")
    print("\n".join(out))
    return {"holds": 0, "fails": 1, "inconclusive": 3}[overall]


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
