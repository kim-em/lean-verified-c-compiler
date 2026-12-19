"""Unit tests of scripts/compile_caps.py, the compile-time cap calculator
(docs/OPTIMISATIONS.md, *Compile-time caps*; run by tests/run.sh, area
scripts). Writes small codegen-baseline.sh tables and checks each
verdict and its exit status: holds 0, fails 1, input error 2,
inconclusive 3. Needs no Lean build. Prints one PASS/FAIL line per test,
then "compile-caps: N tests"; exits 1 if any fails. Scratch goes to
$TMPDIR, else /var/tmp.
Usage: python3 -I tests/compile_caps_test.py"""
import os
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CALC = os.path.join(ROOT, "scripts", "compile_caps.py")

fails = 0
count = 0


def check(name, ok, why=""):
    global fails, count
    count += 1
    print(("PASS " if ok else "FAIL ") + "compile-caps: " + name + ("" if ok else f" ({str(why)[:2000]})"))
    if not ok:
        fails += 1


work = tempfile.mkdtemp(prefix="vcc-compile-caps-test-", dir=os.environ.get("TMPDIR") or "/var/tmp")
n_tab = 0


def table(level, rows, total=True, header="file\tstatus\ttext_bytes\tcompileUnit_ns\twall_ns"):
    """A table: rows are (file, wall) for ok files with compileUnit = wall // 2,
    (file, wall, cu) to set it, or (file, 'rejected'|'failed'). Its TOTAL
    row sums the ok rows as codegen-baseline.sh's does; `total` a string
    replaces it, False omits it."""
    global n_tab
    n_tab += 1
    path = os.path.join(work, f"t{n_tab}.tsv")
    lines = [header]
    ok = 0
    for r in rows:
        if isinstance(r[1], str):
            lines.append(f"{r[0]}\t{r[1]}\t-\t-\t-")
        else:
            cu = r[2] if len(r) > 2 else r[1] // 2
            lines.append(f"{r[0]}\tok\t100\t{cu}\t{r[1]}")
            ok += 1
    if total is True:
        oks = [r for r in rows if not isinstance(r[1], str)]
        cus = sum(r[2] if len(r) > 2 else r[1] // 2 for r in oks)
        lines.append(f"TOTAL({ok} ok)\t{level}\t{100 * ok}\t{cus}\t{sum(r[1] for r in oks)}")
    elif total:
        lines.append(total)
    with open(path, "w") as fh:
        fh.write("\n".join(lines) + "\n")
    return path


def run(*args):
    p = subprocess.run([sys.executable, "-I", CALC, *args], capture_output=True, text=True)
    return p.returncode, p.stdout + p.stderr


def rows(t, g):
    """Two tests/ files and two gen/ files with these total walls."""
    return [("tests/a.c", t // 2), ("tests/b.c", t - t // 2), ("gen/slice-1.c", g // 2), ("gen/ctl-1.c", g - g // 2)]


P0 = table("O0", rows(1000, 1000))

# Every level but O0 sharing one PR pipeline, the usual case of a
# fixture: one --pr run stands for them all.
ALL = "O1,O2,O3,Os,Og"


def case(pr_t, pr_g, base_t, base_g, p0=P0, pr_status="0", base_status="0", p0_status="0", level="O1"):
    pr = table(level, rows(pr_t, pr_g))
    base = table(level, rows(base_t, base_g))
    return run("--p0", p0, p0_status, "--pr", ALL if level == "O1" else level, pr, pr_status,
               "--base", level, base, base_status)


try:
    # Holds: +3 % per pass, +10 % all passes, on both sets.
    rc, out = case(1100, 1100, 1070, 1070)
    check("both caps hold on both sets: exit 0", rc == 0 and "compile_caps: holds" in out
          and "per pass at O1 tests: wall_ns +3.000 %" in out and "all passes at O1,O2,O3,Os,Og gen: wall_ns +10.000 %" in out, (rc, out))
    # Exactly at the cap holds: 5 % per pass, 20 % all passes.
    rc, out = case(1200, 1200, 1150, 1150)
    check("a figure equal to its cap holds", rc == 0 and "the 5 % cap holds" in out and "the 20 % cap holds" in out, (rc, out))
    # Just above the per-pass cap on one set.
    rc, out = case(1100, 1100, 1049, 1070)
    check("per pass above 5 % on tests/ only: fails, exit 1", rc == 1 and "per-pass cap: fails" in out
          and "all-passes cap: holds" in out, (rc, out))
    # All passes above 20 % on gen/.
    rc, out = case(1100, 1201, 1100, 1200)
    check("all passes above 20 % on gen/: fails", rc == 1 and "all-passes cap: fails" in out, (rc, out))
    # A failure decides even when the other set is inconclusive.
    pr = table("O1", rows(1100, 1000) + [])
    base = table("O1", [("tests/a.c", 500), ("tests/b.c", 500), ("gen/slice-1.c", "rejected"), ("gen/ctl-1.c", 500)])
    rc, out = run("--p0", P0, "0", "--pr", ALL, pr, "0", "--base", "O1", base, "0")
    check("a conclusive failure decides whatever the other set: fails", rc == 1 and "per-pass cap: fails" in out
          and "per pass at O1 gen" in out and "ok in one run but not in all" in out, (rc, out))
    # Inconclusive: a run that did not exit 0.
    rc, out = case(1100, 1100, 1070, 1070, pr_status="1")
    check("a run that exited 1: inconclusive, exit 3", rc == 3 and "compile_caps: inconclusive" in out
          and "did not exit 0" in out, (rc, out))
    rc, out = case(1100, 1100, 1070, 1070, p0_status="130")
    check("P_0's run interrupted: inconclusive, exit 3", rc == 3, (rc, out))
    # Inconclusive: a file ok in one run but rejected in another.
    pr = table("O1", rows(1100, 1100))
    base = table("O1", [("tests/a.c", 535), ("tests/b.c", "rejected"), ("gen/slice-1.c", 535), ("gen/ctl-1.c", 535)])
    rc, out = run("--p0", P0, "0", "--pr", ALL, pr, "0", "--base", "O1", base, "0")
    check("an unpaired file: that set inconclusive, the cap inconclusive", rc == 3
          and "per pass at O1 tests: wall_ns" in out and "per-pass cap: inconclusive" in out, (rc, out))
    # Inconclusive: no paired inputs in a set.
    p0 = table("O0", [("tests/a.c", 500), ("tests/b.c", 500)])
    pr = table("O1", [("tests/a.c", 520), ("tests/b.c", 520)])
    base = table("O1", [("tests/a.c", 510), ("tests/b.c", 510)])
    rc, out = run("--p0", p0, "0", "--pr", ALL, pr, "0", "--base", "O1", base, "0")
    check("an empty set (no gen/ files): inconclusive", rc == 3 and "no paired inputs" in out, (rc, out))
    # Inconclusive: a zero denominator.
    p0 = table("O0", [("tests/a.c", 0), ("gen/x.c", 0)])
    pr = table("O1", [("tests/a.c", 1), ("gen/x.c", 1)])
    base = table("O1", [("tests/a.c", 1), ("gen/x.c", 1)])
    rc, out = run("--p0", p0, "0", "--pr", ALL, pr, "0", "--base", "O1", base, "0")
    check("a zero denominator: inconclusive", rc == 3 and "denominator is not positive" in out, (rc, out))
    # Inconclusive is distinct from holds even when the conclusive set holds.
    rc, out = case(1100, 1100, 1070, 1070, base_status="2")
    check("a cap with both sets inconclusive aggregates to inconclusive, never exit 0", rc == 3
          and "per pass at O1: the 5 % cap inconclusive" in out, (rc, out))
    # compileUnit decides nothing.
    p0 = table("O0", [("tests/a.c", 1000, 1), ("gen/x.c", 1000, 1)])
    pr = table("O1", [("tests/a.c", 1010, 900), ("gen/x.c", 1010, 900)])
    base = table("O1", [("tests/a.c", 1000, 1), ("gen/x.c", 1000, 1)])
    rc, out = run("--p0", p0, "0", "--pr", ALL, pr, "0", "--base", "O1", base, "0")
    check("compileUnit is reported and does not decide", rc == 0 and "compileUnit_ns +89900.000 %" in out, (rc, out))
    # Two levels: holds at O1, fails at Os.
    pr1, b1 = table("O1", rows(1100, 1100)), table("O1", rows(1070, 1070))
    prs, bs = table("Os", rows(1100, 1100)), table("Os", rows(1000, 1000))
    rc, out = run("--p0", P0, "0", "--pr", "O1,O2,O3,Og", pr1, "0", "--base", "O1", b1, "0",
                  "--pr", "Os", prs, "0", "--base", "Os", bs, "0")
    check("per pass at two levels, failing at one: fails", rc == 1 and "per pass at O1: the 5 % cap holds" in out
          and "per pass at Os: the 5 % cap fails" in out, (rc, out))
    # The sums, not the per-file ratios: one file +100 %, another -5.56 %.
    p0 = table("O0", [("tests/a.c", 100), ("tests/b.c", 900), ("gen/x.c", 1000)])
    pr = table("O1", [("tests/a.c", 200), ("tests/b.c", 850), ("gen/x.c", 1000)])
    base = table("O1", [("tests/a.c", 100), ("tests/b.c", 900), ("gen/x.c", 1000)])
    rc, out = run("--p0", p0, "0", "--pr", ALL, pr, "0", "--base", "O1", base, "0")
    check("figures are taken from the sums", rc == 0 and "per pass at O1 tests: wall_ns +5.000 %" in out, (rc, out))
    # The per-pass cap at O0 (a baseline change): P_L is P_0; +6 % at O0
    # fails though +3 % at O1 holds.
    b0 = table("O0", rows(940, 940))
    pr1, b1 = table("O1", rows(1100, 1100)), table("O1", rows(1070, 1070))
    rc, out = run("--p0", P0, "0", "--base", "O0", b0, "0", "--pr", ALL, pr1, "0", "--base", "O1", b1, "0")
    check("per pass at O0, P_0 standing for P_L: fails at O0", rc == 1
          and "per pass at O0 tests: wall_ns +6.000 %" in out and "per pass at O0: the 5 % cap fails" in out
          and "per pass at O1: the 5 % cap holds" in out and "all passes at O0" not in out, (rc, out))
    # One PR run standing for O1 and O2, against two base runs: two
    # per-pass checks, one all-passes check.
    prx = table("O1", rows(1100, 1100))
    b1, b2 = table("O1", rows(1070, 1070)), table("O2", rows(1060, 1060))
    rc, out = run("--p0", P0, "0", "--pr", "O1,O2", prx, "0", "--base", "O1", b1, "0", "--base", "O2", b2, "0",
                  "--p0-levels", "O3,Os,Og")
    check("a shared PR pipeline: per pass at each level, all passes once", rc == 0
          and "per pass at O1: the 5 % cap holds" in out and "per pass at O2: the 5 % cap holds" in out
          and out.count("all passes at O1,O2: the 20 % cap") == 1, (rc, out))
    # A base run standing for two levels whose PR runs agree: one check.
    rc, out = run("--p0", P0, "0", "--pr", "O1,O2", prx, "0", "--base", "O1,O2", b1, "0", "--p0-levels", "O3,Os,Og")
    check("a shared base and PR pipeline: one per-pass check", rc == 0
          and out.count("per pass at O1,O2: the 5 % cap") == 1, (rc, out))
    # A figure just above the cap is marked so.
    big = 1000000
    p0 = table("O0", rows(big, big))
    pr = table("O1", rows(big + 100000, big + 100000))
    base = table("O1", rows(big + 100000 - 50001, big + 100000 - 50000))
    rc, out = run("--p0", p0, "0", "--pr", ALL, pr, "0", "--base", "O1", base, "0")
    check("a figure that rounds to its cap is marked", rc == 1
          and "per pass at O1 tests: wall_ns +5.000 % (above the cap)" in out
          and "per pass at O1 gen: wall_ns +5.000 % over" in out, (rc, out))
    # A saving that rounds to zero keeps its sign.
    rc, out = case(big, big, big + 1, big + 1, p0=table("O0", rows(big, big)))
    check("a small saving prints as -0.000", rc == 0 and "per pass at O1 tests: wall_ns -0.000 %" in out, (rc, out))
    # One base run standing for O1 and O2 against two PR pipelines: each
    # level paired with its own PR run.
    bshared = table("O1", rows(1100, 1100))
    pr1, pr2 = table("O1", rows(1100, 1100)), table("O2", rows(1170, 1170))
    rc, out = run("--p0", P0, "0", "--pr", "O1", pr1, "0", "--pr", "O2,O3,Os,Og", pr2, "0",
                  "--base", "O1,O2", bshared, "0")
    check("a shared base against two PR pipelines: per pass fails at O2 only", rc == 1
          and "per pass at O1: the 5 % cap holds" in out and "per pass at O2: the 5 % cap fails" in out
          and "all passes at O1: the 20 % cap holds" in out and "all passes at O2,O3,Os,Og: the 20 % cap holds" in out,
          (rc, out))
    # A figure just below the cap is marked so, and holds.
    p0 = table("O0", rows(big, big))
    pr = table("O1", rows(big + 100000, big + 100000))
    base = table("O1", rows(big + 50001, big + 50001))
    rc, out = run("--p0", p0, "0", "--pr", ALL, pr, "0", "--base", "O1", base, "0")
    check("a figure just below its cap is marked and holds", rc == 0
          and "per pass at O1 tests: wall_ns +5.000 % (below the cap)" in out, (rc, out))
    # Across caps: the per-pass cap inconclusive, the all-passes cap failing.
    rc, out = case(1300, 1300, 1270, 1270, base_status="1")
    check("per pass inconclusive, all passes failing: fails, exit 1", rc == 1
          and "per-pass cap: inconclusive" in out and "all-passes cap: fails" in out, (rc, out))
    # A level whose PR pipeline is -O0's: P_0 stands for it, in the
    # per-pass cap there and with no all-passes check.
    bog = table("Og", rows(980, 980))
    pr1, b1 = table("O1", rows(1100, 1100)), table("O1", rows(1070, 1070))
    rc, out = run("--p0", P0, "0", "--p0-levels", "Og", "--pr", "O1,O2,O3,Os", pr1, "0",
                  "--base", "Og", bog, "0", "--base", "O1", b1, "0")
    check("--p0-levels: per pass at Og against P_0, all passes once", rc == 0
          and "per pass at Og tests: wall_ns +2.000 %" in out and "all passes at Og" not in out
          and out.count("the 20 % cap") == 1, (rc, out))
    # Every level's PR pipeline -O0's (no optional work enabled at any
    # level): no --pr at all.
    rc, out = run("--p0", P0, "0", "--p0-levels", ALL, "--base", "O0,O1,O2,O3,Os,Og", table("O0", rows(980, 980)), "0")
    check("every PR pipeline -O0's, no --pr: per pass once, no all-passes check", rc == 0
          and "per pass at O0,O1,O2,O3,Os,Og: the 5 % cap holds" in out and "the 20 % cap" not in out, (rc, out))
    # An all-passes-only pipeline: Os has no --base, and fails the 20 % cap.
    prs = table("Os", rows(1100, 1250))
    rc, out = run("--p0", P0, "0", "--pr", "O1,O2,O3,Og", pr1, "0", "--base", "O1", b1, "0", "--pr", "Os", prs, "0")
    check("a pipeline with no --base still gets the all-passes cap: fails", rc == 1
          and "per-pass cap: holds" in out and "all passes at Os: the 20 % cap fails" in out, (rc, out))
    # Rounding is exact: just below 19.9995 % prints 19.999.
    p0 = table("O0", [("tests/a.c", 1000000159999), ("gen/x.c", 1000)])
    pr = table("O1", [("tests/a.c", 1199995191998), ("gen/x.c", 1000)])
    base = table("O1", [("tests/a.c", 1199995191998), ("gen/x.c", 1000)])
    rc, out = run("--p0", p0, "0", "--pr", ALL, pr, "0", "--base", "O1", base, "0")
    check("figures are rounded exactly", rc == 0 and "all passes at O1,O2,O3,Os,Og tests: wall_ns +19.999 % over" in out,
          (rc, out))
    # A file ok in P_0 and absent from the other runs: unpaired.
    p0 = table("O0", rows(1000, 1000) + [("tests/c.c", 100)])
    rc, out = run("--p0", p0, "0", "--pr", ALL, table("O1", rows(1100, 1100)), "0",
                  "--base", "O1", table("O1", rows(1070, 1070)), "0")
    check("a file absent from some runs: that set inconclusive, its figure over the paired files", rc == 3
          and "per pass at O1 tests: wall_ns +3.000 % over 2 paired file(s), inconclusive" in out
          and "all passes at O1,O2,O3,Os,Og tests: wall_ns +10.000 % over 2 paired file(s), inconclusive" in out
          and "ok in one run but not in all (first tests/c.c)" in out, (rc, out))
    # A net saving: the PR at 900 against a base and P_0 at 1000.
    rc, out = case(900, 900, 1000, 1000)
    check("a net saving is negative and holds", rc == 0 and "per pass at O1 tests: wall_ns -10.000 %" in out
          and "all passes at O1,O2,O3,Os,Og tests: wall_ns -10.000 %" in out, (rc, out))
    # A file name that is not UTF-8: read as the producer wrote it, and
    # reported with its byte escaped.
    path = os.path.join(work, "latin1.tsv")
    with open(path, "wb") as fh:
        fh.write(b"file\tstatus\ttext_bytes\tcompileUnit_ns\twall_ns\n"
                 b"gen/x.c\tok\t100\t5\t1000\ntests/b.c\tok\t100\t5\t1000\ntests/caf\xe9.c\tok\t100\t5\t10\n"
                 b"TOTAL(3 ok)\tO1\t300\t15\t2010\n")
    p0 = table("O0", [("tests/b.c", 1000), ("gen/x.c", 1000)])
    base = table("O1", [("tests/b.c", 1000), ("gen/x.c", 1000)])
    rc, out = run("--p0", p0, "0", "--pr", ALL, path, "0", "--base", "O1", base, "0")
    check("a file name that is not UTF-8 is read, and reported escaped", rc == 3
          and "(first tests/caf\\udce9.c)" in out, (rc, out))
    # Input errors.
    good_pr, good_base = table("O1", rows(1100, 1100)), table("O1", rows(1070, 1070))
    rc, out = run("--p0", P0, "0", "--pr", ALL, good_pr, "0", "--base", "Os", good_base, "0")
    check("a --base whose TOTAL names another level: exit 2", rc == 2 and "names level O1" in out, (rc, out))
    rc, out = run("--p0", P0, "0", "--pr", "O1", good_pr, "0", "--base", "O1", good_base, "0")
    check("a level in no --pr and not in --p0-levels: exit 2", rc == 2
          and "O2,O3,Os,Og: in no --pr and not in --p0-levels" in out, (rc, out))
    rc, out = run("--p0", P0, "0", "--p0-levels", "O1", "--pr", ALL, good_pr, "0", "--base", "O1", good_base, "0")
    check("a level in a --pr and in --p0-levels: exit 2", rc == 2 and "O1: in a --pr and in --p0-levels" in out, (rc, out))
    rc, out = run("--p0", P0, "0", "--p0-levels", "O0", "--pr", ALL, good_pr, "0", "--base", "O1", good_base, "0")
    check("--p0-levels O0: exit 2", rc == 2 and "not one of" in out, (rc, out))
    rc, out = run("--p0", P0, "0", "--pr", ALL, good_pr, "0")
    check("no --base: exit 2", rc == 2 and "no --base" in out, (rc, out))
    rc, out = run("--p0", P0, "0", "--pr", ALL, good_pr, "0", "--pr", ALL, good_pr, "0", "--base", "O1", good_base, "0")
    check("a level given twice: exit 2", rc == 2 and "given twice" in out, (rc, out))
    rc, out = run("--p0", good_pr, "0", "--pr", ALL, good_pr, "0", "--base", "O1", good_base, "0")
    check("a P_0 table not at O0: exit 2", rc == 2, (rc, out))
    rc, out = run("--p0", P0, "0", "--pr", "O0", P0, "0", "--base", "O0", P0, "0")
    check("--pr O0: exit 2", rc == 2 and "not one of" in out, (rc, out))
    rc, out = run("--p0", P0, "0", "--pr", ALL, table("O1", rows(1, 1), total=False), "0", "--base", "O1", good_base, "0")
    check("a table without its TOTAL row: exit 2", rc == 2 and "no TOTAL row" in out, (rc, out))
    rc, out = run("--p0", P0, "0", "--pr", ALL, table("O1", rows(1, 1), header="file\tstatus"), "0",
                  "--base", "O1", good_base, "0")
    check("a table with another header: exit 2", rc == 2 and "not a codegen-baseline.sh table" in out, (rc, out))
    rc, out = run("--p0", P0, "0", "--pr", ALL, table("O1", [("tests/a.c", 1), ("tests/a.c", 2)]), "0",
                  "--base", "O1", good_base, "0")
    check("a file twice: exit 2", rc == 2 and "appears twice" in out, (rc, out))
    rc, out = run("--p0", P0, "0", "--pr", ALL, table("O1", [("other/a.c", 1)]), "0", "--base", "O1", good_base, "0")
    check("a file in neither set: exit 2", rc == 2 and "neither timing set" in out, (rc, out))
    rc, out = run("--p0", P0, "0", "--p0", table("O0", rows(1010, 1010)), "0", "--pr", ALL, good_pr, "0",
                  "--base", "O1", good_base, "0")
    check("--p0 given twice: exit 2", rc == 2 and "--p0 given 2 times" in out, (rc, out))
    rc, out = run("--pr", ALL, good_pr, "0", "--base", "O1", good_base, "0")
    check("no --p0: exit 2", rc == 2 and "--p0 given 0 times" in out, (rc, out))
    rc, out = run("--p0", P0, "0", "--pr", "O1,O2", good_pr, "0", "--pr", "O2", good_pr, "0",
                  "--base", "O1", good_base, "0")
    check("a level in two --pr: exit 2", rc == 2 and "given twice" in out, (rc, out))
    bad_total = table("O1", rows(1100, 1100), total="TOTAL(4 ok)\tO1\tx\ty\tz")
    rc, out = run("--p0", P0, "0", "--pr", ALL, bad_total, "0", "--base", "O1", good_base, "0")
    check("a TOTAL row with figures that are not numbers: exit 2", rc == 2 and "TOTAL row" in out, (rc, out))
    short_total = table("O1", rows(1100, 1100), total="TOTAL(\tO1\t1\t1\t1")
    rc, out = run("--p0", P0, "0", "--pr", ALL, short_total, "0", "--base", "O1", good_base, "0")
    check("a truncated TOTAL row: exit 2", rc == 2 and "malformed TOTAL row" in out, (rc, out))
    off_total = table("O1", rows(1100, 1100), total="TOTAL(3 ok)\tO1\t300\t1\t1")
    rc, out = run("--p0", P0, "0", "--pr", ALL, off_total, "0", "--base", "O1", good_base, "0")
    check("a TOTAL row that disagrees with the rows: exit 2", rc == 2 and "does not agree" in out, (rc, out))
    count_off = table("O1", rows(1100, 1100), total=f"TOTAL(3 ok)\tO1\t400\t1100\t2200")
    rc, out = run("--p0", P0, "0", "--pr", ALL, count_off, "0", "--base", "O1", good_base, "0")
    check("a TOTAL row with the right sums and a wrong count: exit 2", rc == 2 and "does not agree" in out, (rc, out))
    sum_off = table("O1", rows(1100, 1100), total=f"TOTAL(4 ok)\tO1\t400\t1100\t2201")
    rc, out = run("--p0", P0, "0", "--pr", ALL, sum_off, "0", "--base", "O1", good_base, "0")
    check("a TOTAL row with the right count and a wrong sum: exit 2", rc == 2 and "does not agree" in out, (rc, out))
    text_off = table("O1", rows(1100, 1100), total=f"TOTAL(4 ok)\tO1\t401\t1100\t2200")
    rc, out = run("--p0", P0, "0", "--pr", ALL, text_off, "0", "--base", "O1", good_base, "0")
    check("a TOTAL row with only text_bytes wrong: exit 2", rc == 2 and "does not agree" in out, (rc, out))
    cu_off = table("O1", rows(1100, 1100), total=f"TOTAL(4 ok)\tO1\t400\t1101\t2200")
    rc, out = run("--p0", P0, "0", "--pr", ALL, cu_off, "0", "--base", "O1", good_base, "0")
    check("a TOTAL row with only compileUnit_ns wrong: exit 2", rc == 2 and "does not agree" in out, (rc, out))
    good_tot = table("O1", rows(1100, 1100), total=f"TOTAL(4 ok)\tO1\t400\t1100\t2200")
    rc, out = run("--p0", P0, "0", "--pr", ALL, good_tot, "0", "--base", "O1", good_base, "0")
    check("the same TOTAL row with the right figures is accepted", rc == 0, (rc, out))
    failed = table("O1", rows(1100, 1100) + [("gen/bad.c", "failed")])
    rc, out = run("--p0", P0, "0", "--pr", ALL, failed, "0", "--base", "O1", good_base, "0")
    check("a failed row from a run given status 0: exit 2", rc == 2 and "a failed row" in out, (rc, out))
    rc, out = run("--p0", P0, "0", "--pr", ALL, failed, "1", "--base", "O1", good_base, "0")
    check("the same table given status 1: inconclusive", rc == 3, (rc, out))
    rc, out = run("--p0", P0, "x", "--pr", ALL, good_pr, "0", "--base", "O1", good_base, "0")
    check("a status that is not a number: exit 2", rc == 2, (rc, out))
    rc, out = run("--p0", P0)
    check("a malformed command line: exit 2", rc == 2, (rc, out))
finally:
    shutil.rmtree(work, ignore_errors=True)

print(f"compile-caps: {count} tests")
sys.exit(1 if fails else 0)
