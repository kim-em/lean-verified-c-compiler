"""Unit tests of scripts/daily_main.py, the report step of
scripts/daily-main.sh (run by tests/run.sh, area scripts): which failures a
run has, which are new against the earlier runs, and when an issue is filed,
with a stand-in for gh. Needs no Lean build and no network. Prints one
PASS/FAIL line per test, then "daily-main: N tests"; exits non-zero if any
fails. Scratch goes to $TMPDIR, else /var/tmp (/tmp is RAM on the dev host).
Usage: python3 -I tests/daily_main_test.py"""
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
HELPER = os.path.join(ROOT, "scripts", "daily_main.py")
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import daily_main as dm  # noqa: E402

fails = 0
count = 0


def check(name, ok, why=""):
    global fails, count
    count += 1
    print(("PASS " if ok else "FAIL ") + "daily-main: " + name + ("" if ok else f" ({str(why)[:2000]})"))
    if not ok:
        fails += 1


work = tempfile.mkdtemp(prefix="vcc-daily-main-test-", dir=os.environ.get("TMPDIR") or "/var/tmp")
state = os.path.join(work, "state")
wt = os.path.join(state, "wt")
os.makedirs(os.path.join(state, "runs"))
# The stand-in for gh: `issue list` (only of o/r's open issues, with their
# bodies) prints $GH_DIR/open.json; `issue create` records its title and body
# in created.jsonl and prints a URL. fail-list and fail-create make them fail.
gh_dir = os.path.join(work, "gh")
os.makedirs(gh_dir)
gh = os.path.join(work, "gh-stub")
with open(gh, "w") as f:
    f.write(f"""#!{sys.executable}
import json, os, sys
d = {gh_dir!r}
a = sys.argv[1:]
if a[:2] != ["-R", "o/r"]:
    sys.exit("wrong repository: " + " ".join(a))
if a[2:4] == ["issue", "list"]:
    if os.path.exists(os.path.join(d, "fail-list")) or "--state" not in a or a[a.index("--state") + 1] != "open" \\
       or "body" not in a[a.index("--json") + 1].split(","):
        sys.exit("list failed: " + " ".join(a))
    print(open(os.path.join(d, "open.json")).read() if os.path.exists(os.path.join(d, "open.json")) else "[]")
elif a[2:4] == ["issue", "create"]:
    if os.path.exists(os.path.join(d, "fail-create")):
        sys.exit("create failed")
    body = open(a[a.index("--body-file") + 1]).read()
    if len(body) > 65536:
        sys.exit("body is too long")
    title = a[a.index("--title") + 1]
    with open(os.path.join(d, "created.jsonl"), "a") as f:
        f.write(json.dumps(dict(title=title, body=body)) + "\\n")
    n = sum(1 for _ in open(os.path.join(d, "created.jsonl")))
    print(f"https://github.com/o/r/issues/{{1000 + n}}")
else:
    sys.exit("unexpected " + " ".join(a))
""")
os.chmod(gh, 0o755)
env = dict(os.environ, DAILY_MAIN_GH=gh)
CHECKS = ["fetch-c-testsuite", "fetch-actionlint", "build", "statement-deps", "check-axioms", "audit", "spec-imports", "pipefail-lint",
          "mutation-check-test", "tracker-test", "tests"]
counter = [0]


def created():
    p = os.path.join(gh_dir, "created.jsonl")
    return [json.loads(l) for l in open(p)] if os.path.exists(p) else []


def flag(name, on):
    p = os.path.join(gh_dir, name)
    if on:
        open(p, "w").close()
    elif os.path.exists(p):
        os.remove(p)


def open_issues(*issues):
    with open(os.path.join(gh_dir, "open.json"), "w") as f:
        json.dump([dict(number=n, title=t, body=b) for n, t, b in issues], f)


def make_run(tests=None, failing=(), logs=None, skip_after_build=False, setup=(), plan=True, missing=(),
             rc=None, tmp="tmp.AbC123xyz0", stage="done", unstarted=()):
    """A run directory. `tests`: tests/run.sh's output lines (None: it passed;
    TMP stands for a scratch path); `failing`: other checks that failed;
    `logs`: {check: lines} for their logs; `rc`: {check: status}; `missing`:
    checks with no status row; `unstarted`: of those, ones with no log."""
    counter[0] += 1
    run = os.path.join(state, "runs", f"2026{counter[0]:04d}T160000Z-abcdef012345")
    os.makedirs(os.path.join(run, "logs"))
    with open(os.path.join(run, "meta.json"), "w") as f:
        json.dump(dict(rev="abcdef0123456789" * 2 + "abcdefgh", subject="a subject",
                       date=f"run {counter[0]} 03:00 AEDT", wt=wt, state=state), f)
    if stage is not None:
        with open(os.path.join(run, "state.txt"), "w") as f:
            f.write(stage + "\n")
    if setup:
        with open(os.path.join(run, "setup.txt"), "w") as f:
            f.write("\n".join(setup) + "\n")
    if plan:
        with open(os.path.join(run, "plan.txt"), "w") as f:
            f.write("\n".join(CHECKS) + "\n")
    rows, rc = [], rc or {}
    for c in CHECKS:
        if skip_after_build and c not in ("fetch-c-testsuite", "fetch-actionlint", "build"):
            rows.append(f"{c}\tskip\t(the build failed)")
            continue
        if c == "tests":
            out = tests if tests is not None else ["PASS a", "PASS b", "---", "2 passed, 0 failed"]
            st = rc.get(c, 1 if any(l.startswith("FAIL ") for l in out) else 0)
            text = "\n".join(l.replace("TMP", f"{wt}/tests/out/{tmp}") for l in out) + "\n"
        else:
            st = rc.get(c, 1 if c in failing else 0)
            text = "\n".join((logs or {}).get(c, ["working", f"error: {c} broke"] if st else ["ok"])) + "\n"
        if c not in unstarted:
            with open(os.path.join(run, "logs", f"{c}.log"), "w") as f:
                f.write(text)
        if c not in missing:
            rows.append(f"{c}\t{st}\tcmd {c}")
    with open(os.path.join(run, "checks.tsv"), "w") as f:
        f.write("".join(l + "\n" for l in rows))
    return run


def report(run, *extra):
    try:
        r = subprocess.run([sys.executable, "-I", HELPER, "report", "--state", state, "--run", run,
                            "--slug", "o/r", *extra], capture_output=True, text=True, env=env, timeout=120)
    except subprocess.TimeoutExpired:
        r = subprocess.CompletedProcess([], 124, "", "timed out")
    try:
        rep = json.load(open(os.path.join(run, "report.json")))
    except (OSError, ValueError):
        rep = None
    return r, rep


def tests_out(*fails_, passed=5):
    return [f"PASS p{i}" for i in range(passed)] + [f"FAIL {x}" for x in fails_] + \
        ["---", f"{passed} passed, {len(fails_)} failed"]


def new(rep):
    return rep["new"] if rep else None


try:
    # --- A first run: every failure is new (no baseline), one issue filed.
    r, rep = report(make_run(tests=tests_out("fx: a by lean (rc=3)", "fx: driver link: TMP/err")))
    cs = created()
    check("first run: its failures are new, one issue filed",
          rep and len(rep["new"]) == 2 and len(cs) == 1 and r.returncode == 1, r.stdout + r.stderr)
    check("the title is 'Daily main run DATE AEDT: N new failures'",
          cs and cs[0]["title"] == "Daily main run run 1 03:00 AEDT: 2 new failures", cs and cs[0]["title"])
    check("the body names the failing tests, their output and the main revision",
          cs and "fx: a by lean (rc=3)" in cs[0]["body"] and "FAIL fx: driver link:" in cs[0]["body"]
          and "abcdef0123456789abcdef0123456789abcdefgh" in cs[0]["body"])
    check("the body records the failures' key hashes",
          cs and re.search(r"<!-- daily-main keys: [0-9a-f]{12} [0-9a-f]{12} -->", cs[0]["body"]))
    check("the worktree path in a key is normalised",
          rep and "tests: fx: driver link: <wt>/tests/out/tmp.XXXXXX/err" in rep["failures"], rep and list(rep["failures"]))
    first_body = cs[0]["body"] if cs else ""

    # --- Sydney time: AEDT in summer, AEST in winter.
    utc = dm.datetime.timezone.utc
    for when, want in [((2026, 12, 18, 16, 0), "2026-12-19 03:00 AEDT"), ((2026, 6, 18, 17, 0), "2026-06-19 03:00 AEST")]:
        got = dm.sydney(dm.datetime.datetime(*when, tzinfo=utc))
        check(f"Sydney time: {want}", got == want, got)

    # --- Normalisation itself.
    n = dm.Normaliser({"wt": wt, "state": state}, os.path.join(state, "runs", "R"))
    cases = [(f"{state}/runs/R/tmp/lean-cc.q8ZzP1/a.o", "<run>/tmp/XXXXXX/a.o"),
             (f"{state}/runs/R/x", "<run>/x"), (f"{wt}/tests/out/f", "<wt>/tests/out/f"), (f"{state}/lock", "<state>/lock"),
             ("in /var/tmp/vcc-lake.Ab12Cd/pkg/Fx.lean:3", "in /var/tmp/vcc-lake.XXXXXX/pkg/Fx.lean:3"),
             ("at 0x7ffd12345678 got 0x12345678", "at 0xADDR got 0x12345678"), ("seed 13: differs", "seed 13: differs"),
             ("in /var/tmp/seed-100013/a.c", "in /var/tmp/seed-100013/a.c"),
             ("ld: /tmp/cc9mp1RK.ltrans0.ltrans.o: bad", "ld: /tmp/ccXXXXXX.ltrans0.ltrans.o: bad"),
             ("a /tmp/tmpab3_x9qz/f", "a /tmp/tmpXXXXXX/f"), ("file tmp.c in tests/x.tmp.lean", "file tmp.c in tests/x.tmp.lean"),
             ("left: lean-cc.aB3dE9 .lean-cc-Q1w2E3", "left: lean-cc.XXXXXX .lean-cc-XXXXXX"),
             (f"{wt}/tests/out/l/lean-cc.Zz9yQ1/gcc", "<wt>/tests/out/l/lean-cc.XXXXXX/gcc"),
             ("vcc-tracker-classic-ab_c1x9z", "vcc-tracker-classic-XXXXXX"),
             ("a work-around in lean-cc.o, inv.123456", "a work-around in lean-cc.o, inv.123456"),
             ("a.c:3: runtime error: load of misaligned address 0x62cd01234567 for type", "a.c:3: runtime error: load of misaligned address 0xADDR for type"),
             ("==1==ERROR: AddressSanitizer: SEGV on pc 0x000000401136 bp 0x7ffc00000010 sp 0x1234567 value 0xdeadbeef",
              "==1==ERROR: AddressSanitizer: SEGV on pc 0xADDR bp 0xADDR sp 0xADDR value 0xdeadbeef"),
             ("FAIL elf: address 0x401020 is not in its section .text", "FAIL elf: address 0x401020 is not in its section .text"),
             ("../bench-cache-0123456789abcdef/c-testsuite/00107.c", "../bench-cache-MANIFEST/c-testsuite/00107.c"),
             ("CMakeFiles/cmTC_a11b2.dir/src.c.o", "CMakeFiles/cmTC_XXXXX.dir/src.c.o"),
             (f"{state}/runs/R/tmp/selftest.Ab12Cd/outdirs.x9Y8z7/shim.YerpV1/cc: bad", "<run>/tmp/XXXXXX/outdirs.XXXXXX/shim.XXXXXX/cc: bad"),
             (f"{state}/runs/R/tmp/w/build/config.status", "<run>/tmp/XXXXXX/build/config.status"),
             ("the decoder at 0x400000 refused", "the decoder at 0x400000 refused")]
    for a, b in cases:
        check(f"normalised: {b}", n(a) == b, n(a))

    # --- The same failures the next day (the mktemp name differs): nothing new.
    r, rep = report(make_run(tests=tests_out("fx: a by lean (rc=3)", "fx: driver link: TMP/err"), tmp="tmp.ZZZ999qqq1"))
    check("the same failures again (another mktemp suffix): none new, no issue",
          rep and rep["new"] == [] and len(created()) == 1, new(rep))

    # --- One more failure: one new, filed alone.
    r, rep = report(make_run(tests=tests_out("fx: a by lean (rc=3)", "fx: driver link: TMP/err", "seed 13: differs")))
    cs = created()
    check("a new failure among old ones: one issue for it alone",
          rep and rep["new"] == ["tests: seed 13: differs"] and len(cs) == 2
          and "fx: a by lean" not in cs[1]["body"].split("## New failures")[1], new(rep))
    check("singular title", cs and cs[-1]["title"].endswith(": 1 new failure"), cs and cs[-1]["title"])

    # --- It passes, then fails again while the first issue is open: covered.
    report(make_run())
    open_issues((1001, "Daily main run run 1 03:00 AEDT: 2 new failures", first_body),
                (7, "Unrelated", "<!-- daily-main keys: " + "0" * 12 + " -->"))
    r, rep = report(make_run(tests=tests_out("fx: a by lean (rc=3)")))
    check("a failure an open issue already lists: no issue filed",
          rep and rep["new"] == ["tests: fx: a by lean (rc=3)"] and len(created()) == 2 and "#1001" in (rep["issue"] or ""),
          rep and rep["issue"])
    report(make_run())
    r, rep = report(make_run(tests=tests_out("fx: a by lean (rc=3)", "other: broke")))
    check("failures an open issue lists only some of: filed", len(created()) == 3, rep and rep["issue"])
    open_issues((7, "Unrelated", first_body))
    report(make_run())
    r, rep = report(make_run(tests=tests_out("fx: a by lean (rc=3)")))
    check("an open issue with another title does not cover", len(created()) == 4, rep and rep["issue"])
    open_issues()

    # --- Filing fails: carried forward and filed by the next run.
    report(make_run())
    flag("fail-create", True)
    r, rep = report(make_run(tests=tests_out("late: broke")))
    check("gh issue create fails: the new failure is kept as unfiled",
          rep and list(rep["unfiled"]) == ["tests: late: broke"] and len(created()) == 4, rep)
    flag("fail-create", False)
    r, rep = report(make_run(tests=tests_out("late: broke")))
    check("the next run files the unfiled failure that still fails",
          rep and rep["unfiled"] == [] and len(created()) == 5 and "late: broke" in created()[-1]["body"]
          and "not filed then; still failing" in created()[-1]["body"], rep)
    r, rep = report(make_run(tests=tests_out("late: broke")))
    check("and once filed it is not new", rep and rep["new"] == [] and len(created()) == 5, rep)
    flag("fail-list", True)
    r, rep = report(make_run(tests=tests_out("late: broke", "listless: broke")))
    check("gh issue list fails: unfiled, not filed blind",
          rep and list(rep["unfiled"]) == ["tests: listless: broke"] and len(created()) == 5, rep)
    flag("fail-list", False)
    r, rep = report(make_run(tests=tests_out("late: broke", "listless: broke")), "--no-issue")
    check("--no-issue: still unfiled", rep and list(rep["unfiled"]) == ["tests: listless: broke"] and len(created()) == 5, rep)
    r, rep = report(make_run(tests=tests_out("late: broke", "listless: broke")))
    check("then filed", len(created()) == 6 and rep and rep["unfiled"] == [], rep)

    # --- A failure seen only on a day GitHub was down is filed by the next
    #     run even though it passes then; also across a skipped source.
    report(make_run())
    flag("fail-create", True)
    r, rep = report(make_run(tests=tests_out("once: broke")))
    flag("fail-create", False)
    r, rep = report(make_run())
    check("a failure unfiled during an outage is filed by the next (clean) run",
          len(created()) == 7 and "once: broke" in created()[-1]["body"]
          and "not failing in this run" in created()[-1]["body"], rep)
    flag("fail-create", True)
    r, rep = report(make_run(tests=tests_out("twice: broke")))
    flag("fail-create", False)
    r, rep = report(make_run(failing=["build"], skip_after_build=True), "--no-issue")
    r, rep = report(make_run(tests=tests_out("twice: broke")))
    check("an unfiled failure survives a run that skipped its source",
          rep and len(created()) == 8 and "twice: broke" in created()[-1]["body"], rep)

    # --- A failed build skips the rest: the next day's old test failures are
    #     not new against the run that skipped it. A gate check is compared
    #     by its name only (ledger ack 108).
    report(make_run(tests=tests_out("late: broke", "listless: broke")))
    blog = ["⚠ [1/9] Built A", "✖ [5/9] Building VerifiedCC.Foo (2.3s)", "error: VerifiedCC/Foo.lean:3:1: bad", "error: build failed"]
    r, rep = report(make_run(failing=["build"], logs={"build": blog}, skip_after_build=True))
    check("a failed build: the build is the failure", rep and rep["new"] == ["build failed"], new(rep))
    check("its body has the build log's last lines", bool(created()) and "VerifiedCC/Foo.lean:3:1: bad" in created()[-1]["body"])
    blog2 = [l.replace("Foo", "Bar") for l in blog]
    r, rep = report(make_run(failing=["build"], logs={"build": blog2}, skip_after_build=True))
    check("the build still failing, whatever its output: not new", rep and rep["new"] == [], new(rep))
    r, rep = report(make_run(tests=tests_out("late: broke", "listless: broke")))
    check("after it, the old test failures are not new (baseline: the last run that ran the tests)",
          rep and rep["new"] == [], new(rep))

    # --- A cut-short tests/run.sh: its FAIL lines count, and it is no baseline.
    r, rep = report(make_run(tests=["PASS a", "FAIL cut: x"], rc={"tests": 124}))
    check("a timed-out tests/run.sh: its FAIL lines and the cut are failures",
          rep and set(rep["new"]) == {"tests: cut: x", "tests: did not run to the end (exit status 124)"}, new(rep))
    check("and it is not a complete observation of the tests", rep and "tests" not in rep["complete"], rep and rep["complete"])
    r, rep = report(make_run(tests=["PASS a", "FAIL cut2: x"], missing=["tests"]))
    check("no status row (the suite killed): its FAIL lines and the cut are failures",
          rep and {"tests: cut2: x", "tests: did not run to the end (the suite stopped before it finished)"} <= set(rep["new"]),
          new(rep))
    r, rep = report(make_run(tests=tests_out("late: broke", "listless: broke")))
    check("after cut-short runs, the old failures are still not new", rep and rep["new"] == [], new(rep))

    # --- tests/run.sh without FAIL lines, or with a summary that disagrees.
    r, rep = report(make_run(tests=["lean-cc not built; run lake build"], rc={"tests": 1}))
    check("tests/run.sh stopping before its summary is a failure",
          rep and rep["new"] == ["tests: tests/run.sh stopped before its summary"], new(rep))
    r, rep = report(make_run(tests=["FAIL old", "---", "1 passed, 0 failed"], rc={"tests": 1}))
    check("exit 1 with no failure counted is a failure even beside a FAIL line",
          rep and "tests: tests/run.sh exited 1 with no failure counted" in rep["new"], new(rep))
    r, rep = report(make_run(tests=["PASS a", "---", "1 passed, 0 failed"], rc={"tests": 2}))
    check("tests/run.sh failing without a FAIL line is a failure",
          rep and "tests: tests/run.sh failed without a FAIL line" in rep["new"], new(rep))
    r, rep = report(make_run(tests=["---", "0 passed, 0 failed"]))
    check("tests/run.sh passing no test is a failure", rep and "tests: tests/run.sh passed no test" in rep["new"], new(rep))
    r, rep = report(make_run(tests=["PASS a", "---", "1 passed, 2 failed"], rc={"tests": 0}))
    check("a summary counting failures there are no FAIL lines for is a failure",
          rep and "tests: the summary counts more failures than there are FAIL lines" in rep["new"]
          and "tests: tests/run.sh exited 0 with failures counted" in rep["new"], new(rep))
    r, rep = report(make_run(tests=["PASS a", "---", "1 passed, 0 failed", "PASS late"], rc={"tests": 0}))
    check("a summary that is not the last line is no summary",
          rep and any(k.startswith("tests: tests/run.sh failed") or "stopped before its summary" in k for k in rep["new"]),
          new(rep))
    r, rep = report(make_run(tests=["PASS a", "---", "1 passed, 0 failed"], rc={"tests": 139}))
    check("a crash after the summary is a failure, and no baseline",
          rep and rep["new"] == ["tests: did not run to the end (exit status 139)"] and "tests" not in rep["complete"], new(rep))
    r, rep = report(make_run(tests=["PASS a", "---", "1 passed, 0 failed"], rc={"tests": 2}))
    check("an exit status other than 0 or 1 after the summary is a failure",
          rep and "tests: tests/run.sh exited 2 after its summary" in rep["new"], new(rep))

    # The rows as the launcher's installation check reads them too.
    def rows_run(lines, plan=None):
        d = tempfile.mkdtemp(dir=work)
        with open(os.path.join(d, "checks.tsv"), "w") as f:
            f.write("".join(l + "\n" for l in lines))
        if plan:
            with open(os.path.join(d, "plan.txt"), "w") as f:
                f.write("".join(l + "\n" for l in plan))
        return d
    rs = lambda d: subprocess.run([sys.executable, "-I", HELPER, "ran-suite", "--run", d], env=env).returncode
    check("ran-suite: a tests result", rs(rows_run(["build\t0\tb", "tests\t1\tt"])) == 0)
    check("ran-suite: a tests skip after a failed build", rs(rows_run(["build\t2\tb", "tests\tskip\tx"])) == 0)
    check("ran-suite: not a skip after two conflicting build rows",
          rs(rows_run(["build\t0\tb", "build\t1\tb", "tests\tskip\tx"])) == 1)
    check("ran-suite: not a skip after a build that passed", rs(rows_run(["build\t000\tb", "tests\tskip\tx"])) == 1)
    check("ran-suite: not a four-field row", rs(rows_run(["build\t1\tb", "tests\tskip\tx\ty"])) == 1)
    check("ran-suite: no tests row", rs(rows_run(["build\t0\tb"])) == 1)
    check("ran-suite: not a tests row followed by a malformed one", rs(rows_run(["build\t0\tb", "tests\t0\tt", "tests\t1\tt\tx"])) == 1)
    _, probs, rows = dm.read_plan_rows(rows_run(["audit\t0\ta", "audit\t1\ta\tx"]))
    check("a passing row and a malformed retry: no result", "audit" not in rows and len(probs) == 1, (rows, probs))
    _, probs, rows = dm.read_plan_rows(rows_run(["build\t000\tb", "audit\t01\ta", "x\t\tc", "y\t1\t"], ["tests", "build", "tests"]))
    check("statuses are made canonical; empty fields and repeated plan names are problems",
          rows == {"build": ("0", "b"), "audit": ("1", "a")} and len(probs) == 3, (rows, probs))
    r, rep = report(make_run(skip_after_build=True))
    check("checks skipped after a build that passed: a failure",
          rep and rep["new"] == ["setup: checks were skipped though the build did not fail"], new(rep))
    r, rep = report(make_run(plan=False, missing=CHECKS))
    check("a finished run with no suite and no reason: a failure",
          rep and rep["new"] == ["setup: the suite did not run, and no reason was recorded"], new(rep))
    report(make_run())
    r, rep = report(make_run(tests=["PASS a", "---", "1 passed, 0 failed (areas: scripts)"]))
    check("a run of some areas only is a failure, and no baseline",
          rep and rep["new"] == ["tests: tests/run.sh ran only some areas"] and "tests" not in rep["complete"], new(rep))
    # --- Setup, a gate check, a suite that stopped part way, repeats.
    report(make_run())
    gone = ["audit", "spec-imports", "pipefail-lint", "mutation-check-test", "tracker-test", "tests"]
    r, rep = report(make_run(missing=gone, unstarted=gone[1:], stage="suite"))
    check("gate checks the run has no result for (started or not) are not failures, nor observed",
          rep and set(rep["new"]) == {"setup: the run was interrupted (suite)",
                                      "tests: did not run to the end (the suite stopped before it finished)"}
          and not set(gone) & set(rep["complete"]), new(rep))
    r, rep = report(make_run(missing=gone, unstarted=gone))
    check("and in a run that finished: one setup failure names them",
          rep and set(rep["new"]) == {"setup: the suite stopped before it ran every check",
                                      "tests: did not run to the end (the suite stopped before it finished)"}
          and "no result for: audit, spec-imports" in json.dumps(rep["failures"]), new(rep))
    r, rep = report(make_run(failing=["audit"]))
    check("so a gate failing after a run that never reached it is new", rep and rep["new"] == ["audit failed"], new(rep))
    report(make_run())
    r, rep = report(make_run(tests=["PASS a", "FAIL cr: x\rFAIL phantom", "FAIL cr: x\ry", "---", "1 passed, 2 failed"]))
    check("a carriage return neither splits a line nor merges two",
          rep and len(rep["new"]) == 2 and not any("phantom" == k[-7:] and "\r" not in k for k in rep["new"])
          and len(set(rep["new"])) == 2 and all(k.startswith("tests: cr: x") for k in rep["new"]), new(rep))
    report(make_run())
    r, rep = report(make_run(setup=["could not make the worktree"], plan=False, missing=CHECKS))
    check("a setup error is a failure, and no check is counted as observed",
          rep and rep["new"] == ["setup: could not make the worktree"] and rep["complete"] == ["setup"], rep)
    r, rep = report(make_run(failing=["check-axioms"]))
    check("a failing gate check is a failure, by its name", rep and rep["new"] == ["check-axioms failed"], new(rep))
    r, rep = report(make_run(failing=["spec-imports"], logs={"spec-imports": ["FAIL spec-imports: a", "FAIL spec-imports: b"]}))
    check("a gate check's FAIL lines are not parsed: one failure by its name",
          rep and rep["new"] == ["spec-imports failed"] and "FAIL spec-imports: b" in json.dumps(rep["failures"]), new(rep))
    r, rep = report(make_run(tests=tests_out("dup", "dup")))
    check("the same FAIL line twice: two failures", rep and set(rep["new"]) == {"tests: dup", "tests: dup [2]"}, new(rep))
    r, rep = report(make_run(tests=tests_out("dup", "dup", "dup")))
    check("and a third occurrence is new", rep and rep["new"] == ["tests: dup [3]"], new(rep))
    r, rep = report(make_run(tests=tests_out("seed 14: differs")))
    r, rep = report(make_run(tests=tests_out("seed 15: differs")))
    check("numbers are kept: another seed failing is new", rep and rep["new"] == ["tests: seed 15: differs"], new(rep))
    r, rep = report(make_run())
    check("a clean run: exit 0, no failures", r.returncode == 0 and rep and rep["failures"] == {}, r.stdout)

    # --- Interruptions, signals, gate checks by name, overflow, long lines.
    r, rep = report(make_run(stage="suite"))
    check("a run whose state is not done was interrupted: a setup failure",
          rep and rep["new"] == ["setup: the run was interrupted (suite)"], new(rep))
    r, rep = report(make_run(plan=False, missing=CHECKS, stage=None))
    check("a run with no state at all: interrupted", rep and rep["new"] == ["setup: the run was interrupted (before its state was recorded)"], new(rep))
    report(make_run())
    r, rep = report(make_run(failing=["audit"], rc={"audit": 139}))
    check("a gate check killed by a signal is a failure by its name",
          rep and rep["new"] == ["audit failed"] and "exit status 139" in json.dumps(rep["failures"]), new(rep))
    r, rep = report(make_run(failing=["audit"], logs={"audit": ["audit: other output"]}))
    check("and failing again, with other output: not new", rep and rep["new"] == [], new(rep))
    report(make_run())
    r, rep = report(make_run(failing=["audit"]))
    check("failing after a day it passed: new again", rep and rep["new"] == ["audit failed"], new(rep))
    report(make_run())
    r, rep = report(make_run(tests=tests_out(*[f"e{i}" for i in range(dm.MAX_FAILS)])))
    check("exactly the bound of FAIL lines: compared one by one, a baseline",
          rep and len(rep["new"]) == dm.MAX_FAILS and "tests" in rep["complete"], rep and rep["new"][:3])
    report(make_run(tests=tests_out("before saturation")))
    big = [f"o{i}" for i in range(dm.MAX_FAILS + 3)]
    r, rep = report(make_run(tests=tests_out(*big)))
    check("past the bound of FAIL lines: one failure saying so, and no baseline",
          rep and rep["new"] == [f"tests: more than {dm.MAX_FAILS} FAIL lines"] and "tests" not in rep["complete"], rep and rep["new"])
    r, rep = report(make_run(tests=tests_out("before saturation", "after saturation")))
    check("after saturation, compared with the run before it",
          rep and rep["new"] == ["tests: after saturation"], new(rep))
    r, rep = report(make_run(tests=["PASS a", "---", "0 passed, 0 failed"], rc={"tests": 0}))
    check("a summary that passes nothing is no baseline", rep and "tests" not in rep["complete"], rep and rep["complete"])
    report(make_run())
    long1 = "L" * 20000 + "first"
    long2 = "L" * 20000 + "second"
    report(make_run(tests=tests_out(long1)))
    r, rep = report(make_run(tests=tests_out(long2)))
    check("two long FAIL lines differing past the cut are different failures",
          rep and len(rep["new"]) == 1 and len(rep["new"][0]) < 1600, rep and [len(k) for k in rep["new"]])
    report(make_run())

    # --- Filed, then stopped before the report: not filed again.
    before = len(created())
    run = make_run(tests=tests_out("stopped: after filing"))
    r, rep = report(run)
    filed_issue = (2000, created()[-1]["title"], created()[-1]["body"]) if len(created()) > before else (0, "", "")
    os.remove(os.path.join(run, "report.json"))
    with open(os.path.join(state, "pending.json"), "w") as f:
        f.write("{}")
    r, rep = report(run)
    check("a run that filed and stopped before its report does not file again on replay",
          len(created()) == before + 1 and rep is not None and rep["unfiled"] == [], rep and rep["issue"])
    os.remove(os.path.join(run, "report.json"))
    os.remove(os.path.join(run, "filed.json"))
    open_issues(filed_issue)
    r, rep = report(run)
    check("nor without its journal, when an open issue lists the batch",
          len(created()) == before + 1 and rep and "#2000" in (rep["issue"] or ""), rep and rep["issue"])
    try:
        with open(os.path.join(run, "filed.json")) as f:
            jc = json.load(f)
    except (OSError, ValueError):
        jc = None
    check("a batch an open issue covers is journaled, as a filed one is", jc == ["tests: stopped: after filing"], jc)
    os.remove(os.path.join(run, "report.json"))
    with open(os.path.join(run, "filed.json"), "w") as f:
        f.write("")
    r, rep = report(run)
    check("nor with an unreadable journal, when an open issue lists the batch",
          len(created()) == before + 1 and rep and "#2000" in (rep["issue"] or ""), rep and rep["issue"])
    open_issues()

    # --- Replaying an older run's journal keeps a later run's occurrence.
    os.remove(os.path.join(run, "report.json"))
    jk = ["tests: stopped: after filing"]
    with open(os.path.join(run, "filed.json"), "w") as f:
        json.dump(jk, f)
    with open(os.path.join(state, "pending.json"), "w") as f:
        json.dump({k: {"source": "tests", "detail": ["x"], "run": "29991231T000000Z-later", "date": "d", "rev": "r"} for k in jk}, f)
    r, rep = report(run)
    with open(os.path.join(state, "pending.json")) as f:
        kept = json.load(f)
    check("replaying a run's journal keeps a later run's pending occurrence of a key it filed",
          jk and all(k in kept for k in jk), (jk, list(kept)))
    with open(os.path.join(state, "pending.json"), "w") as f:
        f.write("{}")

    # --- An unreadable pending.json: kept aside, said, and no obstacle.
    with open(os.path.join(state, "pending.json"), "w") as f:
        f.write("{\"trunc")
    prun = make_run()
    r, rep = report(prun)
    try:
        with open(os.path.join(state, f"pending.json.bad-{os.path.basename(prun)}")) as f:
            kept = f.read()
    except OSError:
        kept = None
    check("an unreadable pending.json is a setup failure, kept aside whole, and the report goes on",
          rep and rep["new"] == ["setup: pending.json was unreadable; failures it held may not be filed"]
          and kept == '{"trunc' and os.path.exists(os.path.join(state, "pending.json")), (new(rep), kept))
    report(make_run())

    # --- Only reported runs before this one are baselines.
    report(make_run(tests=tests_out("only-in-unreported")))  # its report.json removed below
    unrep = sorted(os.listdir(os.path.join(state, "runs")))[-1]
    os.remove(os.path.join(state, "runs", unrep, "report.json"))
    r, rep = report(make_run(tests=tests_out("only-in-unreported")))
    check("a run without report.json is not a baseline", rep and rep["new"] == ["tests: only-in-unreported"], new(rep))
    r, rep = report(os.path.join(state, "runs", unrep))
    check("reporting an earlier run late compares it with the runs before it only",
          rep and rep["new"] == ["tests: only-in-unreported"], new(rep))

    # --- Large failure lists stay within GitHub's body limit, fences closed;
    #     what does not fit is left for the next run's issue.
    report(make_run())
    many = [f"case {i}: " + "x" * 300 + " ``` " for i in range(400)]
    r, rep = report(make_run(tests=tests_out(*many)))
    b = created()[-1]["body"] if created() else ""
    m = re.search(r"<!-- daily-main keys: ([0-9a-f ]*) -->", b)
    k = len(m.group(1).split()) if m else 0
    names = b.split("## The failures in this issue")[-1]
    check("400 long new failures: one body under 65536 characters; every failure in it is named and hashed, the rest left",
          len(b) < 65536 and 0 < k <= 400 and rep and len(rep["unfiled"]) == 400 - k
          and m and {dm.key_hash(f"tests: {x}".rstrip()) for x in many if f"tests: {x}"[:197] in names} == set(m.group(1).split()), (len(b), k))
    opens = re.findall(r"^(`{3,})text$", b, re.M)
    closes = re.findall(r"^(`{3,})$", b, re.M)
    check("and every fence in it is closed by its own delimiter", len(opens) > 0 and opens == closes, (opens[:3], closes[:3]))
    for _ in range(5):
        if not (rep and rep["unfiled"]):
            break
        left = len(rep["unfiled"])
        r, rep = report(make_run())
        if rep and len(rep["unfiled"]) >= left:
            break
    check("later runs file the rest", rep and rep["unfiled"] == [], rep and len(rep["unfiled"]))
    huge = [f"huge {i}: " + "y" * 300 for i in range(4800)]
    before = len(created())
    r, rep = report(make_run(tests=tests_out(*huge)))
    b = created()[-1]["body"] if len(created()) > before else ""
    m = re.search(r"<!-- daily-main keys: ([0-9a-f ]*) -->", b)
    k = len(m.group(1).split()) if m else 0
    check("4800 new failures: an issue with as many as fit, the rest unfiled",
          rep and 0 < k < 4800 and len(rep["unfiled"]) == 4800 - k and len(b) <= 65536, (k, rep and len(rep["unfiled"]), len(b)))
    older = set(rep["unfiled"]) if rep else set()
    fresh = [f"fresh {i}: " + "z" * 300 for i in range(150)]
    r, rep = report(make_run(tests=tests_out(*huge, *fresh)))
    check("and the next run files the older pending failures first, ahead of new ones",
          rep and rep["filed"] and set(rep["filed"]) <= older and any(k.startswith("tests: fresh") for k in rep["unfiled"]),
          rep and len(rep["unfiled"]))

    # --- scripts/daily-main.sh itself, end to end against a scratch
    # repository, with stand-ins for lake, systemctl and systemd-run. The
    # systemd-run stand-in first removes the directory the script was
    # started from, as a version installed while a run goes on does, then
    # runs the suite it was given (its checks fail fast, outside a real
    # checkout; the scratch tests/run.sh passes): the suite and the report
    # still run, from the run's own snapshot (#675). Then main's version
    # differs from the installed one: it runs as a candidate and, once it
    # reports, is installed and the older version removed.
    def e2e_run(name, main_scripts, remove_early):
        e2e = os.path.join(work, name)
        sbin, bindir, est = (os.path.join(e2e, d) for d in ("sbin", "bin", "state"))
        inst = os.path.join(bindir, "v-test")
        origin, repo = os.path.join(e2e, "origin.git"), os.path.join(e2e, "repo")
        for d in (sbin, inst, os.path.join(e2e, "elan/toolchains/o--t---v1"), os.path.join(repo, "tests"),
                  os.path.join(repo, "scripts")):
            os.makedirs(d)
        for n, body in (("lake", "exit 0"),
                        ("systemctl", 'case " $* " in *" show "*) echo inactive ;; esac; exit 0'),
                        ("systemd-run", '[ -z "$E2E_INSTALLED" ] || rm -rf -- "$E2E_INSTALLED"\nwhile [ $# -gt 0 ] && [ "$1" != -- ]; do shift; done\n'
                                        'shift; exec "$@"')):
            with open(os.path.join(sbin, n), "w") as f:
                f.write("#!/bin/bash\n" + body + "\n")
            os.chmod(os.path.join(sbin, n), 0o755)
        for n in ("daily-main.sh", "daily_main.py"):
            shutil.copy(os.path.join(ROOT, "scripts", n), inst)
            if main_scripts:
                shutil.copy(os.path.join(ROOT, "scripts", n), os.path.join(repo, "scripts"))
        if main_scripts:
            # The installed version: this one with a comment added.
            with open(os.path.join(inst, "daily-main.sh"), "a") as f:
                f.write("# the installed version\n")
        os.symlink("v-test/daily-main.sh", os.path.join(bindir, "daily-main.sh"))
        for n, text in (("lean-toolchain", "o/t:v1\n"), ("tests/MANIFEST", "\n"), ("tests/run.sh", "echo '1 passed, 0 failed'\n")):
            with open(os.path.join(repo, n), "w") as f:
                f.write(text)
        os.chmod(os.path.join(repo, "tests/run.sh"), 0o755)
        # Git's own environment (a hook's GIT_DIR, say) is not passed on,
        # and only local transport is allowed.
        genv = {k: v for k, v in os.environ.items() if not k.startswith("GIT_")}
        genv.update(GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t",
                    GIT_CONFIG_GLOBAL="/dev/null", GIT_CONFIG_NOSYSTEM="1", GIT_ALLOW_PROTOCOL="file")
        setup = []
        for a in (("init", "-q", "-b", "main", repo), ("-C", repo, "add", "-A"), ("-C", repo, "commit", "-q", "-m", "c"),
                  ("init", "-q", "--bare", origin), ("-C", repo, "remote", "add", "origin", origin),
                  ("-C", repo, "push", "-q", "origin", "main")):
            g = subprocess.run(["git", *a], env=genv, capture_output=True, text=True, timeout=60)
            if g.returncode:
                setup.append(f"git {' '.join(a)}: {g.returncode}: {g.stderr[-500:]}")
                break
        denv = dict(genv, PATH=sbin + os.pathsep + os.environ.get("PATH", ""), DAILY_MAIN_REPO=repo,
                    DAILY_MAIN_STATE=est, DAILY_MAIN_BIN=bindir, VCC_WARM=os.path.join(e2e, "nowarm"),
                    ELAN_HOME=os.path.join(e2e, "elan"), E2E_INSTALLED=inst if remove_early else "")
        for k in ("DAILY_MAIN_LOCKED", "DAILY_MAIN_FROM_MAIN", "DAILY_MAIN_REV", "DAILY_MAIN_PROOF",
                  "DAILY_MAIN_RUNFILE", "DAILY_MAIN_ERRS"):
            denv.pop(k, None)
        rc, out = None, ""
        if not setup:
            # On a timeout, a TERM to the entry point, whose trap stops the
            # run's process group, before the fixture is removed.
            # Output to a file, so that no descendant holding it open can
            # hold the test up.
            with open(os.path.join(e2e, "out.log"), "w") as lf:
                pr = subprocess.Popen(["bash", os.path.join(bindir, "daily-main.sh"), "--no-issue"], env=denv,
                                      stdout=lf, stderr=subprocess.STDOUT)
                try:
                    rc = pr.wait(timeout=300)
                except subprocess.TimeoutExpired:
                    pr.terminate()
                    try:
                        pr.wait(timeout=120)
                    except subprocess.TimeoutExpired:
                        pr.kill()
                        pr.wait()
                    rc = "timed out"
            out = open(os.path.join(e2e, "out.log"), errors="replace").read()
        runs = sorted(os.listdir(os.path.join(est, "runs"))) if os.path.isdir(os.path.join(est, "runs")) else []
        rd = [os.path.join(est, "runs", r) for r in runs]
        def rows(d):
            try:
                return {l.split("\t")[0]: l.split("\t")[1] for l in open(os.path.join(d, "checks.tsv")).read().splitlines()}
            except (OSError, IndexError):
                return {}
        def tlog(d):
            try:
                return open(os.path.join(d, "logs", "tests.log")).read()
            except OSError:
                return ""
        snaps = [d for d in os.listdir(est) if d.startswith(".self.")] if os.path.isdir(est) else []
        return dict(rc=rc, runs=rd, rows=[rows(d) for d in rd], tlogs=[tlog(d) for d in rd], inst=inst, bindir=bindir, snaps=snaps,
                    reported=[os.path.isfile(os.path.join(d, "report.json")) for d in rd],
                    why=(setup, rc, runs, out[-3000:]))
    # The suite ran: the build and the scratch tests/run.sh passed, and the
    # latter's output is in its log.
    ran = lambda e: (len(e["runs"]) == 1 and e["reported"] == [True] and e["rows"][0].get("build") == "0"
                     and e["rows"][0].get("tests") == "0" and "1 passed, 0 failed" in e["tlogs"][0])
    e = e2e_run("e2e", False, True)
    check("daily-main.sh: a run whose installed directory is removed part way runs the suite and reports, "
          "from its own snapshot, which goes at exit",
          e["rc"] in (0, 1) and not os.path.exists(e["inst"]) and ran(e) and not e["snaps"], e["why"])
    e = e2e_run("e2e-cand", True, False)
    link = os.path.realpath(os.path.join(e["bindir"], "daily-main.sh"))
    vers = sorted(d for d in os.listdir(e["bindir"]) if d.startswith("v-")) if os.path.isdir(e["bindir"]) else []
    same = all(os.path.isfile(os.path.join(os.path.dirname(link), n_))
               and open(os.path.join(os.path.dirname(link), n_), "rb").read()
               == open(os.path.join(ROOT, "scripts", n_), "rb").read() for n_ in ("daily-main.sh", "daily_main.py"))
    check("daily-main.sh: main's differing version runs as a candidate from a snapshot, reports, and is installed "
          "(both files; the link switched to it; the older version, still there until then, removed)",
          e["rc"] in (0, 1) and ran(e) and same and len(vers) == 1 and vers[0] != "v-test"
          and os.path.dirname(link) == os.path.join(e["bindir"], vers[0]) and not e["snaps"]
          and not [d for d in os.listdir(e["bindir"]) if d.startswith(("daily-main.sh.new", ".stage"))],
          (vers, link, e["why"]))
finally:
    shutil.rmtree(work, ignore_errors=True)

print(f"daily-main: {count} tests")
sys.exit(1 if fails or count == 0 else 0)
