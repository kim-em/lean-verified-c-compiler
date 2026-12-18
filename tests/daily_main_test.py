"""Unit tests of scripts/daily_main.py, the report step of
scripts/daily-main.sh (run by tests/run.sh, area scripts): which failures a
run has, which are new against the earlier runs, and when an issue is filed,
with a stand-in for gh. Needs no Lean build and no network. Prints one
PASS/FAIL line per test; exits non-zero if any fails.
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
fails = 0


def check(name, ok, why=""):
    global fails
    print(("PASS " if ok else "FAIL ") + "daily-main: " + name + ("" if ok else f" ({why})"))
    if not ok:
        fails += 1


work = tempfile.mkdtemp(prefix="vcc-daily-main-test-")
state = os.path.join(work, "state")
wt = os.path.join(state, "wt")
os.makedirs(os.path.join(state, "runs"))
# The stand-in for gh: `issue list` prints $GH_DIR/open.json; `issue create`
# records its arguments and the body in $GH_DIR/created.jsonl and prints a
# URL, or fails when $GH_DIR/fail-create exists.
gh_dir = os.path.join(work, "gh")
os.makedirs(gh_dir)
gh = os.path.join(work, "gh-stub")
with open(gh, "w") as f:
    f.write(f"""#!{sys.executable}
import json, os, sys
d = {gh_dir!r}
a = sys.argv[1:]
if "list" in a:
    if os.path.exists(os.path.join(d, "fail-list")):
        sys.exit("list failed")
    print(open(os.path.join(d, "open.json")).read() if os.path.exists(os.path.join(d, "open.json")) else "[]")
elif "create" in a:
    if os.path.exists(os.path.join(d, "fail-create")):
        sys.exit("create failed")
    body = open(a[a.index("--body-file") + 1]).read()
    title = a[a.index("--title") + 1]
    with open(os.path.join(d, "created.jsonl"), "a") as f:
        f.write(json.dumps(dict(args=a, title=title, body=body)) + "\\n")
    n = sum(1 for _ in open(os.path.join(d, "created.jsonl")))
    print(f"https://github.com/o/r/issues/{{1000 + n}}")
else:
    sys.exit("unexpected " + " ".join(a))
""")
os.chmod(gh, 0o755)
env = dict(os.environ, DAILY_MAIN_GH=gh)
CHECKS = ["build", "statement-deps", "check-axioms", "audit", "spec-imports", "pipefail-lint",
          "mutation-check-test", "tracker-test", "tests"]
counter = [0]


def created():
    p = os.path.join(gh_dir, "created.jsonl")
    return [json.loads(l) for l in open(p)] if os.path.exists(p) else []


def open_issues(*issues):
    with open(os.path.join(gh_dir, "open.json"), "w") as f:
        json.dump([dict(number=n, title=t, body=b) for n, t, b in issues], f)


def make_run(tests=None, failing=(), skip_after_build=False, setup=(), plan=True, missing=(),
             rc_tests=None, tmp="tmp.AbC123xyz0"):
    """A run directory: `tests` the lines of tests/run.sh's output (None: it
    passed), `failing` the other checks that failed."""
    counter[0] += 1
    run = os.path.join(state, "runs", f"2026{counter[0]:04d}T160000Z-abcdef012345")
    os.makedirs(os.path.join(run, "logs"))
    with open(os.path.join(run, "meta.json"), "w") as f:
        json.dump(dict(rev="abcdef0123456789" * 2 + "abcdefgh", subject="a subject",
                       date=f"run {counter[0]} 03:00 AEDT", wt=wt, state=state), f)
    if setup:
        with open(os.path.join(run, "setup.txt"), "w") as f:
            f.write("\n".join(setup) + "\n")
    if plan:
        with open(os.path.join(run, "plan.txt"), "w") as f:
            f.write("\n".join(CHECKS) + "\n")
    lines = []
    for c in CHECKS:
        if c in missing:
            continue
        if skip_after_build and c != "build":
            lines.append(f"{c}\tskip\t(the build failed)")
            continue
        if c == "tests":
            out = tests if tests is not None else ["PASS a", "PASS b", "---", "2 passed, 0 failed"]
            rc = rc_tests if rc_tests is not None else (1 if any(l.startswith("FAIL ") for l in out) else 0)
            with open(os.path.join(run, "logs", "tests.log"), "w") as f:
                f.write("\n".join(l.replace("TMP", f"{wt}/tests/out/{tmp}") for l in out) + "\n")
        else:
            rc = 1 if c in failing else 0
            with open(os.path.join(run, "logs", f"{c}.log"), "w") as f:
                f.write(f"working\nerror: {c} broke\n" if rc else "ok\n")
        lines.append(f"{c}\t{rc}\tcmd {c}")
    with open(os.path.join(run, "checks.tsv"), "w") as f:
        f.write("".join(l + "\n" for l in lines))
    return run


def report(run, *extra):
    r = subprocess.run([sys.executable, "-I", HELPER, "report", "--state", state, "--run", run,
                        "--slug", "o/r", *extra], capture_output=True, text=True, env=env)
    try:
        rep = json.load(open(os.path.join(run, "report.json")))
    except (OSError, ValueError):
        rep = None
    return r, rep


def tests_out(*fails_, passed=5):
    return [f"PASS p{i}" for i in range(passed)] + [f"FAIL {x}" for x in fails_] + \
        ["---", f"{passed} passed, {len(fails_)} failed"]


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
          cs and re.search(r"<!-- daily-main keys: [0-9a-f]{16} [0-9a-f]{16} -->", cs[0]["body"]))
    first_body = cs[0]["body"] if cs else ""

    # --- The same failures the next day (the mktemp name differs): nothing new.
    r, rep = report(make_run(tests=tests_out("fx: a by lean (rc=3)", "fx: driver link: TMP/err"), tmp="tmp.ZZZ999qqq1"))
    check("the same failures again (another mktemp suffix): none new, no issue",
          rep and rep["new"] == [] and len(created()) == 1, rep and rep["new"])

    # --- One more failure: one new, filed alone.
    r, rep = report(make_run(tests=tests_out("fx: a by lean (rc=3)", "fx: driver link: TMP/err", "seed 13: differs")))
    cs = created()
    check("a new failure among old ones: one issue for it alone",
          rep and rep["new"] == ["tests: seed 13: differs"] and len(cs) == 2 and "1 new failure" in cs[1]["title"]
          and "fx: a by lean" not in cs[1]["body"].split("## New failures")[1], rep and rep["new"])
    check("singular title", cs and cs[-1]["title"].endswith(": 1 new failure"), cs and cs[-1]["title"])

    # --- It passes, then fails again while the first issue is open: covered.
    report(make_run())
    open_issues((1001, "Daily main run 2026-12-11 03:00 AEDT: 2 new failures", first_body),
                (7, "Unrelated", "<!-- daily-main keys: " + "0" * 16 + " -->"))
    r, rep = report(make_run(tests=tests_out("fx: a by lean (rc=3)")))
    check("a failure an open issue already lists: no issue filed",
          rep and rep["new"] == ["tests: fx: a by lean (rc=3)"] and len(created()) == 2 and "#1001" in (rep["issue"] or ""),
          rep and rep["issue"])
    # Not covered when only part of them is listed, or the issue is not one of ours.
    report(make_run())
    r, rep = report(make_run(tests=tests_out("fx: a by lean (rc=3)", "other: broke")))
    check("failures an open issue lists only some of: filed", len(created()) == 3, rep and rep["issue"])
    open_issues((7, "Unrelated", first_body))
    report(make_run())
    r, rep = report(make_run(tests=tests_out("fx: a by lean (rc=3)")))
    check("an open issue with another title does not cover", len(created()) == 4, rep and rep["issue"])
    open_issues()

    # --- Filing fails: the failures are carried forward and filed by the next run.
    report(make_run())
    open(os.path.join(gh_dir, "fail-create"), "w").close()
    r, rep = report(make_run(tests=tests_out("late: broke")))
    check("gh issue create fails: the new failure is kept as unfiled",
          rep and rep["unfiled"] == ["tests: late: broke"] and len(created()) == 4, rep and rep)
    os.remove(os.path.join(gh_dir, "fail-create"))
    r, rep = report(make_run(tests=tests_out("late: broke")))
    check("the next run files the unfiled failure that still fails",
          rep and rep["new"] == ["tests: late: broke"] and len(created()) == 5, rep and rep)
    r, rep = report(make_run(tests=tests_out("late: broke")))
    check("and once filed it is not new", rep and rep["new"] == [] and len(created()) == 5, rep and rep)
    open(os.path.join(gh_dir, "fail-list"), "w").close()
    r, rep = report(make_run(tests=tests_out("late: broke", "listless: broke")))
    check("gh issue list fails: unfiled, not filed blind",
          rep and rep["unfiled"] == ["tests: listless: broke"] and len(created()) == 5, rep and rep)
    os.remove(os.path.join(gh_dir, "fail-list"))
    r, rep = report(make_run(tests=tests_out("late: broke", "listless: broke")), "--no-issue")
    check("--no-issue: still unfiled", rep and rep["unfiled"] == ["tests: listless: broke"] and len(created()) == 5,
          rep and rep)
    r, rep = report(make_run(tests=tests_out("late: broke", "listless: broke")))
    check("then filed", len(created()) == 6 and rep["new"] == ["tests: listless: broke"], rep and rep)

    # --- A failed build skips the rest: the next day's old test failures are
    #     not new against the run that skipped them.
    r, rep = report(make_run(failing=["build"], skip_after_build=True))
    check("a failed build is a failure (one issue)", rep and rep["new"] == ["build: cmd build failed"]
          and len(created()) == 7, rep and rep)
    check("its body has the build log's error lines", "error: build broke" in created()[-1]["body"])
    r, rep = report(make_run(tests=tests_out("late: broke", "listless: broke")))
    check("after it, the old test failures are not new (baseline: the last run that ran the tests)",
          rep and rep["new"] == [] and len(created()) == 7, rep and rep)

    # --- tests/run.sh without FAIL lines, cut short, or passing nothing.
    r, rep = report(make_run(tests=["lean-cc not built; run lake build"], rc_tests=1))
    check("tests/run.sh stopping before its summary is a failure",
          rep and "tests: tests/run.sh did not finish (no summary line)" in rep["new"], rep and rep["new"])
    r, rep = report(make_run(tests=["PASS a", "---", "1 passed, 0 failed"], rc_tests=2))
    check("tests/run.sh failing without a FAIL line is a failure",
          rep and "tests: tests/run.sh failed without a FAIL line" in rep["new"], rep and rep["new"])
    r, rep = report(make_run(tests=["---", "0 passed, 0 failed"], rc_tests=0))
    check("tests/run.sh passing no test is a failure",
          rep and "tests: tests/run.sh passed no test" in rep["new"], rep and rep["new"])
    r, rep = report(make_run(tests=["PASS a", "FAIL x", "PASS b"], rc_tests=137))
    check("a FAIL line and no summary (killed): both reported",
          rep and {"tests: x", "tests: tests/run.sh did not finish (no summary line)"} <= set(rep["new"]), rep and rep["new"])

    # --- A suite that stopped part way, setup errors, a gate check, repeats.
    r, rep = report(make_run(missing=["audit", "spec-imports", "pipefail-lint", "mutation-check-test", "tracker-test", "tests"]))
    check("checks the plan names but the run never recorded are failures",
          rep and "audit: did not run to the end (the suite stopped before it finished)" in rep["new"]
          and "tests: did not run to the end (the suite stopped before it finished)" in rep["new"], rep and rep["new"])
    r, rep = report(make_run(setup=["could not make the worktree"], plan=False, missing=CHECKS))
    check("a setup error is a failure, and no check is counted as run",
          rep and rep["new"] == ["setup: could not make the worktree"] and rep["ran"] == ["setup"], rep and rep)
    r, rep = report(make_run(failing=["check-axioms"]))
    check("a failing gate check is a failure", rep and rep["new"] == ["check-axioms: cmd check-axioms failed"], rep and rep["new"])
    r, rep = report(make_run(tests=tests_out("dup", "dup")))
    check("the same FAIL line twice: two failures",
          rep and set(rep["new"]) == {"tests: dup", "tests: dup [2]"}, rep and rep["new"])
    r, rep = report(make_run(tests=tests_out("dup", "dup", "dup")))
    check("and a third occurrence is new", rep and rep["new"] == ["tests: dup [3]"], rep and rep["new"])
    r, rep = report(make_run(tests=tests_out("addr 0x7ffd12345678 bad")))
    r, rep = report(make_run(tests=tests_out("addr 0x7ffe87654321 bad")))
    check("long hexadecimal addresses do not make a failure new", rep and rep["new"] == [], rep and rep["new"])
    r, rep = report(make_run(tests=tests_out("seed 14: differs")))
    r, rep = report(make_run(tests=tests_out("seed 15: differs")))
    check("numbers are kept: another seed failing is new", rep and rep["new"] == ["tests: seed 15: differs"], rep and rep["new"])
    r, rep = report(make_run())
    check("a clean run: exit 0, no failures", r.returncode == 0 and rep and rep["failures"] == {}, r.stdout)

    # --- Incomplete runs are no baseline.
    inc = make_run(tests=tests_out("only-in-incomplete"))  # never reported: no report.json
    r, rep = report(make_run(tests=tests_out("only-in-incomplete")))
    check("a run without report.json is not a baseline", rep and rep["new"] == ["tests: only-in-incomplete"], rep and rep["new"])

    # --- A huge failure list stays within GitHub's body limit, keys intact.
    many = [f"case {i}: " + "x" * 300 for i in range(400)]
    r, rep = report(make_run(tests=tests_out(*many)))
    b = created()[-1]["body"]
    m = re.search(r"<!-- daily-main keys: ([0-9a-f ]*) -->", b)
    check("400 new failures: the body is under 65536 characters and lists every key hash",
          len(b) < 65536 and m and len(m.group(1).split()) == 400, len(b))
finally:
    shutil.rmtree(work, ignore_errors=True)

sys.exit(1 if fails else 0)
