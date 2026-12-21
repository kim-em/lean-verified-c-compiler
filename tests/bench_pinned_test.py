# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""tests/bench_pinned_test.py SCRATCH: the nightly pinned job's steps
(bench/pinned.py), the library workloads' table (bench/run.py LIBRARIES)
and the results files' source (bench/run.py source_info), without the
pinned machine or the network. Run by tests/bench-smoke.sh, which turns
each "PASS: ..." or "FAIL: ..." line into one result."""
import datetime
import json
import os
import re
import stat
import subprocess
import sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "bench"))
import pinned  # noqa: E402
import run  # noqa: E402

SCRATCH = sys.argv[1]


def check(name, ok):
    print(("PASS: " if ok else "FAIL: ") + name, flush=True)


def raises(f):
    try:
        f()
    except SystemExit:
        return True
    return False


# --- The set: the index set nightly, the full set on Sundays or on request.
sun = datetime.datetime(2026, 12, 20, 3, 17, tzinfo=datetime.timezone.utc)
mon = sun + datetime.timedelta(days=1)
check("pinned: the index set on a weekday, the full set on a scheduled Sunday, and as a dispatch asks",
      pinned.choose_set("schedule", "auto", mon) == "index" and pinned.choose_set("schedule", "auto", sun) == "full"
      and pinned.choose_set("workflow_dispatch", "auto", sun) == "index"
      and pinned.choose_set("workflow_dispatch", "yes", mon) == "full"
      and pinned.choose_set("schedule", "no", sun) == "index")
# A Sunday run re-run on Monday: its creation (not its attempt's start)
# decides.
rerun = {"id": 7, "created_at": "2026-12-20T03:17:00Z", "run_started_at": "2026-12-21T09:00:00Z"}
check("pinned: the set's day is the workflow run's creation (the same in a re-run); a run whose creation cannot be "
      "read is an error",
      pinned.choose_set("schedule", "auto", pinned.run_created("o/r", 7, lambda p: rerun, sleep=lambda s: None))
      == "full"
      and all(raises(lambda b=b: pinned.run_created("o/r", 7, lambda p: b, sleep=lambda s: None))
              for b in ({"id": 7}, {"created_at": 5}, {"created_at": "Sunday"}, [], None)))
check("pinned: the index set is what the index compares and the -Os sizes; the full set adds every level",
      pinned.INDEX == ["gcc-O1", "clang-O1", "gcc-Os-size", "lean-cc-O1"]
      and pinned.FULL == ["gcc-O0", "gcc-O1", "gcc-O2", "gcc-O3", "clang-O0", "clang-O1", "clang-O2", "clang-O3",
                          "gcc-Os-size", "lean-cc-O1"]
      and all(pinned.config(f"gcc-O{n}", "LC") == ("gcc14-gcc", [f"-O{n}"])
              and pinned.config(f"clang-O{n}", "LC") == ("clang-20", ["--no-default-config", f"-O{n}"])
              for n in "0123")
      and pinned.config("gcc-Os-size", "LC") == ("gcc14-gcc", ["-Os", "--size-only"])
      and pinned.config("lean-cc-O1", "/x/lean-cc") == ("/x/lean-cc", ["-O1"])
      and raises(lambda: pinned.config("tcc-O1", "LC")))

# --- pick: the newest CI run of a push to main with its artefact, on main.
A, B, C, D = ("a" * 40, "b" * 40, "c" * 40, "d" * 40)
REPO = "o/r"


def fake_api(runs, arts, cmp):
    calls = []

    def get(path):
        calls.append(path)
        if "/actions/workflows/ci.yml/runs?" in path:
            return {"workflow_runs": runs}
        m = re.search(r"/actions/runs/(\d+)/artifacts", path)
        if m:
            return {"artifacts": arts.get(int(m.group(1)), [])}
        m = re.search(r"/compare/([0-9a-f]{40})\.\.\.main$", path)
        if m:
            return {"status": cmp.get(m.group(1), "diverged")}
        raise AssertionError(path)
    return get, calls


def run_(i, sha, at, **kw):
    return dict(dict(id=i, head_sha=sha, head_branch="main", event="push", created_at=at, conclusion="success",
                     repository={"full_name": REPO}), **kw)


art = [{"name": "lean-cc", "expired": False}]
E = "e" * 40
# Shuffled, two eligible (0 and 1, 1 the newer), and newer ones that are not.
runs = [run_(1, A, "2026-12-20T01:00:00Z"), run_(0, E, "2026-12-20T00:30:00Z"), run_(2, B, "2026-12-20T02:00:00Z"),
        run_(3, C, "2026-12-20T03:00:00Z", head_branch="other"), run_(4, C, "2026-12-20T04:00:00Z", event="schedule"),
        run_(5, D, "2026-12-20T05:00:00Z"), run_(6, C, "2026-12-20T06:00:00Z", conclusion="failure")]
get, calls = fake_api(runs, {0: art, 1: art, 2: [{"name": "lean-cc", "expired": True}], 3: art, 4: art, 5: art, 6: art},
                      {A: "ahead", B: "ahead", E: "ahead", C: "identical", D: "diverged"})
check("pinned pick: the newest successful run on main (a push or a dispatch) whose lean-cc artefact is there and whose commit "
      "is on main (not a failed run, another branch, another event, an expired artefact or a commit off main)",
      pinned.pick(REPO, get) == (A, 1)
      and any("branch=main" in c and "status=success" in c for c in calls))
# The same runs, run 2's artefact not expired: run 2 (on main) is picked,
# so the expiry alone passed it over above.
check("pinned pick: an expired artefact alone passes a run over",
      pinned.pick(REPO, fake_api(runs, {0: art, 1: art, 2: art, 3: art, 4: art, 5: art, 6: art},
                                 {A: "ahead", B: "ahead", E: "ahead", C: "identical", D: "diverged"})[0]) == (B, 2))
import urllib.error  # noqa: E402
# A second page is read when the first is full.
p2 = {"n": 0}


def paged(path):
    if "/actions/workflows/ci.yml/runs?" in path:
        p2["n"] += 1
        return {"workflow_runs": [run_(10 + p2["n"], D, "x")] if re.search(r"[?&]page=1(&|$)", path) else [run_(99, A, "y")]}
    return fake_api([], {99: art}, {A: "ahead"})[0](path)


check("pinned pick: the runs are read page by page", pinned.pick(REPO, paged, per_page=1, pages=3) == (A, 99))


def page2_err(path):
    if "/actions/workflows/ci.yml/runs?" in path:
        if re.search(r"[?&]page=1(&|$)", path):
            return {"workflow_runs": [run_(98, A, "x")]}
        raise urllib.error.HTTPError(path, 502, "bad gateway", {}, None)
    return fake_api([], {98: art}, {A: "ahead"})[0](path)


def raises_failure(f):
    try:
        f()
    except run.Failure:
        return True
    return False


def raises_any(f):
    try:
        f()
    except (SystemExit, urllib.error.URLError):
        return True
    return False


def page1_err(path):
    raise urllib.error.HTTPError(path, 502, "bad gateway", {}, None)


check("pinned pick: a later page that cannot be read keeps the pages already read; a first page that cannot is an error",
      pinned.pick(REPO, page2_err, per_page=1, pages=3, log=lambda m: None, sleep=lambda s: None) == (A, 98)
      and raises_any(lambda: pinned.pick(REPO, page1_err, per_page=1, pages=3, sleep=lambda s: None)))
# Page 1's run has no artefact, so page 2 is read; it cannot be: the listing
# ends there (said), and no run has the artefact.
p2log = []
check("pinned pick: a later page that cannot be read ends the listing with a diagnostic",
      raises(lambda: pinned.pick(REPO, lambda p: page2_err(p) if "/runs?" in p else fake_api([], {}, {A: "ahead"})[0](p),
                                 per_page=1, pages=3, log=p2log.append, sleep=lambda s: None))
      and any("runs page 2 could not be read" in m for m in p2log))


class Clock:
    """A clock each request moves on (STEP s), sleeps too."""

    def __init__(self, step):
        self.t, self.step = 0.0, step

    def __call__(self):
        return self.t

    def sleep(self, s):
        self.t += s


def slow_pages(clk, first):
    """Page 1 FIRST (59 s); every later page times out twice (120 s each)
    before it answers."""
    tries = {}

    def get(path):
        if "/actions/workflows/ci.yml/runs?" in path:
            if re.search(r"[?&]page=1(&|$)", path):
                clk.t += 59
                return {"workflow_runs": first}
            tries[path] = tries.get(path, 0) + 1
            clk.t += 120
            if tries[path] <= 2:
                raise urllib.error.URLError("timed out")
            return {"workflow_runs": [run_(90 + len(tries), D, "x")]}
        clk.t += clk.step
        return fake_api([], {98: art}, {A: "ahead"})[0](path)
    return get


ck = Clock(1)
picked = pinned.pick(REPO, slow_pages(ck, [run_(98, A, "x")]), per_page=1, pages=4, sleep=ck.sleep, clock=ck)
ck2, budget_log = Clock(1), []
check("pinned pick: a usable run on the first page is picked before older (slow) pages are read; a search that "
      "finds none makes no request once its budget is spent, and fails saying so",
      picked == (A, 98) and ck.t < 120
      and raises(lambda: pinned.pick(REPO, slow_pages(ck2, [run_(97, D, "x")]), per_page=1, pages=20,
                                     log=budget_log.append, sleep=ck2.sleep, clock=ck2, budget=480))
      and ck2.t < 480 + 3 * 120 + 6)



def bad_pages(first, later, arts):
    def get(path):
        if "/actions/workflows/ci.yml/runs?" in path:
            return first if re.search(r"[?&]page=1(&|$)", path) else later
        m = re.search(r"/actions/runs/(\d+)/artifacts", path)
        if m:
            return {"artifacts": arts.get(int(m.group(1)), [])}
        return {"status": "ahead"}
    return get


def raises_value(f):
    try:
        f()
    except ValueError:
        return True
    return False


# Entries no picker should trip on: a created_at that is not text, a
# repository that is not an object, artefacts entries that are not objects.
odd = [run_(97, A, 5), run_(96, B, "2026-12-20T09:00:00Z", repository="o/r"), run_(95, C, "2026-12-20T08:00:00Z")]
check("pinned pick: a runs page that is not a list of runs is an error on the first page and ends the listing on a "
      "later one; malformed runs and artefacts entries are passed over",
      all(raises_value(lambda b=b: pinned.pick(REPO, bad_pages(b, None, {}), sleep=lambda s: None))
          for b in ([], {"workflow_runs": 42}, "x"))
      and all(pinned.pick(REPO, bad_pages({"workflow_runs": [run_(98, A, "x")]}, b, {98: art}), per_page=1, pages=3,
                          log=lambda m: None, sleep=lambda s: None) == (A, 98) for b in ([], {"workflow_runs": 42}))
      and pinned.pick(REPO, bad_pages({"workflow_runs": odd}, None, {97: art, 96: art, 95: [7, "x"] + art}),
                      log=lambda m: None, sleep=lambda s: None) == (C, 95))


def flaky(fail_paths, code=502, times=99):
    """fake_api's GET over runs 2 (B, newer) and 1 (A), where each path
    matching FAIL_PATHS fails with CODE its first TIMES times."""
    base, _ = fake_api([run_(1, A, "2026-12-20T01:00:00Z"), run_(2, B, "2026-12-20T02:00:00Z")], {1: art, 2: art},
                       {A: "ahead", B: "ahead"})
    seen = {}

    def get(path):
        if re.search(fail_paths, path):
            seen[path] = seen.get(path, 0) + 1
            if seen[path] <= times:
                raise urllib.error.HTTPError(path, code, "err", {}, None)
        return base(path)
    return get, seen


naps = []
g_art, _ = flaky(r"/runs/2/artifacts")
g_art404, _ = flaky(r"/runs/2/artifacts", code=404)
g_once, seen_once = flaky(r"/compare/" + B, times=1)
g_cmp, _ = flaky(r"/compare/" + B)
g_gone, _ = flaky(r"/compare/" + B, code=404)
plog = []
check("pinned pick: a run whose artefacts cannot be read (after retries) is skipped with a diagnostic; a transient "
      "error is retried; an ancestry lookup that keeps failing is an error, a commit the API reports missing is skipped",
      pinned.pick(REPO, g_art, log=plog.append, sleep=naps.append) == (A, 1)
      and any("CI run 2: skipped" in m for m in plog) and naps == [2, 4]
      and pinned.pick(REPO, g_art404, log=plog.append, sleep=naps.append) == (A, 1) and naps == [2, 4]
      and pinned.pick(REPO, g_once, log=plog.append, sleep=lambda s: None) == (B, 2)
      and list(seen_once.values()) == [2]
      and raises(lambda: pinned.pick(REPO, g_cmp, log=plog.append, sleep=lambda s: None))
      and pinned.pick(REPO, g_gone, log=plog.append, sleep=lambda s: None) == (A, 1))
get, _ = fake_api([run_(1, A, "x"), run_(2, B, "y", event="workflow_dispatch")], {1: art, 2: art},
                  {A: "ahead", B: "identical"})
check("pinned pick: a dispatched CI run on main counts (it refreshes an expired artefact)",
      pinned.pick(REPO, get) == (B, 2))


def gone(path):
    if "/compare/" + B in path:
        raise urllib.error.HTTPError(path, 404, "not found", {}, None)
    return fake_api([run_(1, A, "x"), run_(2, B, "y")], {1: art, 2: art}, {A: "ahead"})[0](path)


check("pinned pick: a commit that no longer resolves is skipped, not fatal", pinned.pick(REPO, gone) == (A, 1))
get, _ = fake_api([run_(1, A, "x")], {1: [{"name": "other"}]}, {A: "identical"})
check("pinned pick: no run with the artefact is an error", raises(lambda: pinned.pick(REPO, get)))
get, _ = fake_api([run_(1, "A" * 40, "x"), run_("2", B, "y")], {1: art, 2: art}, {B: "identical"})
check("pinned pick: a malformed commit or run id is skipped", raises(lambda: pinned.pick(REPO, get)))

# --- stamp and verify: the artefact is the checkout's commit and its binary.
repo = os.path.join(SCRATCH, "pin-repo")
os.makedirs(repo)
env = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t")
subprocess.run(["git", "init", "-q", repo], check=True)
with open(os.path.join(repo, "f"), "w") as f:
    f.write("1\n")
subprocess.run(["git", "-C", repo, "add", "f"], check=True)
subprocess.run(["git", "-C", repo, "commit", "-qm", "1"], check=True, env=env)
art_dir = os.path.join(SCRATCH, "pin-art")
os.makedirs(art_dir)
exe = os.path.join(art_dir, "lean-cc")
with open(exe, "w") as f:
    f.write("#!/bin/sh\necho lean-cc 0.1.0\n")
pinned.stamp(art_dir, repo)
os.chmod(exe, 0o644)  # as an artefact download leaves it
head = pinned.git_head(repo)
# The fixture's sha256, computed independently (sha256sum).
EXE_SHA = "87e2a0d68a41a19ea8aac973ab14d3fdbfbd3129f9b736f79f95c620eaddab3a"
check("pinned stamp: the commit and the binary's sha256",
      open(os.path.join(art_dir, "commit")).read().strip() == head
      and open(os.path.join(art_dir, "lean-cc.sha256")).read().strip() == EXE_SHA == pinned.sha256_file(exe))
check("pinned verify: the artefact of the checkout's commit passes and its binary is made executable",
      pinned.verify(art_dir, repo) == exe and os.stat(exe).st_mode & stat.S_IXUSR)
subprocess.run(["git", "-C", repo, "commit", "-q", "--allow-empty", "-m", "2"], check=True, env=env)
EXE_BODY = open(exe).read()
check("pinned verify: an artefact of another commit is refused before anything is measured",
      raises(lambda: pinned.verify(art_dir, repo)))
pinned.stamp(art_dir, repo)
with open(exe, "a") as f:
    f.write("# changed\n")
check("pinned verify: a binary whose sha256 is not the stamped one is refused", raises(lambda: pinned.verify(art_dir, repo)))
# Restored and restamped, so the missing commit is the only defect.
with open(exe, "w") as f:
    f.write(EXE_BODY)
pinned.stamp(art_dir, repo)
check("pinned verify: the restored artefact passes again", pinned.verify(art_dir, repo) == exe)
os.remove(os.path.join(art_dir, "commit"))
check("pinned verify: an artefact without its commit is refused", raises(lambda: pinned.verify(art_dir, repo)))


# --- wait-idle: up to the bound, then measuring anyway.
class Clock:
    def __init__(self):
        self.t = 0.0

    def __call__(self):
        return self.t

    def sleep(self, s):
        self.t += s


loads = iter([[3.0, 2.0, 1.5], [0.5, 1.2, 1.0], [0.5, 1.0, 1.1], [0.9, 1.0, 1.0]])
c, log = Clock(), []
check("pinned wait-idle: returns once every load average (each of the three) is at most 1",
      pinned.wait_idle(600, 30, loadavg=lambda: next(loads), sleep=c.sleep, clock=c, log=log.append) is True
      and c.t == 90 and "idle after 90 s" in log[-1])
c, log = Clock(), []
check("pinned wait-idle: at the bound it measures anyway and says the run is not protocol-grade",
      pinned.wait_idle(90, 30, loadavg=lambda: [1.5, 1.5, 1.5], sleep=c.sleep, clock=c, log=log.append) is False
      and c.t == 90 and "not protocol-grade" in log[-1])
c, log = Clock(), []
check("pinned wait-idle: no sleep passes the bound (a 1 s bound with a 30 s poll waits 1 s)",
      pinned.wait_idle(1, 30, loadavg=lambda: [1.5, 1.5, 1.5], sleep=c.sleep, clock=c, log=log.append) is False
      and c.t == 1)


check("pinned wait-idle: a bound or poll that is not finite and positive is refused",
      all(raises(lambda mw=mw, po=po: pinned.wait_idle(mw, po, loadavg=lambda: [0, 0, 0], sleep=lambda s: None))
          for mw, po in ((float("nan"), 30), (-1, 30), (0, 30), (60, 0), (60, float("inf")))))
recs = []
c = Clock()
pinned.wait_idle(60, 30, loadavg=lambda: [1.5, 1.5, 1.5], sleep=c.sleep, clock=c, log=lambda m: None, record=recs.append)
check("pinned wait-idle: the verdict is recorded",
      recs == [dict(reached=False, waited_s=60.0, max_wait_s=60, loadavg=[1.5, 1.5, 1.5])])


class LateClock(Clock):
    """A sleep that wakes 50 s late."""

    def sleep(self, s):
        self.t += s + 50


late = iter([[1.5, 1.5, 1.5], [0.1, 0.1, 0.1]])
c, log = LateClock(), []
check("pinned wait-idle: an idle reading first taken after the bound does not count",
      pinned.wait_idle(60, 30, loadavg=lambda: next(late), sleep=c.sleep, clock=c, log=log.append) is False
      and "not protocol-grade" in log[-1])

# --- measure: one results file per configuration; a missing one fails.
stub = os.path.join(SCRATCH, "stub-run.sh")
# Whole files: an outcome for every workload and the compile-time experiment.
ALL_W = [w["name"] for w in run.WORKLOADS]
GCC_V = "gcc14-gcc (GCC) 14.2.1 20250110 (Red Hat 14.2.1-7)"
CLANG_V = "clang version 20.1.8 (AWS 20.1.8-4.amzn2023.0.1)"
GOOD = json.dumps({"schema": run.SCHEMA, "cc_version": GCC_V, "workloads": {n: {"check": "ok"} for n in ALL_W},
                   "compile_time": {}})
GOOD_CLANG = GOOD.replace(json.dumps(GCC_V), json.dumps(CLANG_V))
FAILED = json.dumps({"schema": run.SCHEMA, "cc_version": "lean-cc 0.1.0 (lean-verified-c-compiler)",
                     "workloads": {n: {"check": "ok"} for n in ALL_W[1:]},
                     "failures": {ALL_W[0]: "compile failed (1)", "compile-time": "compile failed (1)"}})
with open(stub, "w") as f:
    f.write('out=; while [ $# -gt 0 ]; do [ "$1" = --out ] && out=$2; shift; done\n'
            f"case $out in *clang-O1.json) exit 2;; *lean-cc-O1.json) echo '{FAILED}' > \"$out\"; exit 1;; esac\n"
            f"echo '{GOOD}' > \"$out\"\n")
mout = os.path.join(SCRATCH, "pin-out")
log = []
missing = pinned.measure(pinned.INDEX, "/x/lean-cc", mout, ["--workloads", "fib"], run_sh=stub, log=log.append)
check("pinned measure: each configuration's run.sh with its flags; lean-cc's recorded failures are not a missing "
      "file, a configuration without a results file is",
      missing == ["clang-O1"] and sorted(os.listdir(mout)) == ["gcc-O1.json", "gcc-Os-size.json", "lean-cc-O1.json"]
      and any("--cc /x/lean-cc -O1 --out" in l and l.endswith("--workloads fib") for l in log)
      and any("--cc clang-20 --no-default-config -O1" in l for l in log))
# A file that is not whole, an exit 1 without recorded failures, or
# another exit, is a failed configuration.
stub3 = os.path.join(SCRATCH, "stub-bad.sh")
with open(stub3, "w") as f:
    f.write('out=; while [ $# -gt 0 ]; do [ "$1" = --out ] && out=$2; shift; done\n'
            "case $out in *gcc-O1.json) printf '{\"schema\": \"lvcc-bench-res' > \"$out\";;\n"
            f"  *clang-O1.json) echo '{GOOD_CLANG}' > \"$out\"; exit 1;;\n"
            f"  *lean-cc-O1.json) echo '{FAILED}' > \"$out\"; exit 3;;\n"
            f"  *) echo '{GOOD}' > \"$out\";; esac\n")
bad_missing = pinned.measure(pinned.INDEX, "/x/lean-cc", os.path.join(SCRATCH, "pin-bad"), [], run_sh=stub3,
                             log=log.append)
check("pinned measure: a truncated file, an exit 1 that records no failure, and another exit are failed "
      "configurations", bad_missing == ["gcc-O1", "clang-O1", "lean-cc-O1"])
# complete_results, one defect each, of the nightly's run (no extra options).
cr_dir = os.path.join(SCRATCH, "cr")
os.makedirs(cr_dir)


def cr(name, b, rc=0, extra=()):
    path = os.path.join(cr_dir, name + ".json")
    with open(path, "w") as f:
        f.write(b if isinstance(b, str) else json.dumps(b))
    return pinned.complete_results(path, rc, name, extra)


good_b, failed_b = json.loads(GOOD), json.loads(FAILED)
size_b = dict(good_b)
del size_b["compile_time"]
check("pinned complete_results: a whole file is complete; one without every outcome, with a malformed outcome or "
      "failure, or a baseline with a failure, is not",
      cr("gcc-O1", good_b) and cr("lean-cc-O1", failed_b, 1) and cr("gcc-Os-size", size_b)
      and cr("lean-cc-O1", dict(good_b, cc_version=failed_b["cc_version"]))
      and not cr("gcc-O1", {"schema": run.SCHEMA, "workloads": {}})
      and cr("gcc-O1", {"schema": run.SCHEMA, "cc_version": GCC_V, "workloads": {}}, extra=("--workloads", "fib"))
      and not cr("gcc-O1", dict(good_b, workloads={n: {} for n in ALL_W[1:]}))
      and not cr("gcc-O1", size_b)
      and not cr("gcc-O1", dict(good_b, workloads=dict(good_b["workloads"], fib=None)))
      and not cr("lean-cc-O1", dict(failed_b, failures=["x"]), 1)
      and not cr("lean-cc-O1", dict(failed_b, failures=dict(failed_b["failures"], **{ALL_W[0]: 1})), 1)
      and not cr("lean-cc-O1", dict(good_b, failures={}, cc_version=failed_b["cc_version"]), 1)
      and not cr("gcc-O1", failed_b, 1) and not cr("clang-O1", failed_b, 0) and not cr("gcc-O1", failed_b, 0)
      # One cause each: the pinned banner and every outcome, but an exit
      # status, or a workload or the compile-time experiment failed.
      and cr("clang-O1", json.loads(GOOD_CLANG)) and not cr("clang-O1", json.loads(GOOD_CLANG), 1)
      and not cr("gcc-O1", dict(good_b, workloads={n: {"check": "ok"} for n in ALL_W[1:]},
                                failures={ALL_W[0]: "compile failed (1)"}))
      and not cr("gcc-O1", {**{k: v for k, v in good_b.items() if k != "compile_time"},
                            "failures": {"compile-time": "compile failed (1)"}}))
check("pinned complete_results: a baseline is the pinned toolchain's by its whole version banner (not another "
      "release of its major, not another major, not 'unknown')",
      cr("clang-O1", dict(good_b, cc_version=CLANG_V)) and not cr("clang-O1", good_b)
      and not cr("gcc-O1", dict(good_b, cc_version="gcc14-gcc (GCC) 13.3.1"))
      and not cr("gcc-O1", dict(good_b, cc_version="unknown"))
      and not cr("clang-O1", dict(good_b, cc_version="clang version 19.1.7"))
      and not cr("gcc-O1", dict(good_b, cc_version="gcc14-gcc (GCC) 14.3.0"))
      and not cr("gcc-Os-size", dict(size_b, cc_version="gcc14-gcc (GCC) 14.3.0"))
      and not cr("clang-O1", dict(good_b, cc_version="clang version 20.0.0"))
      and not cr("clang-O1", dict(good_b, cc_version=CLANG_V + " "))
      and not cr("gcc-O1", {k: v for k, v in good_b.items() if k != "cc_version"}))
check("pinned complete_results: a lean-cc file whose compiler did not answer its version probe (a binary the "
      "loader refused: every workload failed) is not a measurement",
      not cr("lean-cc-O1", dict(failed_b, cc_version="unknown"), 1)
      and not cr("lean-cc-O1", {k: v for k, v in failed_b.items() if k != "cc_version"}, 1)
      and not cr("lean-cc-O1", dict(good_b, cc_version="gcc (GCC) 14"), 0))
check("pinned measure: only the testing options (each with its value) are passed on; a --cc or --out is refused",
      all(raises(lambda e=e: pinned.measure(["gcc-O1"], "/x/lean-cc", os.path.join(SCRATCH, "pin-x"), e,
                                            run_sh=stub, log=log.append))
          for e in (["--cc", "gcc"], ["--out", "/tmp/x"], ["--workloads"], ["--reps", "--cc"]))
      and pinned.check_extra(["--cpu", "-1", "--reps", "1"]) == ["--cpu", "-1", "--reps", "1"])
idle = dict(reached=False, waited_s=1200.0, max_wait_s=1200, loadavg=[1.5, 1.2, 1.0])
pinned.measure(["gcc-O1"], "/x/lean-cc", os.path.join(SCRATCH, "pin-idle"), [], run_sh=stub, log=log.append,
               idle_wait=idle)
check("pinned measure: each results file records the idle wait's verdict",
      json.load(open(os.path.join(SCRATCH, "pin-idle", "gcc-O1.json")))["pinned_idle_wait"] == idle)
# Into a directory that already holds a file (an old result): refused, so
# no old file is taken for this invocation's.
check("pinned measure: a directory that is not empty is refused",
      raises(lambda: pinned.measure(["clang-O1"], "/x/lean-cc", mout, [], run_sh=stub, log=log.append)))
# A lean-cc path with a space reaches run.sh as one --cc word that
# run.py's shlex.split keeps whole.
argv_log = os.path.join(SCRATCH, "argv.txt")
stub2 = os.path.join(SCRATCH, "stub-argv.sh")
os.environ["ARGV_LOG"] = argv_log
with open(stub2, "w") as f:
    f.write('printf "%s\\n" "$@" > "$ARGV_LOG"; echo "${BENCH_MANIFEST-unset}" > "$ARGV_LOG.manifest"\n'
            f"out=; while [ $# -gt 0 ]; do [ \"$1\" = --out ] && out=$2; shift; done; echo '{GOOD}' > \"$out\"\n")
os.environ["BENCH_MANIFEST"] = "/elsewhere/MANIFEST"
try:
    pinned.measure(["lean-cc-O1"], "/x y/lean-cc", os.path.join(SCRATCH, "pin-out3"), [], run_sh=stub2, log=log.append)
finally:
    del os.environ["BENCH_MANIFEST"]
check("pinned measure: run.sh runs without BENCH_MANIFEST (tests/MANIFEST, which the tracker requires)",
      open(argv_log + ".manifest").read().strip() == "unset")
argv = open(argv_log).read().splitlines()
check("pinned measure: a lean-cc path with a space stays one compiler path",
      argv[argv.index("--cc") + 1] == "'/x y/lean-cc'"
      and run.shlex.split(argv[argv.index("--cc") + 1]) == ["/x y/lean-cc"])
prov_out = os.path.join(SCRATCH, "pin-out2")
saved = pinned.measure
seen_idle = []
pinned.measure = lambda names, lc, out, extra, **k: (os.makedirs(out, exist_ok=True), seen_idle.append(k), [])[2]
idle_rec = os.path.join(SCRATCH, "idle.json")
with open(idle_rec, "w") as f:
    json.dump(idle, f)
try:
    rc = pinned.main(["measure", "--set", "full", "--lean-cc", exe, "--out", prov_out, "--commit", A,
                      "--lean-cc-run", "7", "--idle-record", idle_rec])
finally:
    pinned.measure = saved
prov = json.load(open(os.path.join(prov_out, "pinned.json")))
check("pinned measure: pinned.json names the set, its configurations, the commit, the artefact's run and the binary",
      rc == 0 and prov["set"] == "full" and prov["configs"] == pinned.FULL and prov["commit"] == A
      and prov["lean_cc_run"] == "7" and prov["lean_cc_sha256"] == pinned.sha256_file(exe) and prov["missing"] == []
      and prov["schema"] == "lvcc-bench-pinned/1" and prov["idle_wait"] == idle
      and prov["workloads"] == [w["name"] for w in run.WORKLOADS]
      and seen_idle == [{"idle_wait": idle}])

# --- The library workloads: each a driver of ours, fingerprinted, with an
# expected value, outside the targets, from a bench record.
libs = [w for w in run.WORKLOADS if w["suite"] == "Libraries"]
exp = run.load_expected()
manifest = open(os.path.join(ROOT, "tests", "MANIFEST"), encoding="utf-8").read()
# Each library workload's translation units from its record, by name.
LIB_TUS = {
    "bcon-md5": ["md5.c"], "bcon-sha1": ["sha1.c"], "bcon-sha256": ["sha256.c"], "bcon-md2": ["md2.c"],
    "bcon-arcfour": ["arcfour.c"], "bcon-base64": ["base64.c"], "bcon-rot13": ["rot-13.c"], "bcon-aes": ["aes.c"],
    "bcon-blowfish": ["blowfish.c"], "wjcrypt-aes": ["WjCryptLib_Aes.c"],
    "wjcrypt-aes-modes": ["WjCryptLib_Aes.c", "WjCryptLib_AesCbc.c", "WjCryptLib_AesCtr.c", "WjCryptLib_AesOfb.c"],
    "wjcrypt-md5": ["WjCryptLib_Md5.c"], "wjcrypt-rc4": ["WjCryptLib_Rc4.c"], "wjcrypt-sha256": ["WjCryptLib_Sha256.c"],
    "wjcrypt-sha512": ["WjCryptLib_Sha512.c"], "tiny-aes": ["aes.c"], "amosnier-sha256": ["sha-256.c"],
    "branchless-utf8": [],  # header-only: the driver includes utf8.h
    "zlib-adler32": ["adler32.c"],
}
check("library workloads: the translation units of each library, as listed here, then the driver",
      {w["name"]: [os.path.basename(s[1]) for s in w["srcs"][:-1]] for w in libs} == LIB_TUS
      and all(s[0] == "cache" and s[1].startswith(w["record"] + "/") for w in libs for s in w["srcs"][:-1]))
check("library workloads: nineteen, each named after its row, outside the targets, its driver bench/libs/<name>.c "
      "last among its sources and a repository input, with an expected value, from a record of kind bench",
      len(libs) == 19 == len(run.LIBRARIES)
      and all(w["targets"] is False and not run.in_targets(w["name"])
              and w["srcs"][-1] == ("repo", f"bench/libs/{w['name']}.c")
              and f"bench/libs/{w['name']}.c" in run.REPO_INPUTS
              and os.path.isfile(os.path.join(ROOT, "bench", "libs", w["name"] + ".c"))
              and w["name"] in exp and re.fullmatch(r"[0-9a-f]{64}", exp[w["name"]])
              and any(d.startswith("-DBENCH_PASSES=") for d in w["defs"])
              and re.search(rf"(?ms)^\[{re.escape(w['record'])}\]\nkind: bench$", manifest)
              for w in libs)
      and "bench/libs/bench_lib.h" in run.REPO_INPUTS
      and sorted(os.listdir(os.path.join(ROOT, "bench", "libs")))
      == sorted([w["name"] + ".c" for w in libs] + ["bench_lib.h"]))
# The quote-search directories hold only fingerprinted headers.
qs = os.path.join(SCRATCH, "qs")
for d in sorted({os.path.dirname(p) for w in run.WORKLOADS for r, p in w["srcs"] + w.get("incs", []) if r == "repo"}
                | {w_[1] for w in run.WORKLOADS for w_ in w.get("incs", []) if w_[0] == "repo"}):
    os.makedirs(os.path.join(qs, d), exist_ok=True)
for p in run.REPO_INPUTS:
    os.makedirs(os.path.join(qs, os.path.dirname(p)), exist_ok=True)
    open(os.path.join(qs, p), "w").close()
qs_ok = not raises_failure(lambda: run.check_repo_include_dirs(qs))
open(os.path.join(qs, "scripts", "tracker", "classics", "other.c"), "w").close()
qs_ok2 = not raises_failure(lambda: run.check_repo_include_dirs(qs))
open(os.path.join(qs, "bench", "libs", "utf8.h"), "w").close()
qs_hdr = raises_failure(lambda: run.check_repo_include_dirs(qs))
os.remove(os.path.join(qs, "bench", "libs", "utf8.h"))
os.makedirs(os.path.join(qs, "bench", "libs", "sub"))
qs_dir = raises_failure(lambda: run.check_repo_include_dirs(qs))
os.rmdir(os.path.join(qs, "bench", "libs", "sub"))
open(os.path.join(qs, "scripts", "tracker", "classics", "x.h"), "w").close()
qs_cls = raises_failure(lambda: run.check_repo_include_dirs(qs))
os.remove(os.path.join(qs, "scripts", "tracker", "classics", "x.h"))
open(os.path.join(qs, "bench", "libs", "utf8.h.gch"), "w").close()
qs_gch = raises_failure(lambda: run.check_repo_include_dirs(qs))
os.remove(os.path.join(qs, "bench", "libs", "utf8.h.gch"))
# Quoted includes: resolved beside the including file, each must be an
# input the workload is compared on.
def qi(text):
    with open(os.path.join(qs, "bench", "libs", "bcon-aes.c"), "w") as f:
        f.write(text)
    return not raises_failure(lambda: run.check_quoted_includes(qs))


check("run.py: a quoted #include of a repository file beside the source must be one the workload is compared on "
      "(a header of its directory: yes; another directory's, or a .c file: no; one not beside it: not checked)",
      qi('#include "bench_lib.h"\n#include "aes.h"\n') and not qi(' #  include "../embench/support.h"\n')
      and not qi('#include "bcon-md5.c"\n') and qi('#include <stdio.h>\n'))
with open(os.path.join(qs, "bench", "libs", "bcon-aes.c"), "w") as f:
    f.write("")
check("run.py: a header or directory beside a repository source that is not fingerprinted is refused (a quoted "
      "#include searches there first); other files there are not",
      qs_ok and qs_ok2 and qs_hdr and qs_dir and qs_cls and qs_gch)
out_ok = "kat: ok (3 checks)\npasses 3000 result 00ff buffer 0123abcd\n"
# Each library workload's registered check (Bench.check with its own
# spec), against an expected digest of OUT_OK.
import argparse as _ap  # noqa: E402
import hashlib as _hl  # noqa: E402
chk = object.__new__(run.Bench)
chk.a = _ap.Namespace(update_expected=False)
chk.log = lambda m: None
out_mut = out_ok.replace("result 00ff", "result 00fe")


def lib_check(w, text):
    path = os.path.join(SCRATCH, "lib-check.out")
    with open(path, "w") as f:
        f.write(text)
    chk.expected = {w["name"]: _hl.sha256(out_ok.encode()).hexdigest()}
    try:
        return chk.check(w, w["check"], path)
    except run.Failure as e:
        return "WRONG OUTPUT" if "WRONG OUTPUT" in str(e) else "malformed"


lib_res = {w["name"]: [lib_check(w, t) for t in (out_ok, "kat md5: FAILED\n" + out_ok, out_mut)] for w in libs}
check("library workloads: each one's registered check passes its expected output, and refuses a malformed output "
      "and a same-shape output of another digest",
      all(v == ["ok", "malformed", "WRONG OUTPUT"] for v in lib_res.values()) and len(lib_res) == 19)
check("library workloads: the output check takes the drivers' whole output and nothing else",
      re.search(run.LIB_OUTPUT, out_ok) is not None
      and not re.search(run.LIB_OUTPUT, "kat md5: FAILED\n" + out_ok)
      and not re.search(run.LIB_OUTPUT, out_ok + "extra\n")
      and not re.search(run.LIB_OUTPUT, out_ok.replace("buffer 0123abcd", "buffer 0123")))

# --- source_info: the checkout's commit and the workflow run.
saved_repo, saved_env = run.REPO, dict(os.environ)
try:
    run.REPO = repo
    os.environ.update(GITHUB_ACTIONS="true", GITHUB_SERVER_URL="https://github.com", GITHUB_REPOSITORY=REPO,
                      GITHUB_RUN_ID="42")
    si = run.source_info()
    with open(os.path.join(repo, "f"), "w") as f:
        f.write("2\n")
    os.environ.pop("GITHUB_ACTIONS")
    si2 = run.source_info()
    run.REPO = os.path.join(SCRATCH, "not-a-checkout")  # (git looks no higher than SCRATCH)
    os.makedirs(run.REPO)
    os.environ["GIT_CEILING_DIRECTORIES"] = SCRATCH
    si3 = run.source_info()
    run.REPO = os.path.join(repo, "nested")  # inside another checkout: not that checkout's commit
    os.makedirs(run.REPO)
    si4 = run.source_info()
finally:
    run.REPO = saved_repo
    os.environ.clear()
    os.environ.update(saved_env)
check("run.py source: the commit, whether the tracked files were clean, and the workflow run under GitHub Actions",
      si == dict(commit=pinned.git_head(repo), clean=True, run="https://github.com/o/r/actions/runs/42")
      and si2 == dict(commit=pinned.git_head(repo), clean=False, run=None)
      and si3 == dict(commit=None, clean=None, run=None) and si4 == dict(commit=None, clean=None, run=None))
