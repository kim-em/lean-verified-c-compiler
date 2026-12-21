#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""bench/pinned.py: the steps of the pinned machine's nightly benchmark job
(.github/workflows/nightly.yml, `pinned-pick` and `pinned`;
docs/BENCHMARKS.md, *Nightly runs*), each runnable on its own:

  stamp DIR        (ci.yml, after the build) write DIR/commit (this
                   checkout's HEAD) and DIR/lean-cc.sha256 beside the
                   lean-cc binary DIR/lean-cc, the artefact the pinned job
                   measures.
  pick             (hosted) choose the main commit to measure: the newest
                   successful CI run of a push to main whose lean-cc
                   artefact is still there, and whether tonight is the index set or the full
                   set; prints sha=, run_id= and set= lines for
                   $GITHUB_OUTPUT.
  verify DIR       (pinned) check the downloaded artefact against this
                   checkout: its commit is HEAD, its binary's sha256 is
                   the stamped one; makes the binary executable.
  wait-idle        (pinned) wait, up to --max-wait seconds, for every load
                   average to be at most the protocol's start limit; a run
                   that starts without it is still measured. --record FILE
                   writes the verdict, which measure --idle-record copies
                   into pinned.json and every results file
                   (`pinned_idle_wait`), so the tracker marks a run whose
                   wait timed out as not protocol-grade even if the load
                   later fell.
  measure          (pinned) run bench/run.sh for the set's configurations,
                   one results file each, named as bench/results/ names
                   them, and pinned.json, the run's provenance, into a
                   directory that must be new or empty.

The GitHub API is read with the token in $GITHUB_TOKEN (read-only); `pick`
needs actions: read.
"""
import argparse
import datetime
import hashlib
import http.client
import math
import json
import os
import re
import shlex
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(REPO, "bench"))
import run as bench_run  # noqa: E402
import compare as bench_compare  # noqa: E402

API = os.environ.get("GITHUB_API_URL", "https://api.github.com")
SHA = re.compile(r"[0-9a-f]{40}")
ARTIFACT = "lean-cc"
CI_WORKFLOW = "ci.yml"

# The compilers of the pinned machine (docs/BENCHMARKS.md, *The pinned
# machine*; compare.py pins their banners).
GCC = "gcc14-gcc"
CLANG = "clang-20"

# The configurations measured: (results file name, compiler, flags). The
# index set is what the tracker's index compares (lean-cc -O1 against gcc
# -O1 and clang -O1) and the -Os sizes; the full set adds the other
# levels, which the program pages compare.
INDEX = ["gcc-O1", "clang-O1", "gcc-Os-size", "lean-cc-O1"]
FULL = ([f"gcc-O{n}" for n in "0123"] + [f"clang-O{n}" for n in "0123"] + ["gcc-Os-size", "lean-cc-O1"])
# The protocol fields of every nightly results file: run.sh's defaults
# (measure passes no option but the configuration's).
NIGHTLY_PROTOCOL = dict(mode="target", workloads="all", reps=5, warmup=1, compile_reps=3, compile_input=None,
                        metric="wall-clock seconds of the whole process", statistic="median")
# The baselines' version banners (bench/run.py cc_version): exactly the
# pinned releases' (bench/compare.py PINNED_GCC, PINNED_CLANG).
BASELINE_BANNER = {"gcc": bench_compare.PINNED_GCC, "clang": bench_compare.PINNED_CLANG}
CPU = 8  # run.sh's default --cpu, which the nightly measures on (host.pinned_cpu)
# The full set runs on Sundays (UTC) and when a dispatch asks for it.
FULL_WEEKDAY = 6  # datetime.weekday(): Monday 0 ... Sunday 6


def config(name, lean_cc):
    """(compiler, flags) of results file NAME."""
    m = re.fullmatch(r"(gcc|clang|lean-cc)-O([0-3s])(-size)?", name)
    if not m:
        raise SystemExit(f"pinned: unknown configuration {name!r}")
    comp, lvl, size = m.groups()
    cc = {"gcc": GCC, "clang": CLANG, "lean-cc": lean_cc}[comp]
    flags = (["--no-default-config"] if comp == "clang" else []) + [f"-O{lvl}"]
    return cc, flags + (["--size-only"] if size else [])


def api_get(path, token=None):
    """The JSON of GitHub API PATH (a path under API, or a full URL)."""
    url = path if path.startswith("https://") else API + path
    req = urllib.request.Request(url, headers={"Accept": "application/vnd.github+json",
                                               "X-GitHub-Api-Version": "2022-11-28"})
    token = token if token is not None else os.environ.get("GITHUB_TOKEN")
    if token:
        req.add_header("Authorization", f"Bearer {token}")
    with urllib.request.urlopen(req, timeout=60) as r:
        return json.load(r)


def choose_set(event, full, now):
    """"full" or "index": FULL ("yes", "no" or "auto") decides, and under
    "auto" a scheduled run on FULL_WEEKDAY is the full set."""
    if full == "yes":
        return "full"
    if full == "no":
        return "index"
    return "full" if event == "schedule" and now.weekday() == FULL_WEEKDAY else "index"


def run_created(repo, run_id, get, sleep=time.sleep):
    """When workflow run RUN_ID was created (UTC): the same in every
    attempt of the run, so that a re-run chooses the set its first attempt
    did (a Sunday run re-run on Monday still measures the full set, and
    does not replace its full artefact with an index one). SystemExit if
    it cannot be read."""
    try:
        r = retrying(get, f"/repos/{repo}/actions/runs/{run_id}", sleep=sleep)
        at = r.get("created_at") if isinstance(r, dict) else None
        if not (isinstance(at, str) and re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", at)):
            raise ValueError(f"no creation time ({at!r})")
        return datetime.datetime.strptime(at, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc)
    except API_ERRORS as e:
        raise SystemExit(f"pinned: workflow run {run_id}'s creation time could not be read: {e}")


# The events of a CI run on main whose artefact may be measured: a push,
# or a dispatch on main (which refreshes the artefact when no push has
# come for longer than it is kept).
PICK_EVENTS = ("push", "workflow_dispatch")
# The errors of one API request: an HTTP status, its transport, its body.
API_ERRORS = (urllib.error.URLError, OSError, ValueError, http.client.HTTPException)


def transient(e):
    """Whether API error E may pass on retrying: not an HTTP 4xx (but 429)."""
    return not isinstance(e, urllib.error.HTTPError) or e.code >= 500 or e.code == 429


def retrying(get, path, tries=3, sleep=time.sleep):
    """GET(PATH), retried after a transient error (up to TRIES in all,
    2 s then 4 s apart); the last error is raised."""
    for k in range(tries):
        try:
            return get(path)
        except API_ERRORS as e:
            if k == tries - 1 or not transient(e):
                raise
            sleep(2 * 2 ** k)


# The picker's time: pinned-pick's job has 10 minutes (nightly.yml); past
# this no request is made, and the job fails saying so.
PICK_BUDGET_S = 480


def pick(repo, get, per_page=50, pages=4, log=lambda m: print(m, file=sys.stderr), sleep=time.sleep,
         budget=PICK_BUDGET_S, clock=time.monotonic):
    """(head_sha, run_id) of the newest successful CI run on main of REPO
    (a push or a dispatch) that still has its lean-cc artefact and whose
    commit is on main; GET(path) reads the API. At most PAGES pages of
    PER_PAGE runs are read, newest first. A run whose artefacts cannot be
    read is skipped (LOG says so); a commit the API reports missing (404,
    422) is not on main; any other failure of the ancestry lookup, after
    retries, is an error. Each page's runs are examined before the next
    page is read, and no request is made BUDGET seconds after the first
    (SystemExit)."""
    end = clock() + budget
    get_api = get

    def get(path):
        if clock() > end:
            raise SystemExit(f"pinned: the pick's {budget} s are spent before a CI run with its lean-cc artefact "
                             f"was found")
        return get_api(path)

    seen = 0
    for page in range(1, pages + 1):
        q = urllib.parse.urlencode({"branch": "main", "status": "success",
                                    "per_page": str(per_page), "page": str(page)})
        try:
            resp = retrying(get, f"/repos/{repo}/actions/workflows/{CI_WORKFLOW}/runs?{q}", sleep=sleep)
            got = resp.get("workflow_runs") if isinstance(resp, dict) else None
            if not isinstance(got, list):
                raise ValueError("a runs page without a list of runs")
        except API_ERRORS as e:
            if page == 1:
                raise
            log(f"pinned: runs page {page} could not be read ({e}); the pages already read stand")
            break
        seen += len(got)
        found = _pick_page(repo, get, got, log, sleep)
        if found:
            return found
        if len(got) < per_page:
            break
    raise SystemExit(f"pinned: no successful CI run on main among the newest {seen} has its lean-cc artefact")


def _pick_page(repo, get, runs, log, sleep):
    """pick's verdict on one page of RUNS (the API lists them newest
    first; newest first by created_at here): (head_sha, run_id) or None."""
    stamp_of = lambda r: r.get("created_at") if isinstance(r.get("created_at"), str) else ""
    for r in sorted((r for r in runs if isinstance(r, dict)), key=stamp_of, reverse=True):
        sha, rid = r.get("head_sha"), r.get("id")
        if (r.get("head_branch") != "main" or r.get("event") not in PICK_EVENTS or r.get("conclusion") != "success"
                or not isinstance(sha, str)
                or not SHA.fullmatch(sha) or not isinstance(rid, int)
                or not isinstance(r.get("repository", {}), dict)
                or (r.get("repository") or {}).get("full_name", repo) != repo):
            continue
        try:
            arts = retrying(get, f"/repos/{repo}/actions/runs/{rid}/artifacts?per_page=100",
                            sleep=sleep).get("artifacts") or []
            if not isinstance(arts, list):
                raise ValueError("an artefacts list that is not a list")
            arts = [a for a in arts if isinstance(a, dict)]
        except (API_ERRORS + (AttributeError,)) as e:
            log(f"pinned: CI run {rid}: skipped (its artefacts could not be read: {e})")
            continue
        if not any(a.get("name") == ARTIFACT and not a.get("expired") for a in arts):
            continue
        try:
            cmp = retrying(get, f"/repos/{repo}/compare/{sha}...main", sleep=sleep)
        except urllib.error.HTTPError as e:
            if e.code in (404, 422):
                continue  # the commit no longer resolves (a rewritten history)
            raise SystemExit(f"pinned: the GitHub API failed comparing {sha} with main: {e}")
        except API_ERRORS as e:
            raise SystemExit(f"pinned: the GitHub API failed comparing {sha} with main: {e}")
        if cmp.get("status") not in ("ahead", "identical"):
            continue  # not (or no longer) on main
        return sha, rid
    return None


def sha256_file(path):
    h = hashlib.sha256()
    with open(path, "rb") as f:
        for chunk in iter(lambda: f.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def git_head(root=REPO):
    p = subprocess.run(["git", "-C", root, "rev-parse", "--verify", "HEAD^{commit}"],
                       capture_output=True, text=True)
    head = p.stdout.strip()
    if p.returncode != 0 or not SHA.fullmatch(head):
        raise SystemExit(f"pinned: {root} is not a git checkout with a commit")
    return head


def stamp(d, root=REPO):
    exe = os.path.join(d, "lean-cc")
    if not os.path.isfile(exe):
        raise SystemExit(f"pinned: no lean-cc in {d}")
    with open(os.path.join(d, "commit"), "w", encoding="utf-8") as f:
        f.write(git_head(root) + "\n")
    with open(os.path.join(d, "lean-cc.sha256"), "w", encoding="utf-8") as f:
        f.write(sha256_file(exe) + "\n")


def verify(d, root=REPO):
    """Checks the artefact in D against the checkout at ROOT; returns the
    binary's path."""
    exe = os.path.join(d, "lean-cc")
    try:
        with open(os.path.join(d, "commit"), encoding="utf-8") as f:
            commit = f.read().strip()
        with open(os.path.join(d, "lean-cc.sha256"), encoding="utf-8") as f:
            want = f.read().strip()
    except OSError as e:
        raise SystemExit(f"pinned: the artefact in {d} is incomplete: {e}")
    head = git_head(root)
    if commit != head:
        raise SystemExit(f"pinned: the artefact's lean-cc is of commit {commit!r}, this checkout is {head}")
    if not os.path.isfile(exe) or os.path.islink(exe):
        raise SystemExit(f"pinned: no regular file lean-cc in {d}")
    got = sha256_file(exe)
    if got != want:
        raise SystemExit(f"pinned: lean-cc's sha256 is {got}, the artefact stamped {want!r}")
    os.chmod(exe, os.stat(exe).st_mode | stat.S_IXUSR)
    return exe


def idle(loads):
    return all(x <= bench_run.IDLE_START_MAX for x in loads)


def wait_idle(max_wait, poll, loadavg=os.getloadavg, sleep=time.sleep, clock=time.monotonic, log=print,
              record=None):
    """Waits until every load average is at most the protocol's start
    limit, for at most MAX_WAIT seconds; True if it was reached by then (a
    reading taken after the deadline does not count). RECORD(verdict), if
    given, receives {"reached", "waited_s", "max_wait_s", "loadavg"}."""
    if not (math.isfinite(max_wait) and max_wait > 0 and math.isfinite(poll) and poll > 0):
        raise SystemExit("pinned: wait-idle needs a finite --max-wait and --poll above 0")
    t0 = clock()
    done = lambda ok, now, loads: (record and record(dict(reached=ok, waited_s=round(now - t0, 1),
                                                          max_wait_s=max_wait, loadavg=loads)), ok)[1]
    deadline = t0 + max_wait
    while True:
        loads = list(loadavg())
        now = clock()
        if now <= deadline and idle(loads):
            log(f"pinned: idle after {now - t0:.0f} s (load averages {loads})")
            return done(True, now, loads)
        if now >= deadline:
            log(f"pinned: not idle after {max_wait} s (load averages {loads}); measuring anyway, "
                "and the results record it (not protocol-grade)")
            return done(False, now, loads)
        sleep(min(poll, deadline - now))


# The start of `lean-cc --version`'s first line.
LEAN_CC_BANNER = "lean-cc "
# The options measure passes on to run.sh (testing; the nightly passes
# none), each with its value.
MEASURE_EXTRA = ("--workloads", "--reps", "--warmup", "--cpu", "--compile-reps")


def check_extra(extra):
    """EXTRA, if it is pairs of MEASURE_EXTRA options and values; else exits."""
    if len(extra) % 2 or any(o not in MEASURE_EXTRA or v.startswith("-") and o != "--cpu"
                             for o, v in zip(extra[::2], extra[1::2])):
        raise SystemExit(f"pinned: measure passes on only {', '.join(MEASURE_EXTRA)}, each with a value: "
                         f"{' '.join(extra)!r}")
    return extra


def complete_results(path, rc, name, extra=()):
    """Whether PATH is a whole results file of configuration NAME that
    run.sh exiting RC wrote: every outcome the nightly's run (no EXTRA)
    makes, each workload's a result or a recorded failure, and the
    compile-time experiment's unless sizes only; GCC's and Clang's (the
    baselines) with no failure and exit 0, lean-cc's exit 0, or exit 1
    with the failures it records. With EXTRA (testing) the outcomes are
    not counted."""
    try:
        with open(path, encoding="utf-8") as f:
            b = json.load(f)
    except (OSError, ValueError):
        return False
    if not isinstance(b, dict) or b.get("schema") != bench_run.SCHEMA:
        return False
    wl, fails = b.get("workloads"), b.get("failures", {})
    if not (isinstance(wl, dict) and isinstance(fails, dict) and all(isinstance(v, dict) for v in wl.values())
            and all(isinstance(v, str) for v in fails.values())):
        return False
    if not extra:
        if any(w["name"] not in wl and w["name"] not in fails for w in bench_run.WORKLOADS):
            return False
        if not name.endswith("-size") and not (isinstance(b.get("compile_time"), dict) or "compile-time" in fails):
            return False
    if not name.startswith("lean-cc-"):
        # The pinned toolchain's banner: a runner whose toolchain drifted
        # (or a compiler that printed none, "unknown") is not the baseline.
        comp = name.split("-")[0]
        return (rc == 0 and not fails and isinstance(b.get("cc_version"), str)
                and b["cc_version"] == BASELINE_BANNER[comp])
    # lean-cc answered run.py's version probe (bench/run.py cc_version):
    # a binary that never ran (a loader refusing it) fails every workload,
    # which is not a measurement of it.
    if not (isinstance(b.get("cc_version"), str) and b["cc_version"].startswith(LEAN_CC_BANNER)):
        return False
    return rc == 0 or (rc == 1 and bool(fails))


def mark_idle_wait(path, verdict):
    """Adds the nightly idle wait's VERDICT to results file PATH, as
    `pinned_idle_wait` (docs/BENCHMARKS.md, Nightly runs)."""
    with open(path, encoding="utf-8") as f:
        b = json.load(f)
    b["pinned_idle_wait"] = verdict
    with open(path, "w", encoding="utf-8") as f:
        json.dump(b, f, indent=1)
        f.write("\n")


def measure(names, lean_cc, out, extra, run_sh=None, log=print, idle_wait=None):
    """Runs bench/run.sh for each configuration NAMES, results in OUT (new
    or empty, so that every file in it is this invocation's); returns the
    names without a complete results file. IDLE_WAIT, the wait's verdict,
    is added to each results file."""
    run_sh = run_sh or os.path.join(REPO, "bench", "run.sh")
    check_extra(extra)
    os.makedirs(out, exist_ok=True)
    if os.listdir(out):
        raise SystemExit(f"pinned: {out} is not empty (measure writes into a new or empty directory)")
    missing = []
    for name in names:
        cc, flags = config(name, lean_cc)
        # run.py splits --cc as a command line: one path stays one word.
        cc = shlex.quote(cc)
        dest = os.path.join(out, name + ".json")
        cmd = ["bash", run_sh, "--cc", cc, *flags, "--out", dest, *extra]
        log("pinned: " + " ".join(cmd))
        sys.stdout.flush()
        # run.sh verifies against tests/MANIFEST: BENCH_MANIFEST (the tests'
        # override) is not passed on.
        rc = subprocess.run(cmd, env={k: v for k, v in os.environ.items() if k != "BENCH_MANIFEST"}).returncode
        # A workload that fails (lean-cc refusing it) is recorded in the
        # file and exits 1; any other exit, or a file that is not whole, is
        # a failed configuration.
        if not complete_results(dest, rc, name, extra):
            log(f"pinned: {name}: no complete results file (exit {rc})")
            missing.append(name)
        elif idle_wait is not None:
            mark_idle_wait(dest, idle_wait)
    return missing


def main(argv=None):
    ap = argparse.ArgumentParser(prog="bench/pinned.py", description=__doc__.split("\n\n")[0])
    sub = ap.add_subparsers(dest="cmd", required=True)
    s = sub.add_parser("stamp")
    s.add_argument("dir")
    p = sub.add_parser("pick")
    p.add_argument("--repo", required=True)
    p.add_argument("--event", default="schedule")
    p.add_argument("--full", choices=["auto", "yes", "no"], default="auto")
    p.add_argument("--run-id", type=int, help="this workflow run: the set is chosen by its creation date "
                   "(the same in a re-run); default: now")
    v = sub.add_parser("verify")
    v.add_argument("dir")
    w = sub.add_parser("wait-idle")
    w.add_argument("--max-wait", type=float, default=1200)
    w.add_argument("--poll", type=float, default=30)
    w.add_argument("--record", help="write the verdict (JSON) here")
    m = sub.add_parser("measure")
    m.add_argument("--set", choices=["index", "full"], required=True)
    m.add_argument("--lean-cc", required=True)
    m.add_argument("--out", required=True)
    m.add_argument("--commit", help="the measured commit (default: this checkout's HEAD)")
    m.add_argument("--lean-cc-run", help="the CI run whose artefact lean-cc is")
    m.add_argument("--configs", help="testing: comma-separated configurations instead of the set's")
    m.add_argument("--idle-record", help="wait-idle --record's file")
    a, extra = ap.parse_known_args(argv)
    if extra and a.cmd != "measure":
        ap.error("unrecognized arguments: " + " ".join(extra))
    if a.cmd == "stamp":
        stamp(a.dir)
    elif a.cmd == "pick":
        sha, rid = pick(a.repo, api_get)
        now = (run_created(a.repo, a.run_id, api_get) if a.run_id is not None
               else datetime.datetime.now(datetime.timezone.utc))
        print(f"sha={sha}\nrun_id={rid}\nset={choose_set(a.event, a.full, now)}")
    elif a.cmd == "verify":
        print(f"pinned: lean-cc {verify(a.dir)} is of this checkout's commit {git_head()}")
    elif a.cmd == "wait-idle":
        def rec(v):
            with open(a.record, "w", encoding="utf-8") as f:
                json.dump(v, f)
        wait_idle(a.max_wait, a.poll, record=rec if a.record else None)
    elif a.cmd == "measure":
        # Extra arguments (e.g. --workloads, --cpu, --reps) go to every
        # run.sh: for testing; the nightly job passes none.
        names = a.configs.split(",") if a.configs else (FULL if a.set == "full" else INDEX)
        start = datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
        idle_wait = None
        if a.idle_record:
            try:
                with open(a.idle_record, encoding="utf-8") as f:
                    idle_wait = json.load(f)
            except (OSError, ValueError):
                idle_wait = {"reached": False, "note": "the wait's record could not be read"}
            if not isinstance(idle_wait, dict) or not isinstance(idle_wait.get("reached"), bool):
                idle_wait = {"reached": False, "note": "the wait's record is malformed"}
        missing = measure(names, a.lean_cc, a.out, extra, idle_wait=idle_wait)
        env = os.environ
        run = (f"{env['GITHUB_SERVER_URL']}/{env['GITHUB_REPOSITORY']}/actions/runs/{env['GITHUB_RUN_ID']}"
               if env.get("GITHUB_ACTIONS") == "true" and env.get("GITHUB_RUN_ID") else None)
        prov = dict(schema="lvcc-bench-pinned/1", set=a.set, configs=names, missing=missing,
                    commit=a.commit or git_head(), run=run, lean_cc_run=a.lean_cc_run,
                    lean_cc_sha256=sha256_file(a.lean_cc) if os.path.isfile(a.lean_cc) else None,
                    idle_wait=idle_wait,
                    # The workloads each results file has an outcome of (run.sh's, or
                    # a --workloads subset's): fetch_pinned.py checks each file has them.
                    workloads=(extra[extra.index("--workloads") + 1].split(",") if "--workloads" in extra
                               else [w["name"] for w in bench_run.WORKLOADS]),
                    start=start, end=datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
        with open(os.path.join(a.out, "pinned.json"), "w", encoding="utf-8") as f:
            json.dump(prov, f, indent=1)
            f.write("\n")
        if missing:
            print(f"pinned: no results for {', '.join(missing)}", file=sys.stderr)
            return 1
    return 0


if __name__ == "__main__":
    sys.exit(main())
