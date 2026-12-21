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


# The events of a CI run on main whose artefact may be measured: a push,
# or a dispatch on main (which refreshes the artefact when no push has
# come for longer than it is kept).
PICK_EVENTS = ("push", "workflow_dispatch")


def pick(repo, get, per_page=50, pages=4):
    """(head_sha, run_id) of the newest successful CI run on main of REPO
    (a push or a dispatch) that still has its lean-cc artefact and whose
    commit is on main; GET(path) reads the API. At most PAGES pages of
    PER_PAGE runs are read, newest first."""
    runs = []
    for page in range(1, pages + 1):
        q = urllib.parse.urlencode({"branch": "main", "status": "success",
                                    "per_page": str(per_page), "page": str(page)})
        try:
            got = get(f"/repos/{repo}/actions/workflows/{CI_WORKFLOW}/runs?{q}").get("workflow_runs") or []
        except (urllib.error.URLError, OSError, ValueError, http.client.HTTPException):
            if page == 1:
                raise
            break  # the pages already read stand
        runs += got
        if len(got) < per_page:
            break
    for r in sorted(runs, key=lambda r: r.get("created_at") or "", reverse=True):
        sha, rid = r.get("head_sha"), r.get("id")
        if (r.get("head_branch") != "main" or r.get("event") not in PICK_EVENTS or r.get("conclusion") != "success"
                or not isinstance(sha, str)
                or not SHA.fullmatch(sha) or not isinstance(rid, int)
                or (r.get("repository") or {}).get("full_name", repo) != repo):
            continue
        arts = get(f"/repos/{repo}/actions/runs/{rid}/artifacts?per_page=100").get("artifacts") or []
        if not any(a.get("name") == ARTIFACT and not a.get("expired") for a in arts):
            continue
        try:
            cmp = get(f"/repos/{repo}/compare/{sha}...main")
        except urllib.error.HTTPError:
            continue  # the commit no longer resolves (a rewritten history)
        if cmp.get("status") not in ("ahead", "identical"):
            continue  # not (or no longer) on main
        return sha, rid
    raise SystemExit(f"pinned: no successful CI run on main among the newest {len(runs)} has its lean-cc artefact")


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


def complete_results(path, rc):
    """Whether PATH is a whole results file that run.sh exiting RC wrote:
    exit 0, or exit 1 with the workload failures it records."""
    try:
        with open(path, encoding="utf-8") as f:
            b = json.load(f)
    except (OSError, ValueError):
        return False
    if not isinstance(b, dict) or b.get("schema") != bench_run.SCHEMA or not isinstance(b.get("workloads"), dict):
        return False
    return rc == 0 or (rc == 1 and bool(b.get("failures")))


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
        rc = subprocess.run(cmd).returncode
        # A workload that fails (lean-cc refusing it) is recorded in the
        # file and exits 1; any other exit, or a file that is not whole, is
        # a failed configuration.
        if not complete_results(dest, rc):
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
        now = datetime.datetime.now(datetime.timezone.utc)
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
