#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/fetch_pinned.py --repo OWNER/NAME --out DIR

The benchmark results the tracker shows beside the committed sample set
(docs/TRACKER.md, *Benchmark results*): the newest nightly run on main whose
`pinned` job succeeded, and, if that run measured only the index set, the
newest such run that measured the full set (bench/pinned.py). Each run's
results files are written to DIR/<run id>/ (its pinned.json, the run's
provenance, beside them), and the results files' paths are printed one per
line, the full set's first, so that the newest run's files come last
(generate.py reads a workload from the last file given that has it).

An artefact is read only if it is exactly what bench/pinned.py measure
writes for its set: pinned.json (schema lvcc-bench-pinned/1, the set's
configurations, none missing, the run that made it, the idle wait's
verdict) and one results file per configuration, each a bench/run.py
results file of that configuration by the nightly's recipe (pinned.py
NIGHTLY_PROTOCOL and the configuration's flags; an artefact of an older
recipe is skipped), measured at pinned.json's commit in that run, dated,
with that idle verdict, and with the fields the tracker reads well formed.
Any other artefact is skipped, with a warning, and the next older run is
tried. A run's artefact counts only if the pinned job that uploaded it (an
attempt's) succeeded; runs are taken in the order of their artefacts' upload.

Nothing found (or the API unreachable) prints nothing and a warning, and
exits 0: the page then shows the committed set alone. GITHUB_TOKEN (read
access to actions) authenticates the API.
"""
import argparse
import http.client
import importlib.util
import io
import json
import math
import os
import re
import sys
import time
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import generate  # noqa: E402


def _pinned():
    """bench/pinned.py, as a module: the sets' configurations."""
    spec = importlib.util.spec_from_file_location("bench_pinned", os.path.join(generate.REPO, "bench", "pinned.py"))
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


PINNED = _pinned()
SETS = {"index": list(PINNED.INDEX), "full": list(PINNED.FULL)}
PINNED_SCHEMA = "lvcc-bench-pinned/1"
# The errors of an API request: the request, its transport or its body.
TRANSPORT = (urllib.error.URLError, ValueError, OSError, http.client.HTTPException)

# The whole fetch's time: an API that answers the runs list but times out
# on each run's jobs (120 s a request, up to 120 runs) would otherwise hold
# the tracker job past its timeout, never reaching the sample fallback.
# Past it, no request is made: the runs already read stand.
BUDGET_S = 900

API = os.environ.get("GITHUB_API_URL", "https://api.github.com")
SERVER = os.environ.get("GITHUB_SERVER_URL", "https://github.com")
WORKFLOW = "nightly.yml"
JOB = "pinned"
# The files a pinned artefact may hold (bench/pinned.py): results files
# named as bench/results/ names them, and pinned.json.
RESULTS_NAME = re.compile(r"(?:gcc|clang|lean-cc)-O[0-3s](?:-size)?\.json")
MAX_BYTES = 64 << 20


class _StripAuthOnRedirect(urllib.request.HTTPRedirectHandler):
    """An artefact's zip redirects to signed storage, which refuses the API
    token: the Authorization header is not sent to another host."""
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        new = super().redirect_request(req, fp, code, msg, headers, newurl)
        if new is not None and urllib.parse.urlsplit(newurl).netloc != urllib.parse.urlsplit(req.full_url).netloc:
            new.remove_header("Authorization")
        return new


_OPENER = urllib.request.build_opener(_StripAuthOnRedirect)


def http_get(path, raw=False):
    url = path if path.startswith("https://") else API + path
    req = urllib.request.Request(url, headers={"Accept": "application/vnd.github+json",
                                               "X-GitHub-Api-Version": "2022-11-28"})
    token = os.environ.get("GITHUB_TOKEN")
    if token:
        req.add_header("Authorization", f"Bearer {token}")
    with _OPENER.open(req, timeout=120) as r:
        data = r.read(MAX_BYTES + 1)
    if len(data) > MAX_BYTES:
        raise ValueError(f"{url}: more than {MAX_BYTES} bytes")
    return data if raw else json.loads(data)


def unpack(blob):
    """{name: bytes} of an artefact zip, refusing any member that is not a
    results file or pinned.json at its top level, and a name twice."""
    out = {}
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        for info in z.infolist():
            n = info.filename
            if info.is_dir() or not (RESULTS_NAME.fullmatch(n) or n == "pinned.json"):
                raise ValueError(f"unexpected member {n!r}")
            if n in out:
                raise ValueError(f"member {n!r} twice")
            out[n] = z.read(info)
    if "pinned.json" not in out:
        raise ValueError("no pinned.json")
    return out


def expected_key(name):
    """(compiler, level, size only) that results file NAME must hold."""
    comp, lvl, size = re.fullmatch(r"(gcc|clang|lean-cc)-O([0-3s])(-size)?\.json", name).groups()
    return comp, f"-O{lvl}", bool(size)


def load_json(data, n):
    """The JSON of member N's bytes DATA as generate.py reads a file (UTF-8,
    no byte-order mark: UTF-16, UTF-32 or a BOM, which json.loads accepts
    in bytes, would stop the page), checked by utf8; else ValueError."""
    if isinstance(data, bytes):
        try:
            data = data.decode("utf-8")
        except UnicodeDecodeError as e:
            raise ValueError(f"{n}: not UTF-8 ({e.reason})")
    if data.startswith("\ufeff"):
        raise ValueError(f"{n}: begins with a byte-order mark")
    v = json.loads(data)
    utf8(v, n)
    return v


def utf8(v, n):
    """ValueError unless decoded JSON V (file N) is text the page can be
    written in: no lone surrogate (an escape such as "\\ud800")."""
    try:
        json.dumps(v, ensure_ascii=False).encode("utf-8")
    except UnicodeEncodeError as e:
        raise ValueError(f"{n}: text that is not UTF-8 ({e.reason})")


def _finite(v):
    """A finite number a float holds: an int or a finite float, of
    magnitude under 10^12 (compared exactly, so a huge int does not
    overflow; no recorded time, size or load comes near it)."""
    return (((isinstance(v, int) and not isinstance(v, bool)) or (isinstance(v, float) and math.isfinite(v)))
            and -10**12 < v < 10**12)


def _pos(v):
    """A finite number above 0."""
    return _finite(v) and v > 0


def _size(sz):
    """Sizes as bench/run.py records them: the executable's (load_memsz
    among them) and the objects', each a map of nonnegative integers."""
    return (isinstance(sz, dict) and set(sz) == {"exe", "obj"}
            and all(isinstance(p, dict) and p and all(isinstance(x, int) and not isinstance(x, bool) and 0 <= x < 10**12
                                                       for x in p.values()) for p in sz.values())
            and _pos(sz["exe"].get("load_memsz")))


def check_outcomes(n, b, size, comp, roster, reps):
    """ValueError unless results file N's (B's) outcomes are those of the
    nightly's run.sh: one per workload of ROSTER (pinned.json's), each a
    result or (lean-cc's only) a recorded failure, and, unless SIZE (sizes
    only), the compile-time experiment's; each result with its build's
    arguments, its sizes, a passed output check and, unless SIZE, REPS
    timed samples, finite and positive, with their median and spread."""
    wl, fails = b["workloads"], b.get("failures", {})
    if not all(isinstance(v, str) for v in fails.values()):
        raise ValueError(f"{n}: its failures are malformed")
    if set(wl) & set(fails):
        raise ValueError(f"{n}: {sorted(set(wl) & set(fails))} both measured and failed")
    if set(wl) | (set(fails) - {"compile-time"}) != set(roster):
        raise ValueError(f"{n}: its outcomes are not one per workload of the run "
                         f"(missing {sorted(set(roster) - set(wl) - set(fails))}, "
                         f"extra {sorted((set(wl) | set(fails)) - set(roster) - {'compile-time'})})")
    if comp != "lean-cc" and fails:
        raise ValueError(f"{n}: a baseline with failures ({sorted(fails)})")
    if not size and not (isinstance(b.get("compile_time"), dict) and b["compile_time"]) and "compile-time" not in fails:
        raise ValueError(f"{n}: no outcome of the compile-time experiment")
    for wn, w in wl.items():
        if not (isinstance(w, dict) and isinstance(w.get("args"), list) and isinstance(w.get("build_id"), str)):
            raise ValueError(f"{n}: workload {wn!r} is not a record of a build")
        if w.get("check") != ("not run (--size-only)" if size else "ok"):
            raise ValueError(f"{n}: workload {wn!r}'s output check is {w.get('check')!r}")
        if not _size(w.get("size")):
            raise ValueError(f"{n}: workload {wn!r} has no well-formed sizes")
        if size:
            continue
        rt = w.get("runtime")
        sp = rt.get("rel_spread") if isinstance(rt, dict) else None
        if not (isinstance(rt, dict) and all(_pos(rt.get(k)) for k in ("median", "min", "max"))
                and _finite(sp) and sp >= 0
                and isinstance(rt.get("samples"), list) and len(rt["samples"]) == reps
                and all(_pos(x) for x in rt["samples"])):
            raise ValueError(f"{n}: workload {wn!r} has no well-formed runtime of {reps} samples")


def check_artifact(files, run_url=None):
    """pinned.json of FILES (unpack's) if FILES is a complete measurement
    of its set (see the module's docstring) by workflow run RUN_URL (when
    given); else ValueError."""
    prov = load_json(files["pinned.json"], "pinned.json")
    if not isinstance(prov, dict) or prov.get("schema") != PINNED_SCHEMA:
        raise ValueError(f"pinned.json is not {PINNED_SCHEMA}")
    st = prov.get("set")
    if st not in SETS or prov.get("configs") != SETS[st]:
        raise ValueError("pinned.json names no set, or not that set's configurations")
    if prov.get("missing") != []:
        raise ValueError(f"configurations missing: {prov.get('missing')!r}")
    commit = prov.get("commit")
    if not (isinstance(commit, str) and generate.SHA.fullmatch(commit)):
        raise ValueError("pinned.json records no commit")
    run = prov.get("run")
    if not (isinstance(run, str) and re.fullmatch(r"https://[^/]+/[^/]+/[^/]+/actions/runs/\d+", run)
            and run_url in (None, run)):
        raise ValueError(f"pinned.json's run {run!r} is not the workflow run {run_url}")
    idle = prov.get("idle_wait")
    if not (isinstance(idle, dict) and isinstance(idle.get("reached"), bool)):
        raise ValueError("pinned.json records no idle-wait verdict")
    la = idle.get("loadavg", [])
    if not (isinstance(la, list) and len(la) <= 3 and all(_finite(x) and abs(x) < 1e6 for x in la)):
        raise ValueError(f"pinned.json's idle-wait readings {la!r} are not load averages")
    roster = prov.get("workloads")
    if not (isinstance(roster, list) and roster and all(isinstance(x, str) for x in roster)
            and len(set(roster)) == len(roster)):
        raise ValueError("pinned.json lists no workloads")
    names = sorted(n for n in files if n != "pinned.json")
    if names != sorted(c + ".json" for c in SETS[st]):
        raise ValueError(f"results files {names} are not the set's")
    for n in names:
        b = load_json(files[n], n)
        if not isinstance(b, dict) or b.get("schema") != generate.BENCH_SCHEMA:
            raise ValueError(f"{n} is not a {generate.BENCH_SCHEMA} file")
        if not (isinstance(b.get("protocol"), dict) and isinstance(b.get("host"), dict)
                and isinstance(b.get("workloads"), dict) and isinstance(b.get("failures", {}), dict)
                and isinstance(b["protocol"].get("size_only", False), bool)):
            raise ValueError(f"{n}: its protocol, host, workloads or failures are malformed")
        comp, lvl, size = expected_key(n)
        if generate.bench_key(b) != (comp, lvl) or bool((b.get("protocol") or {}).get("size_only")) != size:
            raise ValueError(f"{n} is not a results file of {comp} {lvl}{' (sizes only)' if size else ''}")
        want = dict(PINNED.NIGHTLY_PROTOCOL, version=generate.bench_run().PROTOCOL_VERSION)
        got = {k: b["protocol"].get(k) for k in want}
        flags = [f for f in PINNED.config(n[:-len(".json")], "lean-cc")[1] if f != "--size-only"]
        cc = {"gcc": [PINNED.GCC], "clang": [PINNED.CLANG]}.get(comp)
        argv = b.get("cc_argv")
        if comp in PINNED.BASELINE_BANNER and b.get("cc_version") != PINNED.BASELINE_BANNER[comp]:
            raise ValueError(f"{n}: not the pinned {comp} ({b.get('cc_version')!r})")
        if comp == "lean-cc" and not (isinstance(b.get("cc_version"), str)
                                      and b["cc_version"].startswith(PINNED.LEAN_CC_BANNER)):
            raise ValueError(f"{n}: lean-cc did not answer its version probe ({b.get('cc_version')!r})")
        if (got != want or b.get("cflags") != flags or b.get("ldflags") != []
                or not (isinstance(argv, list) and len(argv) == 1 and isinstance(argv[0], str))
                or (cc is not None and argv != cc) or b["host"].get("pinned_cpu") != PINNED.CPU):
            raise ValueError(f"{n} is not by the nightly recipe ({got}, cc_argv {argv!r}, cflags {b.get('cflags')!r}, "
                             f"ldflags {b.get('ldflags')!r}, CPU {b['host'].get('pinned_cpu')!r})")
        if b["protocol"].get("manifest") != "tests/MANIFEST":
            raise ValueError(f"{n} was measured against {b['protocol'].get('manifest')!r}, not tests/MANIFEST")
        inputs = b["protocol"].get("inputs")
        hexes = lambda d: isinstance(d, dict) and d and all(isinstance(v, str) and re.fullmatch(r"[0-9a-f]{64}", v)
                                                            for v in d.values())
        if not (isinstance(inputs, dict) and isinstance(inputs.get("manifest_sha256"), str)
                and re.fullmatch(r"[0-9a-f]{64}", inputs["manifest_sha256"]) and hexes(inputs.get("repo"))):
            raise ValueError(f"{n} has no input fingerprints")
        src = b.get("source")
        if not isinstance(src, dict) or src.get("commit") != commit:
            raise ValueError(f"{n} was not measured at pinned.json's commit")
        if src.get("run") != run:
            raise ValueError(f"{n} was not measured in pinned.json's run")
        if not (isinstance(b.get("date"), str) and re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", b["date"])):
            raise ValueError(f"{n} is not dated")
        if b.get("pinned_idle_wait") != idle:
            raise ValueError(f"{n}'s idle-wait verdict is not pinned.json's")
        check_outcomes(n, b, size, comp, roster, want["reps"])
    return prov


def candidates(repo, get, per_page=30, pages=4, log=lambda m: None):
    """The newest nightly runs on main whose pinned job succeeded in some
    attempt (the run itself may still be running its other jobs), newest
    first: (run id, artefact id). A run whose jobs or artefacts cannot be
    read is skipped (LOG says so)."""
    for rid, aid, _ in dated_candidates(repo, get, per_page, pages, log):
        yield rid, aid


def dated_candidates(repo, get, per_page=30, pages=4, log=lambda m: None):
    """candidates', each with its artefact's upload time."""
    runs = []
    for page in range(1, pages + 1):
        q = urllib.parse.urlencode({"branch": "main", "per_page": str(per_page), "page": str(page)})
        try:
            resp = get(f"/repos/{repo}/actions/workflows/{WORKFLOW}/runs?{q}")
            got = resp.get("workflow_runs") if isinstance(resp, dict) else None
            if not isinstance(got, list):
                raise ValueError("a runs page without a list of runs")
        except TRANSPORT as e:
            if page == 1:
                raise
            log(f"fetch_pinned: runs page {page} could not be read ({e}); the pages already read stand")
            break
        runs += got
        if len(got) < per_page:
            break
    # Newest measurement first, by the artefact's upload. A completed run's
    # artefact was uploaded before the run was last updated, so the runs
    # are read in that order (one still running first), and a run's
    # artefact is yielded once no run not yet read can have a newer one.
    def updated(r):
        # A run not completed when listed may upload after its updated_at:
        # no bound (read before any yield).
        if r.get("status") != "completed":
            return "~"
        v = r.get("updated_at")
        return v if isinstance(v, str) else "~"

    ready = []  # (upload time, run id, artefact id)
    for r in sorted((r for r in runs if isinstance(r, dict)), key=updated, reverse=True):
        while ready and ready[-1][0] >= updated(r):
            t, rid_, aid_ = ready.pop()
            yield rid_, aid_, t
        rid = r.get("id")
        if r.get("head_branch") != "main" or not isinstance(rid, int):
            continue
        try:
            # filter=all: every attempt's jobs, so that a re-run of a hosted
            # job alone does not hide the earlier attempt's pinned job.
            jobs = get(f"/repos/{repo}/actions/runs/{rid}/jobs?filter=all&per_page=100").get("jobs") or []
            arts = get(f"/repos/{repo}/actions/runs/{rid}/artifacts?per_page=100").get("artifacts") or []
            # bench-pinned-<run id>-<attempt>: each attempt's own (nightly.yml).
            art = [a for a in arts if isinstance(a.get("name"), str)
                   and re.fullmatch(rf"bench-pinned-{rid}-[1-9][0-9]*", a["name"]) and not a.get("expired")
                   and isinstance(a.get("id"), int) and isinstance(a.get("created_at"), str)]
            # The artefact's own attempt: the pinned job that was running
            # when it was uploaded, which must have succeeded.
            art = [a for a in art if any(
                j.get("name") == JOB and j.get("conclusion") == "success"
                and isinstance(j.get("started_at"), str) and isinstance(j.get("completed_at"), str)
                and j["started_at"] <= a["created_at"] <= j["completed_at"] for j in jobs)]
        except TRANSPORT + (AttributeError, TypeError) as e:
            log(f"fetch_pinned: run {rid}: skipped (its jobs or artefacts could not be read: {e})")
            continue
        if art:
            # The newest attempt whose own pinned job succeeded.
            a = max(art, key=lambda a: a["created_at"])
            ready.append((a["created_at"], rid, a["id"]))
            ready.sort()
    while ready:
        t, rid_, aid_ = ready.pop()
        yield rid_, aid_, t


def fetch(repo, out, get=http_get, log=lambda m: print(m, file=sys.stderr), budget=BUDGET_S,
          clock=time.monotonic):
    """Writes the chosen runs' files under OUT; returns the results files'
    paths, the full set's first. No request is made BUDGET seconds after
    the first: each later one fails (TimeoutError), so the search ends with
    the runs already read."""
    end = clock() + budget
    spent = []

    def get_(path, raw=False):
        if clock() > end:
            if not spent:
                spent.append(path)
                log(f"fetch_pinned: the fetch's {budget} s are spent; no further run is read")
            raise TimeoutError(f"the fetch's {budget} s are spent")
        return get(path, raw=raw)

    chosen = []
    # The directory OUT names, not one it leads to: trailing separators and
    # "." components removed (not "..", which names another directory).
    last = out
    while True:
        t = last.rstrip(os.sep)
        t = t[:-2] if t.endswith(os.sep + ".") else t
        if t == last or not t:
            break
        last = t
    if os.path.islink(last or out):
        raise ValueError(f"{out} is a symlink")
    for rid, aid, at in dated_candidates(repo, get_, log=log):
        try:
            files = unpack(get_(f"/repos/{repo}/actions/artifacts/{aid}/zip", raw=True))
            prov = check_artifact(files, f"{SERVER}/{repo}/actions/runs/{rid}")
        except TRANSPORT + (KeyError, TypeError, AttributeError, zipfile.BadZipFile, zlib.error, EOFError,
                            NotImplementedError, RuntimeError, OverflowError) as e:
            # (NotImplementedError: a compression method zipfile cannot
            # read; RuntimeError: an encrypted member.)
            log(f"fetch_pinned: run {rid}: skipped ({e})")
            continue
        if chosen and prov["set"] != "full":
            continue
        chosen.append((at, rid, prov["set"], files))
        if prov["set"] == "full":
            break
    # Oldest upload first, so that the newest measurement's files come last
    # (generate.py reads a workload from the last file that has it): a run
    # re-run while it was being read may have uploaded after one yielded
    # before it. Nothing older than the full set is read.
    chosen.sort(key=lambda c: c[0])
    full = [i for i, c in enumerate(chosen) if c[2] == "full"]
    chosen = chosen[full[-1]:] if full else chosen
    paths = []
    os.makedirs(out, exist_ok=True)
    for _, rid, _, files in chosen:
        # A new directory and new files: nothing already there (a symlink
        # included) is written through.
        d = os.path.join(out, str(rid))
        os.mkdir(d)
        for n, data in sorted(files.items()):
            with open(os.path.join(d, n), "xb") as f:
                f.write(data)
            if n != "pinned.json":
                paths.append(os.path.join(d, n))
    if not chosen:
        log("fetch_pinned: no nightly pinned results found; the page shows the committed set only")
    return paths


def main(argv=None):
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("--repo", required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args(argv)
    try:
        paths = fetch(a.repo, a.out)
    except TRANSPORT as e:
        print(f"::warning::fetch_pinned: the nightly pinned results could not be read ({e}); "
              "the page shows the committed set only", file=sys.stderr)
        return 0
    for p in paths:
        print(p)
    return 0


if __name__ == "__main__":
    sys.exit(main())
