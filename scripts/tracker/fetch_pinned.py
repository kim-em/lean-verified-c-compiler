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
configurations, none missing) and one results file per configuration, each
a bench/run.py results file of that configuration measured at
pinned.json's commit. Any other artefact is skipped, with a warning, and
the next older run is tried.

Nothing found (or the API unreachable) prints nothing and a warning, and
exits 0: the page then shows the committed set alone. GITHUB_TOKEN (read
access to actions) authenticates the API.
"""
import argparse
import http.client
import importlib.util
import io
import json
import os
import re
import sys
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

API = os.environ.get("GITHUB_API_URL", "https://api.github.com")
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


def check_artifact(files):
    """pinned.json of FILES (unpack's) if FILES is a complete measurement
    of its set (see the module's docstring); else ValueError."""
    prov = json.loads(files["pinned.json"])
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
    names = sorted(n for n in files if n != "pinned.json")
    if names != sorted(c + ".json" for c in SETS[st]):
        raise ValueError(f"results files {names} are not the set's")
    for n in names:
        b = json.loads(files[n])
        if not isinstance(b, dict) or b.get("schema") != generate.BENCH_SCHEMA:
            raise ValueError(f"{n} is not a {generate.BENCH_SCHEMA} file")
        if not (isinstance(b.get("protocol"), dict) and isinstance(b.get("host"), dict)
                and isinstance(b.get("workloads"), dict) and isinstance(b.get("failures", {}), dict)
                and isinstance(b["protocol"].get("size_only", False), bool)):
            raise ValueError(f"{n}: its protocol, host, workloads or failures are malformed")
        comp, lvl, size = expected_key(n)
        if generate.bench_key(b) != (comp, lvl) or bool((b.get("protocol") or {}).get("size_only")) != size:
            raise ValueError(f"{n} is not a results file of {comp} {lvl}{' (sizes only)' if size else ''}")
        if b["protocol"].get("mode") != "target":
            raise ValueError(f"{n} is not a target-mode run")
        if (b.get("source") or {}).get("commit") != commit:
            raise ValueError(f"{n} was not measured at pinned.json's commit")
    return prov


def candidates(repo, get, per_page=30, pages=4, log=lambda m: None):
    """The newest nightly runs on main whose pinned job succeeded in some
    attempt (the run itself may still be running its other jobs), newest
    first: (run id, artefact id). A run whose jobs or artefacts cannot be
    read is skipped (LOG says so)."""
    runs = []
    for page in range(1, pages + 1):
        q = urllib.parse.urlencode({"branch": "main", "per_page": str(per_page), "page": str(page)})
        try:
            got = get(f"/repos/{repo}/actions/workflows/{WORKFLOW}/runs?{q}").get("workflow_runs") or []
        except TRANSPORT as e:
            if page == 1:
                raise
            log(f"fetch_pinned: runs page {page} could not be read ({e}); the pages already read stand")
            break
        runs += got
        if len(got) < per_page:
            break
    # Newest measurement first: a run's latest attempt's start (a re-run of
    # an older run measures again), else its creation.
    for r in sorted(runs, key=lambda r: max(r.get("run_started_at") or "", r.get("created_at") or ""),
                    reverse=True):
        rid = r.get("id")
        if r.get("head_branch") != "main" or not isinstance(rid, int):
            continue
        try:
            # filter=all: every attempt's jobs, so that a re-run of a hosted
            # job alone does not hide the earlier attempt's pinned job.
            jobs = get(f"/repos/{repo}/actions/runs/{rid}/jobs?filter=all&per_page=100").get("jobs") or []
            if not any(j.get("name") == JOB and j.get("conclusion") == "success" for j in jobs):
                continue
            arts = get(f"/repos/{repo}/actions/runs/{rid}/artifacts?per_page=100").get("artifacts") or []
        except TRANSPORT + (AttributeError,) as e:
            log(f"fetch_pinned: run {rid}: skipped (its jobs or artefacts could not be read: {e})")
            continue
        art = [a for a in arts if a.get("name") == f"bench-pinned-{rid}" and not a.get("expired")
               and isinstance(a.get("id"), int)]
        if art:
            yield rid, art[0]["id"]


def fetch(repo, out, get=http_get, log=lambda m: print(m, file=sys.stderr)):
    """Writes the chosen runs' files under OUT; returns the results files'
    paths, the full set's first."""
    chosen = []
    if os.path.islink(out.rstrip(os.sep) or out):
        raise ValueError(f"{out} is a symlink")
    for rid, aid in candidates(repo, get, log=log):
        try:
            files = unpack(get(f"/repos/{repo}/actions/artifacts/{aid}/zip", raw=True))
            prov = check_artifact(files)
        except TRANSPORT + (KeyError, TypeError, AttributeError, zipfile.BadZipFile, zlib.error, EOFError) as e:
            log(f"fetch_pinned: run {rid}: skipped ({e})")
            continue
        if chosen and prov["set"] != "full":
            continue
        chosen.append((rid, prov["set"], files))
        if prov["set"] == "full":
            break
    paths = []
    os.makedirs(out, exist_ok=True)
    for rid, _, files in reversed(chosen):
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
