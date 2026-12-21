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

Nothing found (or the API unreachable) prints nothing and a warning, and
exits 0: the page then shows the committed set alone. GITHUB_TOKEN (read
access to actions) authenticates the API.
"""
import argparse
import io
import json
import os
import re
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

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
    results file or pinned.json at its top level."""
    out = {}
    with zipfile.ZipFile(io.BytesIO(blob)) as z:
        for info in z.infolist():
            n = info.filename
            if info.is_dir() or not (RESULTS_NAME.fullmatch(n) or n == "pinned.json"):
                raise ValueError(f"unexpected member {n!r}")
            out[n] = z.read(info)
    if "pinned.json" not in out:
        raise ValueError("no pinned.json")
    return out


def candidates(repo, get, max_runs=30):
    """The newest completed nightly runs on main whose pinned job succeeded,
    newest first: (run id, artefact id)."""
    q = urllib.parse.urlencode({"branch": "main", "status": "completed", "per_page": str(max_runs)})
    runs = get(f"/repos/{repo}/actions/workflows/{WORKFLOW}/runs?{q}").get("workflow_runs") or []
    for r in sorted(runs, key=lambda r: r.get("created_at") or "", reverse=True):
        rid = r.get("id")
        if r.get("head_branch") != "main" or not isinstance(rid, int):
            continue
        jobs = get(f"/repos/{repo}/actions/runs/{rid}/jobs?per_page=100").get("jobs") or []
        if not any(j.get("name") == JOB and j.get("conclusion") == "success" for j in jobs):
            continue
        arts = get(f"/repos/{repo}/actions/runs/{rid}/artifacts?per_page=100").get("artifacts") or []
        art = [a for a in arts if a.get("name") == f"bench-pinned-{rid}" and not a.get("expired")
               and isinstance(a.get("id"), int)]
        if art:
            yield rid, art[0]["id"]


def fetch(repo, out, get=http_get, log=lambda m: print(m, file=sys.stderr)):
    """Writes the chosen runs' files under OUT; returns the results files'
    paths, the full set's first."""
    chosen = []
    for rid, aid in candidates(repo, get):
        try:
            files = unpack(get(f"/repos/{repo}/actions/artifacts/{aid}/zip", raw=True))
            prov = json.loads(files["pinned.json"])
        except (ValueError, KeyError, zipfile.BadZipFile, urllib.error.URLError) as e:
            log(f"fetch_pinned: run {rid}: skipped ({e})")
            continue
        if not isinstance(prov, dict) or prov.get("set") not in ("index", "full"):
            log(f"fetch_pinned: run {rid}: skipped (pinned.json names no set)")
            continue
        if chosen and prov["set"] != "full":
            continue
        chosen.append((rid, prov["set"], files))
        if prov["set"] == "full":
            break
    paths = []
    for rid, _, files in reversed(chosen):
        d = os.path.join(out, str(rid))
        os.makedirs(d, exist_ok=True)
        for n, data in sorted(files.items()):
            with open(os.path.join(d, n), "wb") as f:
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
    except (urllib.error.URLError, ValueError, OSError) as e:
        print(f"::warning::fetch_pinned: the nightly pinned results could not be read ({e}); "
              "the page shows the committed set only", file=sys.stderr)
        return 0
    for p in paths:
        print(p)
    return 0


if __name__ == "__main__":
    sys.exit(main())
