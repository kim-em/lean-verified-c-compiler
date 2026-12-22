#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/external-check.py: check one row of
scripts/tracker/externals.toml, an external repository's theorem of one of
this repository's statements, and record the result in
scripts/tracker/externals-results.json (docs/design/EXTERNAL-PROOFS.md).

Usage: external-check.py NAME [options]

The check, in a fresh scratch directory (under /var/tmp by default):
 1. the row is valid (externalrows.load);
 2. the repository is cloned and its commit checked out (the row names a
    commit, never a branch);
 3. it has a lakefile.toml and no lakefile.lean (Lake reads a lakefile.lean
    first, and runs it); its lake-manifest.json has exactly one package of
    this repository's URL, a git package at a commit Y; Y is an ancestor of
    this repository's main (`--lvcc-ref`, origin/main by default), and the
    repository's lean-toolchain is Y's; the row's theorem_file is a file;
 4. `lake build THEOREM_MODULE`, then the dependency's checkout under
    .lake/packages is still exactly Y (HEAD and its tracked files);
 5. scripts/ExternalProbe.lean, run in the built environment: the theorem's
    type is exactly the statement constant, of the statement's module,
    imported from the dependency's directory, and its axioms are the
    standard ones;
 6. scripts/StatementDeps.lean (this checkout's), run there with this
    checkout's elision file, lists the statement's dependencies; the record
    keeps the listing's SHA-256, which the page compares with the golden
    file of its own revision (current or stale).

A refusal in 2-6 is recorded as a failed check, with its reason; exit 1. A
proved check exits 0. A bad row, or a problem of this side (no git, a
clone that fails, no write), exits 2 and records nothing.

Running the build runs the external repository's code (Lean elaboration
can do anything a program can). The check is against honest mistakes and
drift (a weaker statement, a `sorry`, an axiom, an unpinned or diverged
lvcc, a statement since changed), not against a repository that attacks
the machine checking it or forges build outputs: run it only on
repositories you would build anyway. The build's environment is reduced
to what Lake and elan need (ENV_KEEP), so no credentials of the caller's
environment reach it.
"""
import argparse
import datetime
import json
import os
import re
import shutil
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import externalrows  # noqa: E402

REPO = externalrows.REPO
LVCC_URL = "https://github.com/kim-em/lean-verified-c-compiler"
PROBE = os.path.join(REPO, "scripts", "ExternalProbe.lean")
STATEMENT_DEPS = os.path.join(REPO, "scripts", "StatementDeps.lean")
# The environment of the external build: what git, elan, Lake and Lean
# need, and the Lake artifact cache settings of this host.
ENV_KEEP = ("PATH", "HOME", "USER", "LANG", "LC_ALL", "TERM", "TMPDIR", "ELAN_HOME", "ELAN_TOOLCHAIN",
            "LAKE_ARTIFACT_CACHE", "LAKE_CACHE_DIR", "LAKE_RESTORE_ARTIFACTS", "LEAN_NUM_THREADS",
            "XDG_CACHE_HOME", "GIT_CONFIG_NOSYSTEM")


# LEAN_NUM_THREADS of the build: at most this (the coordinator's ruling).
MAX_JOBS = 8


class Refused(Exception):
    """The external proof does not check: recorded as failed."""


class Trouble(Exception):
    """This side failed (exit 2, nothing recorded)."""


def one_line(text, limit=externalrows.REASON_MAX):
    s = " ".join(str(text).split())
    s = "".join(c if c.isprintable() else "?" for c in s)
    return s if len(s) <= limit else s[:limit - 3] + "..."


def run(cmd, cwd=None, env=None, timeout=600, check=True):
    """(returncode, stdout, stderr) of `cmd`, text."""
    try:
        p = subprocess.run(cmd, cwd=cwd, env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True,
                           timeout=timeout)
    except FileNotFoundError as e:
        raise Trouble(f"cannot run {cmd[0]}: {e}") from e
    except subprocess.TimeoutExpired as e:
        raise Refused(f"{' '.join(cmd[:3])} timed out after {timeout} s") from e
    if check and p.returncode != 0:
        raise Trouble(f"{' '.join(cmd)} failed: {one_line(p.stderr or p.stdout)}")
    return p.returncode, p.stdout, p.stderr


def git(*args, cwd, check=True, timeout=600):
    return run(["git", *args], cwd=cwd, timeout=timeout, check=check)


def build_env():
    env = {k: os.environ[k] for k in ENV_KEEP if k in os.environ}
    env["GIT_TERMINAL_PROMPT"] = "0"
    return env


def lvcc_package(manifest_path, lvcc_url):
    """(name, rev) of the one package of lake-manifest.json at this
    repository's URL; Refused otherwise."""
    try:
        with open(manifest_path, encoding="utf-8") as f:
            man = json.load(f)
    except FileNotFoundError as e:
        raise Refused("no lake-manifest.json") from e
    except (OSError, UnicodeDecodeError, json.JSONDecodeError) as e:
        raise Refused(f"lake-manifest.json: {one_line(e)}") from e
    pkgs = man.get("packages") if isinstance(man, dict) else None
    if not isinstance(pkgs, list):
        raise Refused("lake-manifest.json has no package list")
    urls = {lvcc_url, lvcc_url + ".git"}
    ours = [p for p in pkgs if isinstance(p, dict) and p.get("url") in urls]
    if len(ours) != 1:
        raise Refused(f"lake-manifest.json has {len(ours)} packages of {lvcc_url}, not one")
    p = ours[0]
    name, rev = p.get("name"), p.get("rev")
    if p.get("type") != "git" or not isinstance(rev, str) or not externalrows.COMMIT.fullmatch(rev):
        raise Refused(f"lake-manifest.json's {lvcc_url} is not a git package at a commit")
    if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9_«»-]+", name) or p.get("subDir"):
        raise Refused(f"lake-manifest.json's {lvcc_url} has an unexpected name or subDir")
    return name, rev


def check(entry, a, rec):
    """Fill the record `rec` as far as the check gets; Refused on a
    refusal."""
    lvcc_root = os.path.abspath(a.lvcc_root)
    work = os.path.join(a.scratch_dir, "repo")
    src = a.clone_from or entry["repo"]
    # 2. The commit.
    clone = ["git", "clone", "--quiet", "--no-checkout"]
    if src.startswith("https://"):
        clone.append("--filter=blob:none")
    rc, _, err = run(clone + ["--", src, work], env=build_env(), timeout=a.timeout, check=False)
    if rc != 0:
        raise Trouble(f"cannot clone {src}: {one_line(err)}")
    rc, out, _ = git("cat-file", "-t", entry["commit"], cwd=work, check=False)
    if rc != 0 or out.strip() != "commit":
        raise Refused(f"{entry['commit']} is not a commit of {entry['repo']}")
    git("-c", "advice.detachedHead=false", "checkout", "--quiet", "--detach", entry["commit"], cwd=work)
    _, head, _ = git("rev-parse", "HEAD", cwd=work)
    if head.strip() != entry["commit"]:
        raise Refused(f"checked out {head.strip()}, not {entry['commit']}")
    # 3. The configuration and the pin.
    if os.path.lexists(os.path.join(work, "lakefile.lean")):
        raise Refused("the repository has a lakefile.lean (Lake would read and run it); use lakefile.toml only")
    if not os.path.isfile(os.path.join(work, "lakefile.toml")):
        raise Refused("the repository has no lakefile.toml")
    if os.path.lexists(os.path.join(work, ".lake")):
        raise Refused("the commit has a .lake directory")
    try:
        with open(os.path.join(work, "lean-toolchain"), encoding="utf-8") as f:
            toolchain = f.read().strip()
    except (OSError, UnicodeDecodeError) as e:
        raise Refused("no readable lean-toolchain") from e
    if not externalrows.TOOLCHAIN.fullmatch(toolchain):
        raise Refused(f"malformed lean-toolchain {toolchain!r}")
    rec["toolchain"] = toolchain
    pkg, y = lvcc_package(os.path.join(work, "lake-manifest.json"), a.lvcc_url)
    rc, out, _ = git("cat-file", "-t", y, cwd=lvcc_root, check=False)
    if rc != 0 or out.strip() != "commit":
        raise Refused(f"the pinned lvcc commit {y} is not a commit of lvcc")
    rec["lvcc_commit"] = y
    rc, _, _ = git("merge-base", "--is-ancestor", y, a.lvcc_ref, cwd=lvcc_root, check=False)
    if rc != 0:
        raise Refused(f"the pinned lvcc commit {y[:12]} is not an ancestor of {a.lvcc_ref}")
    _, ytc, _ = git("show", f"{y}:lean-toolchain", cwd=lvcc_root)
    if ytc.strip() != toolchain:
        raise Refused(f"the toolchain {toolchain} is not lvcc {y[:12]}'s ({ytc.strip()})")
    tf = os.path.join(work, entry["theorem_file"])
    if os.path.islink(tf) or not os.path.isfile(tf):
        raise Refused(f"theorem_file {entry['theorem_file']} is not a file of the commit")
    # 4. The build.
    env = dict(build_env(), LEAN_NUM_THREADS=str(a.jobs))
    rc, out, err = run(["lake", "build", entry["theorem_module"]], cwd=work, env=env,
                       timeout=a.timeout, check=False)
    with open(os.path.join(a.scratch_dir, "build.log"), "w", encoding="utf-8") as f:
        f.write(out + err)
    if rc != 0:
        tail = [x for x in (out + err).splitlines() if "error" in x.lower()] or (out + err).splitlines()[-1:]
        raise Refused(f"lake build {entry['theorem_module']} failed: {one_line(tail[0] if tail else '')}")
    pdir = os.path.join(work, ".lake", "packages", pkg)
    rc, phead, _ = git("rev-parse", "HEAD", cwd=pdir, check=False)
    if rc != 0 or phead.strip() != y:
        raise Refused(f"the dependency's checkout .lake/packages/{pkg} is not at {y[:12]} after the build")
    _, dirty, _ = git("status", "--porcelain", "--untracked-files=no", cwd=pdir)
    if dirty.strip():
        raise Refused(f"the dependency's checkout .lake/packages/{pkg} was modified: {one_line(dirty)}")
    # 5. The probe.
    rc, out, err = run(["lake", "env", "lean", "--run", PROBE, entry["theorem_module"], entry["theorem"],
                        entry["statement"], entry["statement_module"], pdir], cwd=work, env=env,
                       timeout=a.timeout, check=False)
    if rc != 0:
        why = [x for x in err.splitlines() if x.startswith("external-probe:")] or [err or out]
        raise Refused(one_line(why[0]))
    m = re.search(r"^axioms: (.*)$", out, re.M)
    if not m:
        raise Refused("the probe printed no axioms line")
    axs = sorted(x for x in m.group(1).split(",") if x)
    if not set(axs) <= set(externalrows.STANDARD_AXIOMS):
        raise Refused(f"non-standard axioms {axs}")
    rec["axioms"] = axs
    # 6. The statement's listing.
    elide = os.path.join(lvcc_root, "tests", "statement-deps", "elided.txt")
    if not os.path.isfile(elide):
        elide = os.path.join(a.scratch_dir, "elided.txt")
        open(elide, "w").close()
    outdir = os.path.join(a.scratch_dir, "listing")
    rc, out, err = run(["lake", "env", "lean", "--run", STATEMENT_DEPS, outdir, entry["statement_module"],
                        f"--elide={elide}", entry["statement"]], cwd=work, env=env, timeout=a.timeout, check=False)
    if rc != 0:
        raise Refused(f"the statement's listing failed: {one_line(err or out)}")
    with open(os.path.join(outdir, entry["statement"] + ".txt"), "rb") as f:
        listing = f.read()
    rec["statement_listing_sha256"] = externalrows.listing_sha256(listing)
    with open(os.path.join(a.scratch_dir, "listing.txt"), "wb") as f:
        f.write(listing)


def write_results(path, results):
    d = os.path.dirname(os.path.abspath(path))
    fd, tmp = tempfile.mkstemp(dir=d, prefix=".externals-results.")
    with os.fdopen(fd, "w", encoding="utf-8") as f:
        json.dump(results, f, indent=2, sort_keys=True)
        f.write("\n")
    os.replace(tmp, path)


def main(argv=None):
    ap = argparse.ArgumentParser(prog="external-check.py", allow_abbrev=False,
                                 description="Check one row of externals.toml and record the result.")
    ap.add_argument("name")
    ap.add_argument("--externals", default=externalrows.EXTERNALS)
    ap.add_argument("--programs", default=externalrows.PROGRAMS)
    ap.add_argument("--external-list", default=externalrows.EXTERNAL_LIST)
    ap.add_argument("--statements", default=externalrows.STATEMENTS)
    ap.add_argument("--results", default=externalrows.RESULTS)
    ap.add_argument("--lvcc-root", default=REPO, help="the lvcc clone the pin is checked against")
    ap.add_argument("--lvcc-url", default=LVCC_URL, help="the URL the manifest must pin lvcc by")
    ap.add_argument("--lvcc-ref", default="origin/main", help="the pin must be an ancestor of this ref")
    ap.add_argument("--golden-dir", default=None, help="default: LVCC_ROOT/tests/statement-deps")
    ap.add_argument("--clone-from", default=None, help="clone this instead of the row's repo (same commit)")
    ap.add_argument("--scratch", default="/var/tmp", help="parent of the scratch directory")
    ap.add_argument("--keep", action="store_true", help="keep the scratch directory")
    ap.add_argument("-j", "--jobs", type=int, default=8, help=f"LEAN_NUM_THREADS of the build, 1 to {MAX_JOBS} (Lake has no -j)")
    ap.add_argument("--timeout", type=int, default=4 * 3600, help="seconds per step")
    ap.add_argument("--no-write", action="store_true", help="print the record, do not write it")
    a = ap.parse_args(argv)
    if not 1 <= a.jobs <= MAX_JOBS:
        print(f"external-check: -j must be 1 to {MAX_JOBS} (a shared machine)", file=sys.stderr)
        return 2
    try:
        entries = externalrows.load(a.externals, a.programs, a.external_list, a.statements)
        results = externalrows.load_results(a.results, entries)
    except (OSError, ValueError) as e:
        print(f"external-check: {e}", file=sys.stderr)
        return 2
    entry = next((e for e in entries if e["name"] == a.name), None)
    if entry is None:
        print(f"external-check: {a.externals} has no row {a.name!r}", file=sys.stderr)
        return 2
    rec = {"repo": entry["repo"], "commit": entry["commit"], "theorem": entry["theorem"],
           "statement": entry["statement"], "lvcc_commit": None, "toolchain": "",
           "checked_at": datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
           "verdict": "proved", "reason": None, "axioms": [], "statement_listing_sha256": None,
           "kernel_rechecked": False}
    os.makedirs(a.scratch, exist_ok=True)
    a.scratch_dir = tempfile.mkdtemp(prefix="external-check.", dir=a.scratch)
    rc = 0
    try:
        try:
            check(entry, a, rec)
        except Refused as e:
            rec.update(verdict="failed", reason=one_line(e) or "refused")
            rc = 1
    except Trouble as e:
        print(f"external-check: {e}", file=sys.stderr)
        return 2
    finally:
        if a.keep:
            print(f"external-check: scratch kept in {a.scratch_dir}", file=sys.stderr)
        else:
            shutil.rmtree(a.scratch_dir, ignore_errors=True)
    externalrows.check_record(f"{a.name} (new record)", rec)
    if rc == 0:
        golden = externalrows.golden_path(entry["statement"], a.golden_dir
                                          or os.path.join(a.lvcc_root, "tests", "statement-deps"))
        try:
            with open(golden, "rb") as f:
                g = f.read()
        except OSError:
            g = None
        st, why = externalrows.status(entry, rec, g)
        print(f"external-check: {a.name}: checks; {st} at this checkout ({why})")
    else:
        print(f"external-check: {a.name}: failed: {rec['reason']}")
    if a.no_write:
        print(json.dumps(rec, indent=2, sort_keys=True))
    else:
        try:
            write_results(a.results, dict(results, **{a.name: rec}))
        except OSError as e:
            print(f"external-check: cannot write {a.results}: {e}", file=sys.stderr)
            return 2
    return rc


if __name__ == "__main__":
    sys.exit(main())
