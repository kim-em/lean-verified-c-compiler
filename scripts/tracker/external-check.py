#!/usr/bin/env python3
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/external-check.py: check one row of
scripts/tracker/externals.toml, an external repository's theorem of one of
this repository's statements, and record the result in
scripts/tracker/externals-results.json (docs/design/EXTERNAL-PROOFS.md).

Usage: python3 -I scripts/tracker/external-check.py NAME [options]

The check, in a fresh scratch directory (under /var/tmp by default):
 1. the row is valid (externalrows.load);
 2. the repository is cloned and its commit checked out (fetched by its
    hash if no branch has it; the row names a commit, never a branch);
 3. it has a lakefile.toml and no lakefile.lean (Lake reads a lakefile.lean
    first, and runs it); its lake-manifest.json keeps its packages in
    .lake/packages and has exactly one package of this repository's URL, a
    git package at a commit Y; Y is an ancestor of this repository's main
    (`--lvcc-ref`, origin/main by default); the repository's lean-toolchain
    is Y's, and this checkout's (whose scripts run in the build: another
    toolchain is this side's trouble); lakefile.toml sets no srcDir,
    buildDir or packagesDir; the row's theorem_file is a regular file of
    the commit;
 4. `lake build +THEOREM_MODULE`, with that toolchain's own lake (resolved
    through elan, whatever overrides the environment has), the artifact
    cache's artifacts restored, and LEAN_NUM_THREADS at most MAX_JOBS, after
    `lake env true` has fetched the dependencies (a failure there is this
    side's trouble); then the dependency's checkout under .lake/packages is
    still exactly Y (HEAD and its tracked files), and the repository's
    tracked files are unchanged;
 5. scripts/ExternalProbe.lean, run in the built environment: no module
    has two .olean files on the search path, the theorem's module is the
    repository's own build's, the theorem's type is exactly the statement
    constant, of the statement's module, imported from the dependency's
    directory, and its axioms are within the standard three;
 6. scripts/StatementDeps.lean (this checkout's) lists the statement's
    dependencies there (the statement elides nothing: externalrows
    refuses a row whose statement does); the record keeps the listing's
    SHA-256, which the page compares with the golden file of its own
    revision (current or stale).

A refusal in 2-6 is recorded as a failed check, with its reason; exit 1. A
check that passes exits 0. A bad row, or trouble on this side (no git or
elan, a clone, fetch or dependency fetch that fails, a timed-out clone,
missing history or ref, a local I/O error, a write that fails), exits 2
and leaves the records as they were. A commit the repository's remote
says it does not have is a refusal. With an override of --lvcc-ref,
--lvcc-url, --lvcc-root, --clone-from or --golden-dir, the registry's
own records file is not written (exit 2): use --no-write or --results.

Running the build runs the external repository's code (Lean elaboration
can do anything a program can). The check is against honest mistakes and
drift (a weaker statement, a `sorry`, an axiom, an unpinned or diverged
lvcc, a statement since changed), not against a hostile repository, whose
build could attack the machine or forge what the check reads: run it only
on repositories you would build anyway. The build's environment is reduced
to the variables of ENV_KEEP (no tokens or keys from the caller's
environment; HOME stays, for elan, so git's own configuration does too).
"""
import argparse
import datetime
import fcntl
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import externalrows  # noqa: E402
import procgroup  # noqa: E402

REPO = externalrows.REPO
LVCC_URL = "https://github.com/kim-em/lean-verified-c-compiler"
PROBE = os.path.join(REPO, "scripts", "ExternalProbe.lean")
STATEMENT_DEPS = os.path.join(REPO, "scripts", "StatementDeps.lean")
PACKAGES_DIR = ".lake/packages"
# The environment of git and of the external build: what git, elan, Lake
# and Lean need, and the Lake artifact cache settings of this host. No
# GIT_* variable (GIT_DIR, GIT_WORK_TREE, ... would redirect the checks)
# and no ELAN_TOOLCHAIN (the toolchain is resolved explicitly).
ENV_KEEP = ("PATH", "HOME", "USER", "LANG", "LC_ALL", "TERM", "TMPDIR", "ELAN_HOME", "LAKE_ARTIFACT_CACHE",
            "LAKE_CACHE_DIR", "XDG_CACHE_HOME")
# The signals that cancel a check: taken in a step's wait, so its process
# group is killed and reaped and the scratch directory removed (as
# collect.py does).
TAKEN = frozenset({signal.SIGTERM, signal.SIGHUP, signal.SIGINT})
# Keys of lakefile.toml that move the sources, the build or the packages
# from the layout the check reads: refused.
LAYOUT_KEYS = ("srcDir", "buildDir", "packagesDir")
# LEAN_NUM_THREADS of the build: at most this.
MAX_JOBS = 8
TIMEOUT = 4 * 3600
# Where run_group spools each step's output: the check's scratch
# directory (never /tmp, RAM on the shared host), and how much of each
# stream is kept (the tail).
SPOOL = None
KEEP = 4 << 20


class Refused(Exception):
    """The external proof does not check: recorded as failed."""


class Trouble(Exception):
    """This side failed (exit 2, nothing recorded)."""


def one_line(text, limit=externalrows.REASON_MAX):
    s = " ".join(str(text).split())
    s = "".join(c if c.isprintable() else "?" for c in s)
    return s if len(s) <= limit else s[:limit - 3] + "..."


def base_env():
    env = {k: os.environ[k] for k in ENV_KEEP if k in os.environ}
    env["GIT_TERMINAL_PROMPT"] = "0"
    return env


def run(cmd, cwd=None, env=None, timeout=None, check=True, timeout_is_trouble=False):
    """(returncode, stdout, stderr) of `cmd`, run in a process group of its
    own that is killed and reaped when it is done (procgroup.run_group)."""
    timeout = TIMEOUT if timeout is None else timeout
    try:
        p = procgroup.run_group(cmd, timeout, cwd=cwd, env=base_env() if env is None else env, input=None,
                                taken=TAKEN, keep=KEEP, tmpdir=SPOOL)
    except OSError as e:
        raise Trouble(f"cannot run {cmd[0]}: {e}") from e
    except subprocess.TimeoutExpired as e:
        msg = f"{' '.join(cmd[:3])} timed out after {timeout} s"
        raise (Trouble(msg) if timeout_is_trouble else Refused(msg)) from e
    out = p.stdout.decode("utf-8", "replace") if p.stdout else ""
    err = p.stderr.decode("utf-8", "replace") if p.stderr else ""
    if check and p.returncode != 0:
        raise Trouble(f"{' '.join(cmd)} failed: {one_line(err or out)}")
    return p.returncode, out, err


def git(*args, cwd, check=True):
    return run(["git", *args], cwd=cwd, check=check, timeout_is_trouble=True)


def has_commit(sha, cwd):
    """Whether the repository at `cwd` has the commit `sha` (Trouble if git
    cannot tell)."""
    rc, out, err = git("rev-parse", "--verify", "--quiet", f"{sha}^{{commit}}", cwd=cwd, check=False)
    if rc == 0:
        return out.strip() == sha
    if rc == 1:
        return False
    raise Trouble(f"git rev-parse in {cwd} failed: {one_line(err)}")


def toolchain_bin(toolchain):
    """The bin directory of the toolchain `toolchain`, as elan installs it."""
    _, out, _ = run(["elan", "run", toolchain, "lean", "--print-prefix"], timeout_is_trouble=True)
    prefix = out.strip()
    b = os.path.join(prefix, "bin")
    for t in ("lake", "lean"):
        if not os.access(os.path.join(b, t), os.X_OK):
            raise Trouble(f"the toolchain {toolchain} has no {t} in {b}")
    return b


def lvcc_package(manifest_path, lvcc_url):
    """(directory name, rev) of the one package of lake-manifest.json at
    this repository's URL; Refused otherwise."""
    try:
        with open(manifest_path, encoding="utf-8") as f:
            man = json.load(f)
    except FileNotFoundError as e:
        raise Refused("no lake-manifest.json") from e
    except (UnicodeDecodeError, ValueError) as e:
        raise Refused(f"lake-manifest.json: {one_line(e)}") from e
    pkgs = man.get("packages") if isinstance(man, dict) else None
    if not isinstance(pkgs, list) or not all(isinstance(p, dict) for p in pkgs):
        raise Refused("lake-manifest.json has no package list")
    pdir = man.get("packagesDir", PACKAGES_DIR)
    if pdir != PACKAGES_DIR:
        raise Refused(f"lake-manifest.json's packagesDir is {pdir!r}; only {PACKAGES_DIR} is accepted")
    urls = {lvcc_url, lvcc_url + ".git"}
    ours = [p for p in pkgs if isinstance(p.get("url"), str) and p["url"] in urls]
    if len(ours) != 1:
        raise Refused(f"lake-manifest.json has {len(ours)} packages of {lvcc_url}, not one")
    p = ours[0]
    name, rev = p.get("name"), p.get("rev")
    if p.get("type") != "git" or not isinstance(rev, str) or not externalrows.COMMIT.fullmatch(rev):
        raise Refused(f"lake-manifest.json's {lvcc_url} is not a git package at a commit")
    # Lake writes a name that is not a plain identifier «quoted», and makes
    # its directory of the name itself.
    if isinstance(name, str) and name.startswith("«") and name.endswith("»"):
        name = name[1:-1]
    if not isinstance(name, str) or not re.fullmatch(r"[A-Za-z0-9_][A-Za-z0-9_.-]*", name) or p.get("subDir"):
        raise Refused(f"lake-manifest.json's {lvcc_url} has an unexpected name or subDir")
    return name, rev


def check(entry, a, rec):
    """Fill the record `rec` as far as the check gets; Refused on a
    refusal, Trouble on trouble of this side."""
    lvcc_root = os.path.abspath(a.lvcc_root)
    work = os.path.join(a.scratch_dir, "repo")
    src = a.clone_from or entry["repo"]
    sha = entry["commit"]
    # 2. The commit.
    clone = ["git", "clone", "--quiet", "--no-checkout"]
    if src.startswith("https://"):
        clone.append("--filter=blob:none")
    rc, _, err = run(clone + ["--", src, work], check=False, timeout_is_trouble=True)
    if rc != 0:
        raise Trouble(f"cannot clone {src}: {one_line(err)}")
    if not has_commit(sha, work):
        rc, _, err = git("fetch", "--quiet", "origin", sha, cwd=work, check=False)
        if rc != 0 and re.search(r"not our ref|couldn't find remote ref|no such remote ref", err):
            raise Refused(f"{sha} is not a commit of {entry['repo']}")
        if rc != 0:
            raise Trouble(f"cannot fetch {sha}: {one_line(err)}")
        if not has_commit(sha, work):
            raise Refused(f"{sha} is not a commit of {entry['repo']}")
    git("-c", "advice.detachedHead=false", "checkout", "--quiet", "--detach", sha, cwd=work)
    _, head, _ = git("rev-parse", "HEAD", cwd=work)
    if head.strip() != sha:
        raise Refused(f"checked out {head.strip()}, not {sha}")
    # 3. The configuration and the pin.
    if os.path.lexists(os.path.join(work, "lakefile.lean")):
        raise Refused("the repository has a lakefile.lean (Lake would read and run it); use lakefile.toml only")
    if not os.path.isfile(os.path.join(work, "lakefile.toml")):
        raise Refused("the repository has no lakefile.toml")
    with open(os.path.join(work, "lakefile.toml"), encoding="utf-8", errors="replace") as f:
        lf = f.read()
    for k in LAYOUT_KEYS:
        if re.search(rf"^\s*{k}\s*=", lf, re.M):
            raise Refused(f"lakefile.toml sets {k}; only the default layout (sources at the root, .lake/build,"
                          " .lake/packages) is accepted")
    if os.path.lexists(os.path.join(work, ".lake")):
        raise Refused("the commit has a .lake directory")
    try:
        with open(os.path.join(work, "lean-toolchain"), encoding="utf-8") as f:
            toolchain = f.read().strip()
    except FileNotFoundError as e:
        raise Refused("no lean-toolchain") from e
    except UnicodeDecodeError as e:
        raise Refused("lean-toolchain is not UTF-8") from e
    if not externalrows.TOOLCHAIN.fullmatch(toolchain):
        raise Refused(f"malformed lean-toolchain {toolchain!r}")
    rec["toolchain"] = toolchain
    pkg, y = lvcc_package(os.path.join(work, "lake-manifest.json"), a.lvcc_url)
    _, shallow, _ = git("rev-parse", "--is-shallow-repository", cwd=lvcc_root)
    if shallow.strip() != "false":
        raise Trouble(f"{lvcc_root} is a shallow clone: its history cannot decide the pin's ancestry")
    rc, ref_sha, err = git("rev-parse", "--verify", "--quiet", f"{a.lvcc_ref}^{{commit}}", cwd=lvcc_root,
                           check=False)
    if rc != 0:
        raise Trouble(f"{lvcc_root} has no commit {a.lvcc_ref}: {one_line(err)}")
    ref_sha = ref_sha.strip()
    if not has_commit(y, lvcc_root):
        raise Refused(f"the pinned lvcc commit {y} is not a commit of lvcc")
    rec["lvcc_commit"] = y
    rc, _, err = git("merge-base", "--is-ancestor", y, ref_sha, cwd=lvcc_root, check=False)
    if rc == 1:
        raise Refused(f"the pinned lvcc commit {y[:12]} is not an ancestor of {a.lvcc_ref}")
    if rc != 0:
        raise Trouble(f"cannot decide whether {y[:12]} is an ancestor of {a.lvcc_ref}: {one_line(err)}")
    _, ytc, _ = git("show", f"{y}:lean-toolchain", cwd=lvcc_root)
    if ytc.strip() != toolchain:
        raise Refused(f"the toolchain {toolchain} is not lvcc {y[:12]}'s ({ytc.strip()})")
    with open(os.path.join(REPO, "lean-toolchain"), encoding="utf-8") as f:
        own = f.read().strip()
    if own != toolchain:
        raise Trouble(f"the pin's toolchain {toolchain} is not this checkout's ({own}), whose probe and listing"
                      " scripts run in the build: check from a checkout of that toolchain")
    _, tree, _ = git("ls-tree", "HEAD", "--", entry["theorem_file"], cwd=work)
    parts = tree.split(None, 3)
    if len(parts) != 4 or parts[0] not in ("100644", "100755") or parts[1] != "blob" \
            or parts[3].rstrip("\n") != entry["theorem_file"]:
        raise Refused(f"theorem_file {entry['theorem_file']} is not a regular file of the commit")
    # 4. The build, with the toolchain's own lake.
    b = toolchain_bin(toolchain)
    env = dict(base_env(), PATH=b + os.pathsep + os.environ.get("PATH", ""), LEAN_NUM_THREADS=str(a.jobs),
               LAKE_RESTORE_ARTIFACTS="true")
    lake, lean = os.path.join(b, "lake"), os.path.join(b, "lean")
    # The dependencies first (`lake env` materializes them): a fetch that
    # fails is this side's trouble, not the proof's.
    rc, out, err = run([lake, "env", "true"], cwd=work, env=env, check=False, timeout_is_trouble=True)
    if rc != 0:
        raise Trouble(f"cannot fetch the repository's dependencies: {one_line(err or out)}")
    rc, out, err = run([lake, "build", "+" + entry["theorem_module"]], cwd=work, env=env, check=False)
    with open(os.path.join(a.scratch_dir, "build.log"), "w", encoding="utf-8") as f:
        f.write(out + err)
    if rc != 0:
        tail = [x for x in (out + err).splitlines() if "error" in x.lower()] or (out + err).splitlines()[-1:]
        raise Refused(f"lake build +{entry['theorem_module']} failed: {one_line(tail[0] if tail else '')}")
    pdir = os.path.join(work, PACKAGES_DIR, pkg)
    if not os.path.isdir(pdir):
        raise Refused(f"the build made no {PACKAGES_DIR}/{pkg}")
    rc, phead, _ = git("rev-parse", "HEAD", cwd=pdir, check=False)
    if rc != 0 or phead.strip() != y:
        raise Refused(f"the dependency's checkout {PACKAGES_DIR}/{pkg} is not at {y[:12]} after the build")
    _, dirty, _ = git("status", "--porcelain", "--untracked-files=no", cwd=pdir)
    if dirty.strip():
        raise Refused(f"the dependency's checkout {PACKAGES_DIR}/{pkg} was modified: {one_line(dirty)}")
    _, dirty, _ = git("status", "--porcelain", "--untracked-files=no", cwd=work)
    if dirty.strip():
        raise Refused(f"the build modified the repository's tracked files: {one_line(dirty)}")
    # 5. The probe.
    pout = os.path.join(a.scratch_dir, "probe.out")
    rc, out, err = run([lake, "env", lean, "--run", PROBE, entry["theorem_module"], entry["theorem"],
                        entry["statement"], entry["statement_module"], pdir, os.path.join(work, ".lake", "build"),
                        pout], cwd=work, env=env, check=False)
    if rc != 0:
        why = [x for x in err.splitlines() if x.startswith("external-probe:")]
        if not why:
            raise Trouble(f"the probe did not run: {one_line(err or out)}")
        raise Refused(one_line(why[0]))
    try:
        with open(pout, encoding="utf-8") as f:
            res = f.read()
    except FileNotFoundError as e:
        raise Trouble("the probe passed but wrote no result") from e
    m = re.fullmatch(r"axioms: (.*)\n", res)
    if not m:
        raise Trouble(f"the probe's result is malformed: {one_line(res)}")
    axs = sorted(x for x in m.group(1).split(",") if x)
    if not set(axs) <= set(externalrows.STANDARD_AXIOMS):
        raise Refused(f"non-standard axioms {axs}")
    rec["axioms"] = axs
    # 6. The statement's listing (it elides nothing).
    elide = os.path.join(a.scratch_dir, "elided.txt")
    open(elide, "w").close()
    outdir = os.path.join(a.scratch_dir, "listing")
    rc, out, err = run([lake, "env", lean, "--run", STATEMENT_DEPS, outdir, entry["statement_module"],
                        f"--elide={elide}", entry["statement"]], cwd=work, env=env, check=False)
    if rc != 0:
        why = [x for x in (err + out).splitlines() if x.startswith("statement-deps:")]
        if not why:
            raise Trouble(f"the listing did not run: {one_line(err or out)}")
        raise Refused(f"the statement's listing failed: {one_line(why[0])}")
    try:
        with open(os.path.join(outdir, entry["statement"] + ".txt"), "rb") as f:
            listing = f.read()
    except FileNotFoundError as e:
        raise Trouble("the listing passed but wrote no file") from e
    rec["statement_listing_sha256"] = externalrows.listing_sha256(listing)
    with open(os.path.join(a.scratch_dir, "listing.txt"), "wb") as f:
        f.write(listing)


def write_record(path, entries, name, rec, reload_rows=None):
    """Merge `rec` into the records at `path`, under a lock of the
    directory (a concurrent check's record is kept), atomically; not if
    the row, reloaded under the lock (`reload_rows`), names other values
    than the record (it changed during the check): ValueError."""
    d = os.path.dirname(os.path.abspath(path))
    dfd = os.open(d, os.O_RDONLY)
    try:
        fcntl.flock(dfd, fcntl.LOCK_EX)
        if reload_rows is not None:
            entries = reload_rows()
            now = next((e for e in entries if e["name"] == name), None)
            if now is None or any(now[k] != rec[k] for k in externalrows.IDENTITY):
                raise ValueError(f"the row {name!r} changed during the check; its record is not written")
        results = externalrows.load_results(path, entries)
        results = dict(results, **{name: rec})
        fd, tmp = tempfile.mkstemp(dir=d, prefix=".externals-results.")
        try:
            with os.fdopen(fd, "w", encoding="utf-8") as f:
                json.dump(results, f, indent=2, sort_keys=True)
                f.write("\n")
            os.replace(tmp, path)
        finally:
            if os.path.exists(tmp):
                os.remove(tmp)
    finally:
        os.close(dfd)


def main(argv=None):
    global TIMEOUT, SPOOL
    ap = argparse.ArgumentParser(prog="external-check.py", allow_abbrev=False,
                                 description="Check one row of externals.toml and record the result.")
    ap.add_argument("name")
    ap.add_argument("--externals", default=externalrows.EXTERNALS)
    ap.add_argument("--programs", default=externalrows.PROGRAMS)
    ap.add_argument("--external-list", default=externalrows.EXTERNAL_LIST)
    ap.add_argument("--statements", default=externalrows.STATEMENTS)
    ap.add_argument("--elided", default=externalrows.ELIDED)
    ap.add_argument("--results", default=externalrows.RESULTS)
    ap.add_argument("--lvcc-root", default=REPO, help="the lvcc clone the pin is checked against")
    ap.add_argument("--lvcc-url", default=LVCC_URL, help="the URL the manifest must pin lvcc by")
    ap.add_argument("--lvcc-ref", default="origin/main", help="the pin must be an ancestor of this ref")
    ap.add_argument("--golden-dir", default=None, help="default: LVCC_ROOT/tests/statement-deps")
    ap.add_argument("--clone-from", default=None, help="clone this instead of the row's repo (same commit)")
    ap.add_argument("--scratch", default="/var/tmp", help="parent of the scratch directory")
    ap.add_argument("--keep", action="store_true", help="keep the scratch directory")
    ap.add_argument("-j", "--jobs", type=int, default=MAX_JOBS,
                    help=f"LEAN_NUM_THREADS of the build, 1 to {MAX_JOBS} (Lake has no -j)")
    ap.add_argument("--timeout", type=int, default=TIMEOUT, help="seconds per step")
    ap.add_argument("--no-write", action="store_true", help="print the record, do not write it")
    a = ap.parse_args(argv)
    if not 1 <= a.jobs <= MAX_JOBS:
        print(f"external-check: -j must be 1 to {MAX_JOBS} (a shared machine)", file=sys.stderr)
        return 2
    if not 0 < a.timeout <= 7 * 24 * 3600:
        print("external-check: --timeout must be 1 to 604800 seconds", file=sys.stderr)
        return 2
    sp = os.path.realpath(a.scratch)
    if sp == "/tmp" or sp.startswith("/tmp/"):
        print("external-check: the scratch directory may not be under /tmp (RAM on the shared host);"
              " use /var/tmp", file=sys.stderr)
        return 2
    if ":" in os.path.abspath(a.scratch):
        print("external-check: the scratch directory's path has a ':', which LEAN_PATH cannot carry",
              file=sys.stderr)
        return 2
    TIMEOUT = a.timeout
    # A record in the registry itself is checked against this repository's
    # main, by its URL, from the row's own repository: the overrides are for
    # dry runs (--no-write) and other results files (the tests).
    overrides = [o for o, v, d in (("--lvcc-ref", a.lvcc_ref, "origin/main"), ("--lvcc-url", a.lvcc_url, LVCC_URL),
                                   ("--lvcc-root", os.path.realpath(a.lvcc_root), os.path.realpath(REPO)),
                                   ("--clone-from", a.clone_from, None), ("--golden-dir", a.golden_dir, None))
                 if v != d]
    if overrides and not a.no_write and os.path.realpath(a.results) == os.path.realpath(externalrows.RESULTS):
        print(f"external-check: {', '.join(overrides)} cannot write the registry's records {a.results};"
              " use --no-write or another --results", file=sys.stderr)
        return 2
    try:
        entries = externalrows.load(a.externals, a.programs, a.external_list, a.statements, elided=a.elided)
        externalrows.load_results(a.results, entries)
    except (OSError, ValueError) as e:
        print(f"external-check: {e}", file=sys.stderr)
        return 2
    entry = next((e for e in entries if e["name"] == a.name), None)
    if entry is None:
        print(f"external-check: {a.externals} has no row {a.name!r}", file=sys.stderr)
        return 2
    rec = {k: entry[k] for k in externalrows.IDENTITY}
    rec.update(lvcc_commit=None, toolchain="",
               checked_at=datetime.datetime.now(datetime.timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
               verdict="proved", reason=None, axioms=[], statement_listing_sha256=None, kernel_rechecked=False)
    rc = 0
    try:
        os.makedirs(a.scratch, exist_ok=True)
        a.scratch_dir = tempfile.mkdtemp(prefix="external-check.", dir=os.path.abspath(a.scratch))
        SPOOL = os.path.join(a.scratch_dir, "spool")
        os.mkdir(SPOOL)
    except OSError as e:
        print(f"external-check: cannot make a scratch directory in {a.scratch}: {e}", file=sys.stderr)
        return 2
    try:
        try:
            check(entry, a, rec)
        except Refused as e:
            rec.update(verdict="failed", reason=one_line(e) or "refused")
            rc = 1
    except (Trouble, OSError) as e:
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
        g = None
        try:
            with open(golden, "rb") as f:
                g = f.read()
        except FileNotFoundError:
            pass
        except OSError as e:
            print(f"external-check: cannot read {golden}: {e}", file=sys.stderr)
            return 2
        st, why = externalrows.status(entry, rec, g)
        # About the file named, as it is on disk: the page decides current
        # from the committed file of its revision.
        print(f"external-check: {a.name}: checks; against {golden} as it is on disk: {st} ({why})")
    else:
        print(f"external-check: {a.name}: failed: {rec['reason']}")
    if a.no_write:
        print(json.dumps(rec, indent=2, sort_keys=True))
    else:
        try:
            write_record(a.results, entries, a.name, rec, reload_rows=lambda: externalrows.load(
                a.externals, a.programs, a.external_list, a.statements, elided=a.elided))
        except (OSError, ValueError) as e:
            print(f"external-check: cannot write {a.results}: {e}", file=sys.stderr)
            return 2
    return rc


def _terminate(signum, _frame):
    """SIGTERM, SIGHUP or SIGINT: unwind as an exit, so that the running
    step's process group is killed and reaped (procgroup.run_group) and
    the scratch directory removed."""
    raise SystemExit(128 + signum)


if __name__ == "__main__":
    for s_ in TAKEN:
        signal.signal(s_, _terminate)
    sys.exit(main())
