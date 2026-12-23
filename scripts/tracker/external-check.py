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
    first, and runs it), and no .lake; its lake-manifest.json keeps its
    packages in .lake/packages and has exactly one package of this
    repository's URL, a git package at a commit Y; Y is an ancestor of this
    repository's main (`--lvcc-ref`; by default origin/main, which means
    the canonical repository's main read with `git ls-remote`; decided in
    this clone, which may be behind, so a pin not found there is trouble);
    it pins lvcc with lvcc's lakefile.toml, and each of lvcc's own
    dependencies as lvcc's manifest at Y does; the repository's
    lean-toolchain is Y's (a refusal otherwise), and this checkout's (whose
    scripts run in the build: another toolchain is this side's trouble);
    lakefile.toml, parsed, sets no srcDir, buildDir, packagesDir or
    leanLibDir anywhere, nor enableArtifactCache, nor restoreAllArtifacts =
    false; the commit has no
    git submodules; the row's theorem_file is a regular file of the
    commit, and the source Lake resolves for the theorem's module;
 4. `lake build +THEOREM_MODULE`, with that toolchain's own lake (resolved
    through elan, whatever overrides the environment has), the artifact
    cache's artifacts restored, and LEAN_NUM_THREADS at most MAX_JOBS, after
    `lake env true` has fetched the dependencies (a failure there is this
    side's trouble), its outcome no verdict; then, the checkout reset to
    the commit and cleaned, the verdict's build, of the repository's own
    modules afresh (its build directory removed, the artifact cache off: a
    cached artifact can be another commit's; a failure with no source
    error, or with a host error, is this side's trouble); then the
    repository is still at the commit, with its tracked files unchanged,
    and the dependency's checkout under .lake/packages is still exactly Y
    (HEAD and its tracked files), and again after step 6;
 5. scripts/ExternalProbe.lean, given the artifacts Lake resolved for the
    theorem's module and its imports, transitively, private imports
    included, as the build resolved them (`lake query +M:setup`), constants
    only: the theorem's module
    is the repository's own build's, the theorem's type is exactly the
    statement constant, of the statement's module, from the dependency's
    directory, the kernel accepts again every declaration the theorem
    depends on outside lvcc and the toolchain, and its axioms are within
    the standard three;
 6. scripts/StatementDeps.lean (this checkout's) lists the statement's
    dependencies, from the same artifacts but the repository's own build's
    (linked into one search-path directory; the statement elides
    nothing: externalrows refuses a row whose statement does); the record
    keeps the listing's SHA-256, which the page compares with the
    committed golden file of its own revision (current or stale).

A refusal in 2-6 is recorded as a failed check, with its reason; exit 1. A
check that passes exits 0. A bad row, or trouble on this side (no git or
elan, a clone, fetch or dependency fetch that fails, any step that times
out or is killed, missing history or ref, a local I/O error, a write that
fails), exits 2 and leaves the records as they were. A commit the
repository's remote says it does not have is a refusal. The registry's
own records file is written only by a check of the registry's own rows
and lists against this repository's main: with another --externals,
--programs, --external-list, --statements or --elided, or an override of
--lvcc-ref, --lvcc-url, --lvcc-root, --clone-from or --golden-dir, it is
not (exit 2): use --no-write or --results.

Running the build runs the external repository's code (Lean elaboration
can do anything a program can). The check is against honest mistakes and
drift (a weaker statement, a `sorry`, an axiom, an unpinned or diverged
lvcc, a statement since changed), not against a hostile repository, whose
build could attack the machine or forge what the check reads: run it only
on repositories you would build anyway. The build's environment is reduced
to the variables of ENV_KEEP (no tokens or keys from the caller's
environment), with a HOME of the check's own and no global or system git
configuration (elan's home and Lake's cache stay the caller's).
"""
import argparse
import datetime
import fcntl
import json
import os
import re
import shutil
import signal
import stat
import subprocess
import sys
import tempfile
try:
    import tomllib
except ImportError:  # Python < 3.11: the checker refuses to run (main)
    tomllib = None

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
LAYOUT_KEYS = ("srcDir", "buildDir", "packagesDir", "leanLibDir")
# LEAN_NUM_THREADS of the build: at most this.
MAX_JOBS = 8
TIMEOUT = 4 * 3600
# Where run_group spools each step's output: the check's scratch
# directory (never /tmp, RAM on the shared host), and how much of each
# stream is kept (the tail).
SPOOL = None
KEEP = 4 << 20
# TMPDIR and HOME of every step: under the check's scratch directory too.
CHILD_TMP = None
CHILD_HOME = None
# Modules per `lake query` (the command line's length).
QUERY_BATCH = 400
# A build failure is the proof's (a refusal, recorded) only if Lake
# reports a deterministic source error: a Lean diagnostic at a position of
# a .lean file (the header's parser's too), Lake's own refusal of an
# import, or an import cycle. Anything else (a Lean killed by a signal, a
# full disk, a stale file handle, ...) reaches no verdict: trouble, which
# leaves the records as they were.
SOURCE_ERROR = re.compile(r"^error: (?:\./)?\S+\.lean:\d+:\d+: |^error: .*could not disambiguate the module"
                          r"|^error: \S+\.lean: (?:module imports itself|bad import )|^error: .*build cycle detected",
                          re.M)
# ... unless a host error shows too: no verdict. An elaboration-time I/O
# error has a source position as well, and Lean formats every one with
# its errno, `(error code: N)`, which cannot tell the commit's (a missing
# committed file) from the host's (a missing executable, EACCES, ESTALE,
# ...), so each is the host's; so is a Lean child that Lake reports
# killed by a signal (exit code 128 + N), while another job's error shows,
# an end of file and a helper process that failed (the host's helper).
HOST_ERRORS = re.compile(r"No space left on device|Read-only file system|Disk quota exceeded|Too many open files"
                         r"|Cannot allocate memory|Input/output error|Stale file handle"
                         r"|Resource temporarily unavailable|\(error code: \d+[,)]"
                         r"|exited with code (?:129|1[3-9]\d|2[0-5]\d)\b"
                         r"|(?:process|external command) '[^']*' exited with code"
                         r"|\.lean:\d+:\d+: end of file$", re.I | re.M)


def classify_failure(what, log):
    """The exception for a Lake step `what` that failed with output `log`:
    Trouble if a host error shows or no source error does, else Refused
    with the first source error's line."""
    host = HOST_ERRORS.search(log)
    if host:
        return Trouble(f"{what} failed on this side: {host.group(0)}")
    src = SOURCE_ERROR.search(log)
    if not src:
        tail = [x for x in log.splitlines() if "error" in x.lower()] or log.splitlines()[-1:]
        return Trouble(f"{what} failed with no source error: {one_line(tail[0] if tail else '')}")
    return Refused(f"{what} failed: {one_line(log[src.start():].split(chr(10), 1)[0])}")


def manifest_packages(man):
    """{name: identity} of a lake-manifest.json (its text, or parsed),
    names unquoted, each identity what Lake builds the package from: its
    type, URL, revision, subDir and configFile. ValueError if it is not
    one, or names a package twice."""
    if isinstance(man, str):
        man = json.loads(man)
    pkgs = man.get("packages") if isinstance(man, dict) else None
    if not isinstance(pkgs, list) or not all(isinstance(p, dict) for p in pkgs):
        raise ValueError("no package list")
    out = {}
    for p in pkgs:
        name = p.get("name")
        if not isinstance(name, str):
            raise ValueError(f"a package name {name!r} is not a string")
        if name.startswith("«") and name.endswith("»"):
            name = name[1:-1]
        if name in out:
            raise ValueError(f"the package {name} is named twice")
        # Lake's default configFile is "lakefile" (.lean, else .toml).
        out[name] = (p.get("type"), p.get("url"), p.get("rev"), p.get("subDir"), p.get("configFile", "lakefile"))
    return out


def substituted(lvcc_deps, ours):
    """The packages of lvcc's own manifest (`lvcc_deps`, manifest_packages
    of lvcc's at the pin) that the repository's manifest (`ours`) pins at
    another revision or URL, or not at all: (name, why) pairs. Lake lets a
    workspace's own requirement supersede an inherited one, and the probe
    takes what lvcc's modules import as lvcc's."""
    bad = []
    for name, ident in sorted(lvcc_deps.items()):
        got = ours.get(name)
        if got is None:
            bad.append((name, "not in the repository's manifest"))
        elif got != ident:
            bad.append((name, f"as {got!r}, not as lvcc's {ident!r}"))
    return bad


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
    if CHILD_HOME is not None:
        # No git configuration of the host's (neither ~/.gitconfig nor
        # /etc/gitconfig): a HOME of the check's own, elan's and Lake's
        # cache where the caller's HOME has them.
        home = os.environ.get("HOME") or os.path.expanduser("~")
        env.setdefault("ELAN_HOME", os.path.join(home, ".elan"))
        if "LAKE_CACHE_DIR" not in env:
            env["LAKE_CACHE_DIR"] = os.path.join(env.get("XDG_CACHE_HOME") or os.path.join(home, ".cache"), "lake")
        env.pop("XDG_CACHE_HOME", None)
        # No system attributes or template either (an empty template
        # directory, for the clone and Lake's dependency clones).
        env.update(HOME=CHILD_HOME, GIT_CONFIG_GLOBAL=os.devnull, GIT_CONFIG_NOSYSTEM="1", GIT_ATTR_NOSYSTEM="1",
                   GIT_TEMPLATE_DIR=os.path.join(os.path.dirname(CHILD_HOME), "git-template"))
    # A checkout's bytes are the commit's, whatever the host's git
    # configuration converts, and its status sees every file (Lake's
    # clones of the dependencies too).
    conf = (("core.autocrlf", "false"), ("core.eol", "lf"), ("core.ignoreStat", "false"))
    env["GIT_CONFIG_COUNT"] = str(len(conf))
    for i, (k, v) in enumerate(conf):
        env[f"GIT_CONFIG_KEY_{i}"], env[f"GIT_CONFIG_VALUE_{i}"] = k, v
    if CHILD_TMP is not None:
        env["TMPDIR"] = CHILD_TMP
    return env


def run(cmd, cwd=None, env=None, timeout=None, check=True, keep=KEEP):
    """(returncode, stdout, stderr) of `cmd`, run in a process group of its
    own that is killed and reaped when it is done (procgroup.run_group),
    with the last `keep` bytes of each stream (None: all, for output that
    is read as data). A step that times out or is ended by a signal
    reaches no verdict: Trouble."""
    timeout = TIMEOUT if timeout is None else timeout
    try:
        p = procgroup.run_group(cmd, timeout, cwd=cwd, env=base_env() if env is None else env, input=None,
                                taken=TAKEN, keep=keep, tmpdir=SPOOL)
    except OSError as e:
        raise Trouble(f"cannot run {cmd[0]}: {e}") from e
    except subprocess.TimeoutExpired as e:
        raise Trouble(f"{' '.join(cmd[:3])} timed out after {timeout} s") from e
    if p.returncode < 0:
        raise Trouble(f"{' '.join(cmd[:3])} was ended by signal {-p.returncode}")
    out = p.stdout.decode("utf-8", "replace") if p.stdout else ""
    err = p.stderr.decode("utf-8", "replace") if p.stderr else ""
    if check and p.returncode != 0:
        raise Trouble(f"{' '.join(cmd)} failed: {one_line(err or out)}")
    return p.returncode, out, err


def git(*args, cwd, check=True):
    return run(["git", *args], cwd=cwd, check=check)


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
    _, out, _ = run(["elan", "run", toolchain, "lean", "--print-prefix"])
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
    if p.get("configFile") != "lakefile.toml":
        raise Refused(f"lake-manifest.json's {lvcc_url} names the configuration {p.get('configFile')!r}, not lvcc's"
                      " lakefile.toml")
    return name, rev, man


def layout_key(conf):
    """The first key of LAYOUT_KEYS the parsed lakefile.toml `conf` sets,
    at any depth (the package's, a library's, ...); None if none."""
    if isinstance(conf, dict):
        for k, v in conf.items():
            if k in LAYOUT_KEYS:
                return k
            found = layout_key(v)
            if found:
                return found
    elif isinstance(conf, list):
        for v in conf:
            found = layout_key(v)
            if found:
                return found
    return None


def lake_query(lake, work, env, targets):
    """The parsed JSON results of `lake query --json TARGET...`, in order,
    in batches of QUERY_BATCH; Trouble if Lake fails (the build passed)."""
    out_ = []
    for i in range(0, len(targets), QUERY_BATCH):
        batch = targets[i:i + QUERY_BATCH]
        rc, out, err = run([lake, "query", "--json", *batch], cwd=work, env=env, check=False, keep=None)
        lines = out.splitlines()
        if rc != 0 or len(lines) != len(batch):
            raise Trouble(f"lake query {batch[0]} ... failed: {one_line(err or out)}")
        for t, line in zip(batch, lines):
            try:
                out_.append(json.loads(line))
            except ValueError as e:
                raise Trouble(f"lake query {t} printed {one_line(line)}") from e
    return out_


def import_arts(lake, mod, work, env):
    """Module name -> the artifacts the build resolved for importing it, for
    each module `mod` imports, transitively, as `mod`'s own setup has them
    (`+M:setup`: a module not of the module system imports at the private
    level, so its setup has every module's full data, private imports
    included), and `mod`'s own (`+M:importAllArts`). No name is resolved
    again (an explicit target may resolve to another module than an
    import does). A theorem module of the module system, whose setup is at
    a lower level, is refused (no statement uses the module system)."""
    [setup] = lake_query(lake, work, env, [f"+{mod}:setup"])
    if not isinstance(setup, dict) or not isinstance(setup.get("importArts"), dict):
        raise Trouble(f"lake query +{mod}:setup printed no importArts")
    if setup.get("isModule") is not False:
        raise Refused(f"{mod} is a module of the module system, which the check does not support")
    arts = dict(setup["importArts"])
    [arts[mod]] = lake_query(lake, work, env, [f"+{mod}:importAllArts"])
    return arts


def artifact_farm(arts, own, farm, toolchain_lib):
    """A search-path directory `farm` of links to the artifacts of `arts`
    (import_arts) at their modules' paths, but those inside `own` (the
    repository's own build) and those of a root the toolchain has (a
    `Lean/` here would hide the toolchain's Lean from the reader's own
    imports): the dependencies' modules as Lake resolved them, one
    directory, for a reader that takes a search path."""
    for m, parts in arts.items():
        if not (isinstance(parts, list) and parts and isinstance(parts[0], list) and parts[0]
                and isinstance(parts[0][0], str) and parts[0][0].endswith(".olean")):
            raise Trouble(f"Lake gave {m} no .olean")
        if os.path.realpath(parts[0][0]).startswith(own + os.sep):
            continue
        root = m.split(".")[0]
        if os.path.exists(os.path.join(toolchain_lib, root)) or os.path.exists(os.path.join(toolchain_lib,
                                                                                            root + ".olean")):
            continue
        base = os.path.join(farm, *m.split("."))
        os.makedirs(os.path.dirname(base), exist_ok=True)
        seen = set()
        for f in (f for group in parts for f in group):
            suf = artifact_suffix(f, m)
            if suf in seen:
                raise Trouble(f"Lake gave {m} two .{suf} artifacts")
            seen.add(suf)
            os.symlink(os.path.realpath(f), base + "." + suf)


# The artifact files of a module, by their suffix after its base name.
ARTIFACT_SUFFIXES = ("olean", "olean.server", "olean.private", "ir.sig", "ir")


def artifact_suffix(f, m):
    """The kind of the artifact file `f` of module `m`: the longest of
    ARTIFACT_SUFFIXES its name ends with (`X.olean.private`, or a cache's
    `HASH.olean.private`: `olean.private`; Trouble if none), so a link is
    named by what the file is, not by its place in Lake's list (whose
    optional parts may be missing)."""
    for suf in sorted(ARTIFACT_SUFFIXES, key=len, reverse=True):
        if isinstance(f, str) and os.path.basename(f).endswith("." + suf):
            return suf
    raise Trouble(f"Lake gave {m} an artifact {f!r} of no known kind")


def _kind(path):
    """os.stat's file type of `path`, None if it does not exist; an I/O
    error is Trouble (not taken for absence)."""
    try:
        return stat.S_IFMT(os.stat(path).st_mode)
    except FileNotFoundError:
        return None
    except OSError as e:
        raise Trouble(f"cannot stat {path}: {e}") from e


def is_dir(path):
    return _kind(path) == stat.S_IFDIR


def is_file(path):
    return _kind(path) == stat.S_IFREG


def effective_url(url, cwd):
    """The URL git fetches `url` from (after insteadOf rewriting)."""
    _, out, _ = git("ls-remote", "--get-url", url, cwd=cwd)
    return out.strip()


def check_checkouts(work, sha, pdir, pkg, y, deps=()):
    """The repository is still at `sha` with its tracked files unchanged,
    and the dependency's checkout `pdir` exactly `y`, and each of lvcc's
    own dependencies `deps` ((dir, name, rev)) at its rev: Refused
    otherwise (Trouble if git cannot tell)."""
    for d, n, r in deps:
        rc, h, err = git("rev-parse", "HEAD", cwd=d, check=False) if is_dir(d) else (1, "", "no checkout")
        if rc != 0:
            raise Trouble(f"cannot read the checkout of lvcc's dependency {n}: {one_line(err)}")
        if h.strip() != r:
            raise Refused(f"lvcc's dependency {n} is at {h.strip()[:12]}, not lvcc's {str(r)[:12]}")
        _, top, _ = git("rev-parse", "--show-toplevel", cwd=d)
        if os.path.realpath(top.strip()) != os.path.realpath(d):
            raise Trouble(f"the checkout of lvcc's dependency {n} is not a repository of its own")
        _, dirty, _ = git("status", "--porcelain", "--untracked-files=no", cwd=d)
        if dirty.strip():
            raise Refused(f"lvcc's dependency {n}'s checkout was modified: {one_line(dirty)}")
    _, head, _ = git("rev-parse", "HEAD", cwd=work)
    if head.strip() != sha:
        raise Refused(f"the build moved the repository from {sha[:12]} to {head.strip()[:12]}")
    _, dirty, _ = git("status", "--porcelain", "--untracked-files=no", cwd=work)
    if dirty.strip():
        raise Refused(f"the build modified the repository's tracked files: {one_line(dirty)}")
    if not is_dir(pdir):
        raise Refused(f"the build made no {PACKAGES_DIR}/{pkg}")
    rc, phead, err = git("rev-parse", "HEAD", cwd=pdir, check=False)
    if rc != 0:
        raise Trouble(f"cannot read the dependency's checkout {PACKAGES_DIR}/{pkg}: {one_line(err)}")
    if phead.strip() != y:
        raise Refused(f"the dependency's checkout {PACKAGES_DIR}/{pkg} is not at {y[:12]} after the build")
    _, dirty, _ = git("status", "--porcelain", "--untracked-files=no", cwd=pdir)
    if dirty.strip():
        raise Refused(f"the dependency's checkout {PACKAGES_DIR}/{pkg} was modified: {one_line(dirty)}")


def check(entry, a, rec):
    """Fill the record `rec` as far as the check gets; Refused on a
    refusal, Trouble on trouble of this side."""
    lvcc_root = os.path.abspath(a.lvcc_root)
    work = os.path.join(a.scratch_dir, "repo")
    src = a.clone_from or entry["repo"]
    sha = entry["commit"]
    # 2. The commit.
    if not a.clone_from and effective_url(src, a.scratch_dir) != src:
        raise Trouble(f"git rewrites {src} to another URL here (url.*.insteadOf): the record would name a"
                      " repository that did not supply the proof")
    clone = ["git", "clone", "--quiet", "--no-checkout"]
    if src.startswith("https://"):
        clone.append("--filter=blob:none")
    rc, _, err = run(clone + ["--", src, work], check=False)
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
    if not is_file(os.path.join(work, "lakefile.toml")):
        raise Refused("the repository has no lakefile.toml")
    try:
        with open(os.path.join(work, "lakefile.toml"), "rb") as f:
            lf = tomllib.load(f)
    except (UnicodeDecodeError, tomllib.TOMLDecodeError) as e:
        raise Refused(f"lakefile.toml does not parse: {one_line(e)}") from e
    k = layout_key(lf)
    if k:
        raise Refused(f"lakefile.toml sets {k}; only the default layout (sources at the root, .lake/build,"
                      " .lake/packages) is accepted")
    if "enableArtifactCache" in lf or "enableArtifactCache?" in lf:
        raise Refused("lakefile.toml sets enableArtifactCache; the check sets the artifact cache itself")
    if lf.get("restoreAllArtifacts") is False or lf.get("restoreAllArtifacts?") is False:
        raise Refused("lakefile.toml sets restoreAllArtifacts = false; the check reads the repository's"
                      " artifacts from its own .lake/build")
    _, gitlinks, _ = run(["git", "ls-tree", "-r", "HEAD"], cwd=work, keep=None)
    if any(line.startswith("160000 ") for line in gitlinks.splitlines()):
        raise Refused("the commit has git submodules, which the check does not fetch")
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
    pkg, y, our_man = lvcc_package(os.path.join(work, "lake-manifest.json"), a.lvcc_url)
    _, shallow, _ = git("rev-parse", "--is-shallow-repository", cwd=lvcc_root)
    if shallow.strip() != "false":
        raise Trouble(f"{lvcc_root} is a shallow clone: its history cannot decide the pin's ancestry")
    if a.lvcc_ref == "origin/main":
        # The registry's comparison: the canonical repository's main as it
        # is now (`git ls-remote`, from its URL, not a fork's or a stale
        # remote-tracking ref), which this clone must have (else fetch).
        if effective_url(LVCC_URL, lvcc_root) != LVCC_URL:
            raise Trouble(f"git rewrites {LVCC_URL} to another URL here (url.*.insteadOf)")
        rc, out, err = git("ls-remote", LVCC_URL, "refs/heads/main", cwd=lvcc_root, check=False)
        heads = [ln.split()[0] for ln in out.splitlines() if ln.endswith("\trefs/heads/main")]
        if rc != 0 or len(heads) != 1 or not externalrows.COMMIT.fullmatch(heads[0]):
            raise Trouble(f"cannot read {LVCC_URL}'s main: {one_line(err or out)}")
        ref_sha = heads[0]
        if not has_commit(ref_sha, lvcc_root):
            raise Trouble(f"{lvcc_root} does not have {LVCC_URL}'s main {ref_sha[:12]} (fetch, and check again)")
    else:
        rc, ref_sha, err = git("rev-parse", "--verify", "--quiet", f"{a.lvcc_ref}^{{commit}}", cwd=lvcc_root,
                               check=False)
        if rc != 0:
            raise Trouble(f"{lvcc_root} has no commit {a.lvcc_ref}: {one_line(err)}")
        ref_sha = ref_sha.strip()
    # Whether the pin is on main is decided from this clone, which may be
    # behind: a pin it does not have, or not on its ref, is no verdict
    # (trouble), only a reason to fetch and check again.
    if not has_commit(y, lvcc_root):
        raise Trouble(f"the pinned lvcc commit {y} is not a commit of {lvcc_root} (fetch, and check again)")
    rec["lvcc_commit"] = y
    rc, _, err = git("merge-base", "--is-ancestor", y, ref_sha, cwd=lvcc_root, check=False)
    if rc == 1:
        raise Trouble(f"the pinned lvcc commit {y[:12]} is not an ancestor of {a.lvcc_ref} in {lvcc_root}"
                      " (fetch, and check again; a pin never merged stays unchecked)")
    if rc != 0:
        raise Trouble(f"cannot decide whether {y[:12]} is an ancestor of {a.lvcc_ref}: {one_line(err)}")
    # lvcc's own dependencies at the pin, as its manifest pins them: the
    # repository's manifest must pin each the same (a superseded one would
    # be taken as lvcc's by the probe).
    _, ytree, _ = git("ls-tree", y, "--", "lake-manifest.json", cwd=lvcc_root)
    if ytree.strip():
        _, ymani, _ = git("show", f"{y}:lake-manifest.json", cwd=lvcc_root)
        try:
            lvcc_deps = manifest_packages(ymani)
            ours = manifest_packages(our_man)
        except ValueError as e:
            raise Refused(f"a manifest does not parse: {one_line(e)}") from e
        bad = substituted(lvcc_deps, ours)
        if bad:
            raise Refused(f"the manifest pins lvcc's dependency {bad[0][0]} {bad[0][1]}")
    else:
        lvcc_deps = {}
    # Only pinned Git checkouts: a path package (in place, or copied under
    # .lake/packages) is the checked commit's or the first build's, with
    # its own configuration, and outside the clean between the builds.
    try:
        all_pins = sorted(manifest_packages(our_man).items())
    except ValueError as e:
        raise Refused(f"the manifest does not parse: {one_line(e)}") from e
    local = [(n, i[0]) for n, i in all_pins if i[0] != "git"]
    if local:
        raise Refused(f"the manifest's package {local[0][0]} is of type {local[0][1]!r}; only Git packages are checked")
    # A tag or branch could move under the same commit of the repository.
    loose = [n for n, i in all_pins if not (isinstance(i[2], str) and externalrows.COMMIT.fullmatch(i[2]))]
    if loose:
        raise Refused(f"the manifest's package {loose[0]} is not pinned at a commit id")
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
    rc, out, err = run([lake, "env", "true"], cwd=work, env=env, check=False)
    if rc != 0:
        raise Trouble(f"cannot fetch the repository's dependencies: {one_line(err or out)}")
    mod = entry["theorem_module"]
    # The source Lake builds the module from is the row's file.
    rc, out, err = run([lake, "query", "--json", f"+{mod}:lean"], cwd=work, env=env, check=False)
    if rc != 0 and re.search(r"^error: unknown module", err + out, re.M):
        raise Refused(f"Lake has no module {mod}: {one_line(err or out)}")
    if rc != 0:
        raise classify_failure(f"lake query +{mod}:lean", out + err)
    try:
        srcf = json.loads(out)
    except ValueError as e:
        raise Trouble(f"lake query +{mod}:lean printed {one_line(out)}") from e
    if not isinstance(srcf, str) or os.path.realpath(os.path.join(work, srcf)) \
            != os.path.realpath(os.path.join(work, entry["theorem_file"])):
        raise Refused(f"Lake builds {mod} from {one_line(srcf)}, not from theorem_file {entry['theorem_file']}")
    # First with the artifact cache, which restores the dependencies'
    # artifacts into their build directories, whatever its outcome (a
    # cached module of the repository's can be another commit's: Lake
    # traces only a module's source and imports, not a file its
    # elaboration read). Then the checkout is the commit's again (no file
    # of the first build left, but the dependencies' checkouts under
    # .lake/packages), and the verdict's build, with a TMPDIR and HOME of its own,
    # elaborates the
    # repository's own modules afresh, with no build directory and no
    # cache, the dependencies' up to date. The whole output (the
    # classification reads all of it).
    fresh = dict(env, LAKE_ARTIFACT_CACHE="false")
    _, out, err = run([lake, "build", "+" + mod], cwd=work, env=env, check=False, keep=None)
    with open(os.path.join(a.scratch_dir, "build1.log"), "w", encoding="utf-8") as f:
        f.write(out + err)
    git("reset", "--quiet", "--hard", sha, cwd=work)
    git("clean", "-ffdxq", "-e", "/.lake/packages/", cwd=work)
    # ... and each dependency's checkout its pinned commit's again, but its
    # build directory.
    try:
        pins = manifest_packages(our_man)
    except ValueError as e:
        raise Refused(f"the manifest does not parse: {one_line(e)}") from e
    for name, ident in sorted(pins.items()):
        d = os.path.join(work, PACKAGES_DIR, name)
        if ident[0] == "git" and is_dir(d):
            git("reset", "--quiet", "--hard", ident[2], cwd=d)
            git("clean", "-ffdxq", "-e", "/.lake/build/", cwd=d)
    shutil.rmtree(os.path.join(work, ".lake", "build"), ignore_errors=True)
    if os.path.lexists(os.path.join(work, ".lake", "build")):
        raise Trouble("cannot remove the repository's first build")
    fresh["TMPDIR"] = os.path.join(a.scratch_dir, "tmp-fresh")
    fresh["HOME"] = os.path.join(a.scratch_dir, "home-fresh")
    os.mkdir(fresh["TMPDIR"])
    os.mkdir(fresh["HOME"])
    rc, out, err = run([lake, "build", "+" + mod], cwd=work, env=fresh, check=False, keep=None)
    with open(os.path.join(a.scratch_dir, "build2.log"), "w", encoding="utf-8") as f:
        f.write(out + err)
    if rc != 0:
        raise classify_failure(f"lake build +{mod}", out + err)
    env = fresh
    pdir = os.path.join(work, PACKAGES_DIR, pkg)
    deps = [(os.path.join(work, PACKAGES_DIR, n), n, ident[2]) for n, ident in sorted(lvcc_deps.items())]
    check_checkouts(work, sha, pdir, pkg, y, deps)
    # 5. The probe, given the artifacts Lake resolved.
    amap = import_arts(lake, mod, work, env)
    arts = os.path.join(a.scratch_dir, "arts.json")
    with open(arts, "w", encoding="utf-8") as f:
        json.dump(amap, f)
    pout = os.path.join(a.scratch_dir, "probe.out")
    rc, out, err = run([lean, "--run", PROBE, mod, entry["theorem"], entry["statement"], entry["statement_module"],
                        pdir, os.path.join(work, ".lake", "build"), arts, pout, ":".join(d for d, _, _ in deps)],
                       cwd=work, env=env, check=False)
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
    # 6. The statement's listing (it elides nothing), from the
    # dependencies' artifacts as Lake resolved them, on one search-path
    # directory of links to them (a search path resolves a root, not a
    # module: modules of one root may lie in several packages), without
    # the repository's own build's.
    farm = os.path.join(a.scratch_dir, "deps-lib")
    artifact_farm(amap, os.path.realpath(os.path.join(work, ".lake", "build")), farm,
                  os.path.join(os.path.dirname(b), "lib", "lean"))
    lpath = farm
    elide = os.path.join(a.scratch_dir, "elided.txt")
    open(elide, "w").close()
    outdir = os.path.join(a.scratch_dir, "listing")
    rc, out, err = run([lean, "--run", STATEMENT_DEPS, outdir, entry["statement_module"], f"--elide={elide}",
                        entry["statement"]], cwd=work, env=dict(env, LEAN_PATH=lpath), check=False)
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
    # Nothing since the build changed either checkout.
    check_checkouts(work, sha, pdir, pkg, y, deps)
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
    global TIMEOUT, SPOOL, CHILD_TMP, CHILD_HOME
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
    rp = os.path.realpath
    overrides = [o for o, v, d in (("--lvcc-ref", a.lvcc_ref, "origin/main"), ("--lvcc-url", a.lvcc_url, LVCC_URL),
                                   ("--lvcc-root", rp(a.lvcc_root), rp(REPO)),
                                   ("--clone-from", a.clone_from, None), ("--golden-dir", a.golden_dir, None),
                                   ("--externals", rp(a.externals), rp(externalrows.EXTERNALS)),
                                   ("--programs", rp(a.programs), rp(externalrows.PROGRAMS)),
                                   ("--external-list", rp(a.external_list), rp(externalrows.EXTERNAL_LIST)),
                                   ("--statements", rp(a.statements), rp(externalrows.STATEMENTS)),
                                   ("--elided", rp(a.elided), rp(externalrows.ELIDED)))
                 if v != d]
    if overrides and not a.no_write and os.path.realpath(a.results) == os.path.realpath(externalrows.RESULTS):
        print(f"external-check: {', '.join(overrides)} cannot write the registry's records {a.results};"
              " use --no-write or another --results", file=sys.stderr)
        return 2
    if tomllib is None:
        print("external-check: needs Python 3.11 or later (tomllib)", file=sys.stderr)
        return 2
    try:
        entries = externalrows.load(a.externals, a.programs, a.external_list, a.statements, elided=a.elided)
        if not a.no_write:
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
    except OSError as e:
        print(f"external-check: cannot make a scratch directory in {a.scratch}: {e}", file=sys.stderr)
        return 2
    try:
        try:
            SPOOL = os.path.join(a.scratch_dir, "spool")
            CHILD_TMP = os.path.join(a.scratch_dir, "tmp")
            CHILD_HOME = os.path.join(a.scratch_dir, "home")
            os.mkdir(SPOOL)
            os.mkdir(CHILD_TMP)
            os.mkdir(CHILD_HOME)
            os.mkdir(os.path.join(a.scratch_dir, "git-template"))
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
