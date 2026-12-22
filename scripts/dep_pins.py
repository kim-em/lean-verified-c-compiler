#!/usr/bin/env python3
"""dep_pins.py: check that the dependency checkouts are the pinned ones.

Threat model: accidental staleness only, meaning a checkout left at an old
revision, an uncommitted edit, or a wrong remote. Nobody is crafting a
hostile .lake/packages or git config.

Usage: python3 -I scripts/dep_pins.py [--strict] [--root DIR]      (Python 3.8 or later)
       python3 -I scripts/dep_pins.py --selftest

Run it after `lake build`: Lake moves each checkout of the dependency
graph to its pin when it loads the workspace (a manifest entry no package
requires any more is not checked out: run lake update). For each package
of DIR/lake-manifest.json (DIR defaults to .), in the manifest's
packagesDir (which Lake writes there; this check needs it):
1. the package directory exists;
2. `git rev-parse --verify HEAD` there is the manifest's rev;
3. origin's configured URL (before any insteadOf rewrite) is the
   manifest's url;
4. `git status --porcelain` is empty, ignoring the package's .lake/build;
   no index entry is marked assume-unchanged or skip-worktree and the
   checkout is not sparse (either would hide a file's state from status);
   and each tracked regular file's bytes, as they are (`git hash-object
   --no-filters`), are its blob at HEAD (status compares them after git's
   conversions, such as core.autocrlf, which can make changed bytes read
   as clean);
5. each requirement of the package's own configuration (the manifest's
   configFile) is a package of the manifest. Skipped, with a note, when
   that configuration is Lean or Python is older than 3.11 (tomllib).
Git runs without replacement objects (GIT_NO_REPLACE_OBJECTS), so each
commit and tree is the original one, and a checkout or the workspace's
repository with replacement refs (refs/replace/) fails: Lake and git's
other users would see the replacement. Executable bits are compared
whatever the checkout's core.fileMode says.
With --strict (the merge gate's check, tests/run.sh --gate --check-env),
also: no ignored file in a checkout but its .lake/, and the packages
directory and each checkout a real directory, not a symbolic link.
And the workspace has no Lake package overrides file
(DIR/.lake/package-overrides.json): Lake gives its entries precedence
over lake-manifest.json, so it would build another checkout than the one
checked here.

Its inputs are this repository's lake-manifest.json as Lake writes it
here, and it runs with a plain git environment: a manifest shape this
repository does not use (a subDir, or a configFile that is not a .toml or
.lean file name) is refused as unreadable rather than modelled.

It reports one line per problem. It does not decide whether a build used
stale outputs: only a clean build settles that (README).

Exit status: 0 when every check that applies passes (skips are noted), 1
when one fails, 2 for a usage error or a lake-manifest.json that cannot
be read.
"""
import contextlib
import hashlib
import io
import json
import os
import re
import socket
import stat
import subprocess
import sys
import tempfile
import zlib

try:
    import tomllib
except ImportError:  # Python < 3.11: check 5 is skipped
    tomllib = None

# Inherited variables that would make git read another repository (from a
# git hook, say), another configuration file, or pathspecs another way.
# Settings a parent git passes on (GIT_CONFIG_PARAMETERS, GIT_CONFIG_COUNT
# and GIT_CONFIG_KEY_n/VALUE_n) are dropped too; GIT_CONFIG_GLOBAL and
# GIT_CONFIG_NOSYSTEM are kept (the selftest isolates git with them).
DROPPED = ("GIT_CONFIG", "GIT_CONFIG_PARAMETERS", "GIT_CONFIG_COUNT", "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE", "GIT_OBJECT_DIRECTORY", "GIT_COMMON_DIR",
           "GIT_LITERAL_PATHSPECS", "GIT_GLOB_PATHSPECS", "GIT_NOGLOB_PATHSPECS", "GIT_ICASE_PATHSPECS")


def git(path, *args):
    """(status, stdout, stderr) of git run in the checkout at path, with
    only the record terminator removed from stdout (paths keep their
    bytes, as surrogate escapes)."""
    env = {k: v for k, v in os.environ.items() if k not in DROPPED and not re.match(r"GIT_CONFIG_(KEY|VALUE)_", k)}
    env["GIT_NO_REPLACE_OBJECTS"] = "1"
    env["GIT_NO_LAZY_FETCH"] = "1"  # a missing object is reported, not fetched (git 2.45 or later; see partial_clone)
    try:
        r = subprocess.run(["git", "-C", path, *args], capture_output=True, env=env)
    except (OSError, ValueError) as e:  # no git to run, or a path git cannot take (a NUL)
        return 127, "", str(e)
    out = os.fsdecode(r.stdout)
    return r.returncode, out[:-1] if out.endswith("\n") else out, os.fsdecode(r.stderr).strip()


def redact(url):
    """URL with any user information (where a token could be) hidden."""
    return re.sub(r"^([A-Za-z][A-Za-z0-9+.-]*://)[^/@]*@", r"\1***@", url)


def one_line(text):
    """TEXT on one line (a problem or note may quote git's messages)."""
    return text.replace("\r", "\\r").replace("\n", "\\n")


def plain(name):
    """A Lean name as Lake spells its directory: without «» quotes."""
    return name.replace("«", "").replace("»", "")


class Unreadable(Exception):
    pass


def load(root):
    """The manifest's packages and packages directory."""
    try:
        with open(os.path.join(root, "lake-manifest.json"), encoding="utf-8") as f:
            m = json.load(f)
        pkgs = m["packages"]
        if not isinstance(pkgs, list) or not all(isinstance(p, dict) and isinstance(p.get("name"), str) for p in pkgs):
            raise ValueError("packages is not a list of entries with names")
        # Lake writes it; without it Lake would take lakefile.toml's.
        pkgs_dir = m.get("packagesDir")
        if not isinstance(pkgs_dir, str) or pkgs_dir == "":
            raise ValueError(f"packagesDir {pkgs_dir!r} is not a directory name (this check needs the one Lake writes)")
        for p in pkgs:
            for k in ("rev", "url"):
                if not isinstance(p.get(k), str):
                    raise ValueError(f"{p['name']}: {k} is missing or not a string")
            if p.get("subDir") is not None:
                raise ValueError(f"{p['name']}: a subDir is not supported (this repository's manifest uses none)")
            if not isinstance(p.get("configFile"), str) or os.path.splitext(p["configFile"])[1] not in (".toml", ".lean"):
                raise ValueError(f"{p['name']}: configFile is not a .toml or .lean file name")
    except (OSError, ValueError, KeyError, TypeError) as e:
        raise Unreadable(f"cannot read lake-manifest.json: {e}")
    return pkgs, pkgs_dir


def requirements(d, cfg):
    """The names the configuration CFG of the package at D requires:
    (names, None) when read, (None, note) when skipped, and (None, problem)
    with a problem string starting "!" when it cannot be read."""
    if not os.path.isfile(os.path.join(d, cfg)):
        return None, f"!its configuration {cfg} does not exist"
    if cfg.endswith(".lean"):
        return None, f"its configuration {cfg} is Lean"
    if tomllib is None:
        return None, f"reading its configuration {cfg} needs Python 3.11 (tomllib)"
    try:
        with open(os.path.join(d, cfg), "rb") as f:
            conf = tomllib.load(f)
    except (OSError, ValueError) as e:
        return None, f"!its configuration {cfg} cannot be read ({e})"
    reqs = conf.get("require", [])
    if not isinstance(reqs, list) or not all(isinstance(r, dict) and isinstance(r.get("name"), str) for r in reqs):
        return None, f"!its configuration {cfg} gives require as something other than tables with string names"
    return [r["name"] for r in reqs], None


def hidden_state(d, strict=False):
    """What git status cannot see in the checkout at D: marked index
    entries, a sparse checkout, and tracked files whose bytes are not
    their blobs at HEAD; with STRICT, also HEAD's commit, trees and blobs
    not readable whole from the local object store. Problem strings
    (none: none found). Without STRICT, entries under .lake/build are
    left out here as from the ordinary status (Lake's outputs)."""
    out = []

    def outputs(path):
        return not strict and (path == ".lake/build" or path.startswith(".lake/build/"))
    rc, flags, err = git(d, "ls-files", "-v", "-z")
    if rc != 0:
        return [f"git ls-files failed in the checkout ({err})"]
    marked = [e[2:] for e in flags.split("\0") if e and (e[0].islower() or e[0] == "S") and not outputs(e[2:])]
    if marked:
        out.append(f"an index entry is marked assume-unchanged or skip-worktree (first: {marked[0]!r}): git status cannot see its changes")
    rc, sparse, err = git(d, "config", "--bool", "core.sparseCheckout")
    if rc not in (0, 1):
        out.append(f"git config failed in the checkout ({err})")
    elif sparse == "true":
        out.append("the checkout is sparse (core.sparseCheckout): git status cannot see the files it omits")
    rc, tree, err = git(d, "ls-tree", "-r", "-t", "-z", "--full-tree", "HEAD")
    if rc != 0:
        return out + [f"git ls-tree failed in the checkout ({err})"]
    blobs, paths, every = [], [], []
    for e in tree.split("\0"):
        meta, _, path = e.partition("\t")
        f = meta.split(" ")
        if len(f) == 3 and f[1] in ("blob", "tree"):
            every.append((f[1], f[2]))
        if len(f) == 3 and f[0] in ("100644", "100755") and f[1] == "blob" and not outputs(path):
            if "\n" in path or path.endswith("\r"):
                return out + [f"a tracked path holds a newline or ends in a carriage return ({path!r}): its bytes cannot be compared"]
            blobs.append(f[2])
            paths.append(path)
    if paths:
        env = {k: v for k, v in os.environ.items() if k not in DROPPED and not re.match(r"GIT_CONFIG_(KEY|VALUE)_", k)}
        env["GIT_NO_REPLACE_OBJECTS"] = "1"
        try:
            r = subprocess.run(["git", "-C", d, "hash-object", "--no-filters", "--stdin-paths"], capture_output=True, env=env,
                               input=os.fsencode("\n".join("./" + p for p in paths) + "\n"))
        except (OSError, ValueError) as e:
            return out + [f"git hash-object could not run ({e})"]
        got = os.fsdecode(r.stdout).split()
        if r.returncode != 0 or len(got) != len(blobs):
            out.append(f"git hash-object failed in the checkout ({os.fsdecode(r.stderr).strip()})")
        else:
            diff = [pth for pth, a, b in zip(paths, got, blobs) if a != b]
            if diff:
                out.append(f"a tracked file's bytes are not its blob at HEAD (first: {diff[0]!r}), though git status may call it clean")
    # (strict) HEAD's commit, its tree, every tree below and every blob,
    # read whole from the object store without fetching, and hashed: git
    # does not check a loose object's bytes against its name, so a damaged
    # tree could select other intact blobs, and readers of the pinned
    # objects (scripts/mutation_check.py) need them intact.
    if strict:
        rc, fmt, err = git(d, "rev-parse", "--show-object-format")
        if rc != 0 or fmt not in ("sha1", "sha256"):
            return out + [f"git rev-parse --show-object-format failed in the checkout ({err or fmt})"]
        rc, c, err = git(d, "rev-parse", "--verify", "HEAD^{commit}")
        rc2, root, err2 = git(d, "rev-parse", "--verify", "HEAD^{tree}")
        if rc or rc2:
            return out + [f"git rev-parse failed in the checkout ({err or err2})"]
        every = [("commit", c), ("tree", root)] + every
        objs = [o for _, o in every]
        env = {k: v for k, v in os.environ.items() if k not in DROPPED and not re.match(r"GIT_CONFIG_(KEY|VALUE)_", k)}
        env.update(GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1")
        try:
            r = subprocess.run(["git", "-C", d, "cat-file", "--batch"], capture_output=True, env=env,
                               input=("\n".join(objs) + "\n").encode())
        except (OSError, ValueError) as e:
            return out + [f"git cat-file could not run ({e})"]
        bad, pos, data = None, 0, r.stdout
        for kind, oid in every:
            nl = data.find(b"\n", pos)
            head = data[pos:nl].decode("ascii", "replace").split() if nl >= 0 else []
            if len(head) != 3 or head[0] != oid or head[1] != kind or not head[2].isdigit():
                bad = oid
                break
            n = int(head[2])
            body = data[nl + 1:nl + 1 + n]
            if len(body) != n or data[nl + 1 + n:nl + 2 + n] != b"\n" or \
                    hashlib.new(fmt, kind.encode() + b" %d\0" % n + body).hexdigest() != oid or \
                    (kind == "commit" and not body.startswith(b"tree " + root.encode() + b"\n")):
                bad = oid
                break
            pos = nl + 2 + n
        if bad is not None or pos != len(data):
            out.append(f"an object of HEAD (its commit, a tree or a blob) cannot be read whole from the checkout's object store "
                       f"(first: {bad}; {os.fsdecode(r.stderr).strip()}): git's readers of the pinned objects cannot read it")
        elif r.returncode != 0:
            out.append(f"git cat-file failed in the checkout ({os.fsdecode(r.stderr).strip()})")
    return out


def partial_clone(d):
    """A problem string if the checkout at D is a partial clone (an
    extensions.partialClone, or a remote.*.promisor true) and git is
    older than 2.45, which does not honour GIT_NO_LAZY_FETCH and may
    fetch a missing object from the promisor rather than report it;
    else None. Lake's checkouts are partial clones."""
    rc, ext, err = git(d, "config", "--get", "extensions.partialclone")
    if rc not in (0, 1):
        return f"git config failed in the checkout ({err})"
    on = rc == 0 and bool(ext)
    rc, keys, err = git(d, "config", "--name-only", "--get-regexp", r"^remote\..*\.promisor$")
    if rc not in (0, 1):
        return f"git config failed in the checkout ({err})"
    for k in (keys.splitlines() if rc == 0 else []):
        # Every value, not the last: git registers the promisor on any true
        # (a later false does not undo it).
        rc, v, err = git(d, "config", "--bool", "--get-all", k)
        if rc not in (0, 1):
            return f"git config failed in the checkout ({err})"
        on = on or "true" in v.splitlines()
    if on and not no_lazy_fetch(d):
        return "the checkout is a partial clone and git is older than 2.45: it may fetch the pinned objects rather than read them"
    return None


def no_lazy_fetch(d):
    """Git honours GIT_NO_LAZY_FETCH (2.45 or later)."""
    rc, v, _ = git(d, "version")
    m = re.match(r"git version (\d+)\.(\d+)", v)
    return rc == 0 and m is not None and (int(m.group(1)), int(m.group(2))) >= (2, 45)


def special_entries(d):
    """The first entry under the checkout D (not .git or .lake) that is
    neither a regular file, a directory nor a symbolic link (a FIFO,
    socket or device, which status does not report and a reader can
    block on), or None. A directory that cannot be listed is reported too
    (as '<name> (unreadable)')."""
    def stop(e):
        raise e
    try:
        for top, dirs, files in os.walk(d, onerror=stop):
            if top == d:
                dirs[:] = [x for x in dirs if x not in (".git", ".lake")]
            for n in files + dirs:
                p = os.path.join(top, n)
                try:
                    m = os.lstat(p).st_mode
                except OSError:
                    return f"{os.path.relpath(p, d)} (unreadable)"
                if not (stat.S_ISREG(m) or stat.S_ISDIR(m) or stat.S_ISLNK(m)):
                    return os.path.relpath(p, d)
    except OSError as e:
        return f"{os.path.relpath(e.filename or d, d)} (unreadable)"
    return None


def replace_refs(d):
    """A problem string if the repository at D has replacement refs, else None."""
    rc, refs, err = git(d, "for-each-ref", "--format=%(refname)", "refs/replace/")
    if rc != 0:
        return f"git for-each-ref failed ({err})"
    if refs:
        return (f"the repository has replacement refs (first: {refs.splitlines()[0]!r}): git's other users see "
                "the replacement, not the commit checked here")
    return None


def check(root, strict=False):
    """(problems, notes) for the workspace ROOT."""
    pkgs, pkgs_dir = load(root)
    known = {plain(p["name"]) for p in pkgs}
    problems, notes = [], []
    ov = os.path.join(".lake", "package-overrides.json")
    if os.path.lexists(os.path.join(root, ov)):
        problems.append(f"{ov} exists: Lake takes its package entries over lake-manifest.json's, so the checkouts checked "
                        "here need not be the ones Lake builds (remove it)")
    if os.path.isdir(os.path.join(root, ".git")) or os.path.isfile(os.path.join(root, ".git")):
        why = replace_refs(root)
        if why:
            problems.append(f"the workspace: {why}")
    if strict:
        # The packages directory inside the workspace (the store the gate's
        # freshness check inspects, of this worktree alone): relative, no ..
        # component, and its physical path under the workspace's.
        # (A link on the way is reported below, by name.)
        if os.path.isabs(pkgs_dir) or ".." in pkgs_dir.split("/"):
            problems.append(f"{pkgs_dir}: the packages directory is not inside the workspace (--strict: the dependency "
                            "checkouts must be this worktree's own)")
            return problems, notes
        cur = root
        for part in pkgs_dir.split("/"):
            cur = os.path.join(cur, part)
            if os.path.islink(cur):
                problems.append(f"{pkgs_dir}: {os.path.relpath(cur, root)} is a symbolic link (--strict: a real directory)")
                return problems, notes  # not followed into the store it names
        if not os.path.realpath(os.path.join(root, pkgs_dir)).startswith(os.path.realpath(root) + os.sep):
            problems.append(f"{pkgs_dir}: the packages directory is not inside the workspace (--strict: the dependency "
                            "checkouts must be this worktree's own)")
            return problems, notes
        # The store itself a real directory, whatever the manifest lists
        # (an empty one included).
        if not os.path.isdir(os.path.join(root, pkgs_dir)):
            what = "does not exist" if not os.path.lexists(os.path.join(root, pkgs_dir)) else "is not a directory"
            problems.append(f"{pkgs_dir}: the packages directory {what} (--strict)")
            return problems, notes
    rebuild = ("(save any local work first, then run lake build: moving the checkout to the pin, it stops at a conflicting "
               "tracked edit, and its git clean -xf can delete untracked and ignored files)")
    for p in pkgs:
        name = plain(p["name"])
        rel = os.path.join(pkgs_dir, name)
        d = os.path.join(root, rel)
        if not os.path.lexists(d):
            problems.append(f"{name}: {rel} does not exist (run lake build; if it stays absent, lake update)")
            continue
        if not os.path.isdir(d):
            problems.append(f"{name}: {rel} is not a directory")
            continue
        if strict and os.path.islink(d):
            problems.append(f"{name}: {rel} is a symbolic link (--strict: a real directory)")
            continue
        rc, top, err = git(d, "rev-parse", "--show-toplevel")
        if rc != 0:
            problems.append(f"{name}: git cannot read {rel}: {err}")
            continue
        if os.path.realpath(top) != os.path.realpath(d):
            problems.append(f"{name}: {rel} is not a git checkout of its own (git finds {top!r})")
            continue
        if strict:  # before any command that reads its objects
            why = partial_clone(d)
            if why:
                problems.append(f"{name}: {why}")
                continue
        rc, head, err = git(d, "rev-parse", "--verify", "--end-of-options", "HEAD")
        head_rc = rc
        if rc != 0:
            problems.append(f"{name}: the checkout has no HEAD commit ({err})")
        elif head != p.get("rev"):
            problems.append(f"{name}: the checkout is at {head}, lake-manifest.json pins {p.get('rev')} {rebuild}")
        # As configured, before any url.*.insteadOf rewrite: the first of
        # several, which git fetches from.
        rc, urls, err = git(d, "config", "--null", "--get-all", "remote.origin.url")
        urls = urls.split("\0")[:-1]
        if rc != 0 or not urls:
            problems.append(f"{name}: the checkout has no origin remote" + (f" ({err})" if err else ""))
        elif urls[0] != p["url"]:
            problems.append(f"{name}: the checkout's origin is configured as {redact(urls[0])}, lake-manifest.json's url is {redact(p['url'])}")
        if strict:
            # The whole checkout (.lake/build too), NUL-delimited records (a
            # path is never quoted); only an ignored entry under its own
            # .lake/ (Lake's outputs) is allowed: an untracked or tracked one
            # there still counts.
            rc, status, err = git(d, "-c", "core.fileMode=true", "status", "--porcelain=v1", "-z", "--untracked-files=all",
                                  "--ignored", "--", ".")
        else:
            rc, status, err = git(d, "-c", "core.fileMode=true", "status", "--porcelain", "--untracked-files=all",
                                  "--", ".", ":(exclude).lake/build")
        if rc == 0 and strict and err:  # a warning (a directory it could not open): the listing is partial
            rc = 1
        if rc == 0 and strict:
            status = "\n".join(repr(x)[1:-1] for x in status.split("\0") if x and not (x.startswith("!! ") and x[3:].startswith(".lake/")))
            sp = special_entries(d)
            if sp is not None:
                problems.append(f"{name}: {sp!r} is not a regular file, directory or link (--strict)")
        if rc != 0:
            problems.append(f"{name}: git status failed in the checkout ({err})")
        elif status:
            problems.append(f"{name}: the checkout has local changes or untracked files (first: {status.splitlines()[0]!r}); "
                            "save any work, then remove the directory and run lake build")
        elif head_rc == 0:  # clean by status, at a commit: what status cannot see
            problems.extend(f"{name}: {x}" for x in hidden_state(d, strict))
            why = replace_refs(d)
            if why:
                problems.append(f"{name}: {why}")
        reqs, why = requirements(d, p["configFile"])
        if why and why.startswith("!"):
            problems.append(f"{name}: {why[1:]}")
        elif reqs is None:
            notes.append(f"{name}: its requirements were not checked: {why}")
        else:
            for r in reqs:
                if plain(r) not in known:
                    problems.append(f"{name}: it requires {r!r}, which lake-manifest.json does not lock (run lake update)")
    return problems, notes


def main(argv):
    if argv == ["--selftest"]:
        return selftest()
    strict = bool(argv) and argv[0] == "--strict"
    if strict:
        argv = argv[1:]
    if argv and not (len(argv) == 2 and argv[0] == "--root" and argv[1]):
        print("usage: dep_pins.py [--strict] [--root DIR] | dep_pins.py --selftest", file=sys.stderr)
        return 2
    root = argv[1] if argv else "."
    # Characters the output's encoding lacks are escaped, not fatal.
    for stream in (sys.stdout, sys.stderr):
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(errors="backslashreplace")
    try:
        problems, notes = check(root, strict) if strict else check(root)
    except Unreadable as e:
        print(f"dep-pins: {one_line(str(e))}", file=sys.stderr)
        return 2
    for n in notes:
        print(f"dep-pins: note: {one_line(n)}")
    for p in problems:
        print("FAIL dep-pins: " + one_line(p))
    if problems:
        return 1
    print("dep-pins: every dependency checkout is at its pinned revision and clean, with its origin configured as the manifest's URL")
    return 0


def selftest():
    """One passing and one failing case for each check, problems reported
    together, and the exit statuses, on a scratch workspace (under a path
    that is not UTF-8) with one package. The fixtures and the checks run
    with the same git environment: no global or system configuration."""
    saved = {k: v for k, v in os.environ.items() if k.startswith("GIT_")}
    try:
        for k in saved:
            del os.environ[k]
        saved.update({k: os.environ[k] for k in ("HOME", "XDG_CONFIG_HOME") if k in os.environ})
        with tempfile.TemporaryDirectory() as home:
            # No user or system configuration, ignore or attributes files.
            os.makedirs(os.path.join(home, "templates"))
            os.environ.update({"GIT_CONFIG_GLOBAL": os.devnull, "GIT_CONFIG_NOSYSTEM": "1", "GIT_ATTR_NOSYSTEM": "1",
                               "HOME": home, "XDG_CONFIG_HOME": home, "GIT_TEMPLATE_DIR": os.path.join(home, "templates")})
            return selftest_cases()
    finally:
        for k in [k for k in os.environ if k.startswith("GIT_") or k in ("HOME", "XDG_CONFIG_HOME")]:
            del os.environ[k]
        os.environ.update(saved)


def selftest_cases():
    fails = 0
    env = {**os.environ, "GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@t", "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@t"}

    def report(desc, ok, got):
        nonlocal fails
        print(f"{'PASS' if ok else 'FAIL'} dep-pins selftest: {desc}" + ("" if ok else f" (got {got})"))
        fails += not ok

    def expect(desc, root, *want):
        """WANT: a substring of each problem reported, in order (none: no
        problem)."""
        try:
            got, _ = check(root)
        except Unreadable as e:
            got = [f"unreadable: {e}"]
        report(desc, len(got) == len(want) and all(w in x for w, x in zip(want, got)), got)

    def cli(root):
        """main's exit status and output lines for ROOT."""
        out = io.StringIO()
        with contextlib.redirect_stdout(out):
            rc = main(["--root", root])
        return rc, out.getvalue().splitlines()

    with tempfile.TemporaryDirectory() as tmp:
        root = os.path.join(tmp, os.fsdecode(b"w\xff"))
        pkg = os.path.join(root, ".lake", "packages", "Dep")
        os.makedirs(pkg)

        def g(*a, cwd=None):
            r = subprocess.run(["git", "-C", cwd or pkg, *a], capture_output=True, env=env)
            if r.returncode != 0:
                raise RuntimeError(f"fixture command git {' '.join(a)} failed: {os.fsdecode(r.stderr).strip()}")
            return os.fsdecode(r.stdout).strip()

        def put(d, files):
            for f, text in files.items():
                os.makedirs(os.path.dirname(os.path.join(d, f)), exist_ok=True)
                with open(os.path.join(d, f), "w") as fh:
                    fh.write(text)

        def commit(files, msg, cwd=None):
            put(cwd or pkg, files)
            g("add", "-A", cwd=cwd)
            g("commit", "-qm", msg, cwd=cwd)
            return g("rev-parse", "HEAD", cwd=cwd)

        url = "https://github.com/t/dep"
        g("init", "-q")
        g("remote", "add", "origin", url)
        # Not .lake in .gitignore: the check itself ignores .lake/build.
        old = commit({".gitignore": "*.tmp\n", "A.lean": "def a := 1\n", "lakefile.toml": 'name = "Dep"\n'}, "one")
        new = commit({"A.lean": "def a := 2\n"}, "two")

        def write(rev=new, u=url, extra=(), pkgs_dir=".lake/packages", **fields):
            with open(os.path.join(root, "lake-manifest.json"), "w") as f:
                json.dump({"version": "1.3.0", "packagesDir": pkgs_dir,
                           "packages": [{"name": "«Dep»", "rev": rev, "url": u, "type": "git", "inherited": False,
                                         "configFile": "lakefile.toml", **fields}, *extra]}, f)

        write()
        expect("the pinned, clean checkout passes (under a path that is not UTF-8)", root)
        # 1. The package directory exists, and is a checkout of its own.
        gone = {"name": "Gone", "rev": new, "url": url, "configFile": "lakefile.toml"}
        write(extra=[gone])
        expect("a manifest package with no directory fails", root, "Gone: .lake/packages/Gone does not exist")
        plain_dir = os.path.join(root, ".lake", "packages", "Gone")
        os.makedirs(plain_dir)
        g("init", "-q", cwd=root)
        expect("a plain directory inside the workspace's repository fails", root, "Gone: .lake/packages/Gone is not a git checkout of its own")
        subprocess.run(["rm", "-rf", os.path.join(root, ".git"), plain_dir], check=True)
        g("init", "-q", plain_dir)
        expect("a checkout with no commit fails (and has no origin or configuration)", root,
               "Gone: the checkout has no HEAD commit", "Gone: the checkout has no origin remote",
               "Gone: its configuration lakefile.toml does not exist")
        subprocess.run(["rm", "-rf", plain_dir], check=True)
        write()
        # 2. HEAD is the pin.
        write(rev=old)
        expect("a checkout at another revision fails, with the warning to save local work", root,
               f"is at {new}, lake-manifest.json pins {old} (save any local work first")
        write()
        expect("the checkout at the pin passes again", root)
        # 3. origin is the manifest's URL, exactly.
        write(u="https://github.com/t/other")
        expect("a checkout from another remote fails", root, "origin is configured as https://github.com/t/dep, lake-manifest.json's url is https://github.com/t/other")
        write()
        g("config", f"url.{url}.insteadOf", "https://github.com/t/mirror")
        g("remote", "set-url", "origin", "https://github.com/t/mirror")
        expect("an origin configured otherwise fails, even when a rewrite gives the manifest's URL", root,
               "origin is configured as https://github.com/t/mirror,")
        g("remote", "set-url", "origin", url)
        g("config", "--remove-section", f"url.{url}")
        g("config", "url.https://example.com/mirror.insteadOf", url)
        expect("an origin configured as the manifest's URL passes, whatever a rewrite makes of it", root)
        g("config", "--remove-section", "url.https://example.com/mirror")
        for first, second, want in ((url, "https://github.com/t/old", None), (url, url, None),
                                    ("https://github.com/t/old", url, "origin is configured as https://github.com/t/old,")):
            g("config", "remote.origin.url", first)
            g("config", "--add", "remote.origin.url", second)
            expect(f"an origin with URLs {first.rsplit('/', 1)[1]} then {second.rsplit('/', 1)[1]} "
                   f"{'passes (git fetches from the first)' if want is None else 'fails'}", root, *([want] if want else []))
            g("config", "--unset-all", "remote.origin.url")
        g("config", "remote.origin.url", url)
        path = os.environ.get("PATH")
        os.makedirs(os.path.join(tmp, "nogit"))
        os.environ["PATH"] = os.path.join(tmp, "nogit")
        try:
            expect("with no git to run, each package reports it", root, "Dep: git cannot read .lake/packages/Dep")
        finally:
            if path is None:
                del os.environ["PATH"]
            else:
                os.environ["PATH"] = path
        g("remote", "set-url", "origin", url + " ")
        write()
        expect("an origin with a trailing space fails", root, f"origin is configured as {url} ,")
        g("remote", "set-url", "origin", url)
        # 4. Clean, ignoring .lake/build only.
        put(pkg, {"A.lean": "def a := 3\n"})
        expect("an uncommitted edit fails", root, "(first: ' M A.lean')")
        g("add", "A.lean")
        expect("a staged edit fails", root, "(first: 'M  A.lean')")
        g("reset", "-q", "--hard", new)
        put(pkg, {".lake/build/A.olean": "x", "x.tmp": "ignored"})
        expect("build output under .lake/build, and an ignored file, pass", root)
        put(pkg, {".lake/other/B.lean": "x"})
        expect("an untracked file elsewhere under .lake fails", root, "(first: '?? .lake/other/B.lean')")
        subprocess.run(["rm", "-rf", os.path.join(pkg, ".lake", "other"), os.path.join(pkg, "x.tmp")], check=True)
        put(pkg, {"B.lean": "def b := 1\n"})
        expect("an untracked file fails", root, "(first: '?? B.lean')")
        os.remove(os.path.join(pkg, "B.lean"))
        g("update-index", "--assume-unchanged", "A.lean")
        expect("an assume-unchanged entry fails", root, "is marked assume-unchanged or skip-worktree (first: 'A.lean')")
        g("update-index", "--no-assume-unchanged", "A.lean")
        g("update-index", "--skip-worktree", "A.lean")
        expect("a skip-worktree entry fails", root, "is marked assume-unchanged or skip-worktree (first: 'A.lean')")
        g("update-index", "--no-skip-worktree", "A.lean")
        g("config", "core.sparseCheckout", "true")
        expect("a sparse checkout fails", root, "the checkout is sparse")
        g("config", "--unset", "core.sparseCheckout")
        # CRLF under core.autocrlf=input, added: the same blob, status clean.
        g("config", "core.autocrlf", "input")
        with open(os.path.join(pkg, "A.lean"), "w", newline="") as fh:
            fh.write("def a := 2\r\n")
        g("add", "A.lean")
        st = g("status", "--porcelain")
        expect("bytes git's conversion calls clean fail (status: %r)" % st, root, "a tracked file's bytes are not its blob at HEAD (first: 'A.lean')")
        g("config", "--unset", "core.autocrlf")
        put(pkg, {"A.lean": "def a := 2\n"})  # the bytes back (reset --hard may keep a file its index calls current)
        g("add", "A.lean")
        g("reset", "-q", "--hard", new)
        expect("the restored checkout passes", root)
        put(root, {".lake/package-overrides.json": '{"version": "1.1.0", "packages": []}\n'})
        expect("a Lake package overrides file in the workspace fails, the pinned checkout clean", root,
               ".lake/package-overrides.json exists: Lake takes its package entries over lake-manifest.json's")
        os.remove(os.path.join(root, ".lake", "package-overrides.json"))
        expect("without it, passes again", root)
        # Replacement refs: the pinned commit replaced by another.
        g("replace", new, old)
        expect("a replacement ref in a checkout fails", root, "Dep: the repository has replacement refs (first: 'refs/replace/")
        g("replace", "-d", new)
        # An executable bit changed under core.fileMode=false.
        commit({"run.sh": "#!/bin/sh\n"}, "a script")
        os.chmod(os.path.join(pkg, "run.sh"), 0o755)
        g("add", "run.sh")
        g("commit", "-qm", "executable")
        exe = g("rev-parse", "HEAD")
        write(rev=exe)
        expect("the pinned checkout with an executable passes", root)
        # A tracked name ending in a carriage return: git hash-object
        # --stdin-paths would strip it and hash a sibling's bytes.
        write(rev=commit({"B.lean\r": "x\n", "B.lean": "y\n"}, "a name ending in CR"))
        expect("a tracked name ending in a carriage return fails (its bytes cannot be compared)", root,
               "a tracked path holds a newline or ends in a carriage return ('B.lean\\r')")
        os.remove(os.path.join(pkg, "B.lean\r"))
        os.remove(os.path.join(pkg, "B.lean"))
        g("add", "-A")
        g("commit", "-qm", "no CR name")
        write(rev=g("rev-parse", "HEAD"))
        expect("without it, passes again", root)
        g("config", "core.fileMode", "false")
        os.chmod(os.path.join(pkg, "run.sh"), 0o644)
        expect("a lost executable bit fails, whatever core.fileMode says", root, "has local changes or untracked files (first: ' M run.sh')")
        os.chmod(os.path.join(pkg, "run.sh"), 0o755)
        g("config", "--unset", "core.fileMode")
        # --strict: ignored files, and links.
        put(pkg, {"x.tmp": "scratch"})
        got, _ = check(root)
        report("an ignored file passes without --strict", got == [], got)
        def expect_s(desc, *want):
            got = check(root, True)[0]  # once: the report shows the result judged
            report(desc, len(got) == len(want) and all(w in x for w, x in zip(want, got)), got)
        expect_s("an ignored file fails with --strict", "(first: '!! x.tmp')")
        os.remove(os.path.join(pkg, "x.tmp"))
        os.mkfifo(os.path.join(pkg, "scratch.lean"))
        g("config", "core.excludesFile", os.devnull)
        os.makedirs(os.path.join(pkg, ".git", "info"), exist_ok=True)
        with open(os.path.join(pkg, ".git", "info", "exclude"), "a") as fh:
            fh.write("scratch.lean\n")
        expect_s("a FIFO in a checkout (which git status does not list, ignored or not) fails with --strict",
                 "Dep: 'scratch.lean' is not a regular file, directory or link")
        os.remove(os.path.join(pkg, "scratch.lean"))
        sk = socket.socket(socket.AF_UNIX)
        here = os.getcwd()
        try:
            os.chdir(pkg)  # bound by a relative name: a long TMPDIR would pass the socket path limit
            sk.bind("scratch.lean")
        finally:
            os.chdir(here)
            sk.close()
        expect_s("a socket in a checkout fails with --strict", "Dep: 'scratch.lean' is not a regular file, directory or link")
        os.remove(os.path.join(pkg, "scratch.lean"))
        if os.geteuid() != 0:  # the mode binds
            os.makedirs(os.path.join(pkg, "sub"))
            put(pkg, {"sub/x.lean": "x"})
            os.chmod(os.path.join(pkg, "sub"), 0o311)
            got = check(root, True)[0]
            report("a directory that cannot be listed fails with --strict", len(got) >= 1 and any("sub" in x for x in got), got)
            os.chmod(os.path.join(pkg, "sub"), 0o755)
            subprocess.run(["rm", "-rf", os.path.join(pkg, "sub")], check=True)
        else:
            report("a directory that cannot be listed (skipped: root)", True, [])
        # (--strict) HEAD's objects read whole and hashed: a blob gone, a
        # blob's body damaged under an intact header, and a tree damaged to
        # name another intact blob; without --strict, not read.
        blob = g("rev-parse", "HEAD:A.lean")
        obj = os.path.join(pkg, ".git", "objects", blob[:2], blob[2:])
        os.rename(obj, obj + ".away")
        unread = "an object of HEAD (its commit, a tree or a blob) cannot be read whole from the checkout's object store (first: "
        expect_s("a blob of HEAD missing from the object store fails with --strict", "Dep: " + unread + blob)
        with open(obj + ".away", "rb") as fh:
            raw = zlib.decompress(fh.read())
        hdr, _, body = raw.partition(b"\0")
        with open(obj, "wb") as fh:
            fh.write(zlib.compress(hdr + b"\0" + bytes(len(body))))
        expect_s("a blob of HEAD whose body is damaged fails with --strict", "Dep: " + unread + blob)
        expect("without --strict, a damaged stored blob whose working-tree bytes match the tree entry passes (blobs are not read from the store)", root)
        os.remove(obj)
        os.rename(obj + ".away", obj)
        expect_s("the blob back, passes again")
        other = g("rev-parse", old + ":A.lean")
        tree = g("rev-parse", "HEAD^{tree}")
        tobj = os.path.join(pkg, ".git", "objects", tree[:2], tree[2:])
        os.rename(tobj, tobj + ".away")
        with open(tobj + ".away", "rb") as fh:
            raw = zlib.decompress(fh.read())
        with open(tobj, "wb") as fh:
            fh.write(zlib.compress(raw.replace(bytes.fromhex(blob), bytes.fromhex(other))))
        got = check(root, True)[0]  # (git itself may refuse the tree first: newer gits hash a tree they parse)
        report("a tree of HEAD damaged to name another intact blob fails with --strict",
               len(got) == 1 and (unread + tree in got[0] or "hash mismatch" in got[0]), got)
        os.remove(tobj)
        os.rename(tobj + ".away", tobj)
        expect_s("the tree back, passes again")
        real_nlf = no_lazy_fetch
        globals()["no_lazy_fetch"] = lambda d: False  # as git older than 2.45
        try:
            g("config", "remote.origin.promisor", "false")
            expect_s("a promisor setting false is no partial clone, whatever git's version")
            g("config", "--add", "remote.origin.promisor", "true")
            g("config", "--add", "remote.origin.promisor", "false")
            expect_s("a promisor true followed by false is a partial clone (git registers it on the true)",
                     "Dep: the checkout is a partial clone")
            g("config", "--unset-all", "remote.origin.promisor")
            g("config", "remote.origin.promisor", "true")
            expect_s("a partial clone fails with --strict and a git older than 2.45 (it may fetch from its promisor)",
                     "Dep: the checkout is a partial clone")
            expect("without --strict, a partial clone passes whatever git's version (CI's 2.43)", root)
        finally:
            globals()["no_lazy_fetch"] = real_nlf
        if no_lazy_fetch(pkg):
            expect_s("a partial clone passes with --strict and a git that honours GIT_NO_LAZY_FETCH")
        g("config", "--unset", "remote.origin.promisor")
        put(pkg, {".lake/build/A.olean": "x"})
        put(pkg, {".lake/build/scratch": "x"})
        got, _ = check(root)
        report("without --strict, an untracked, unignored file under .lake/build passes (excluded)", got == [], got)
        expect_s("with --strict, an untracked, unignored file under .lake/build fails (only ignored ones are Lake's outputs)",
                 "(first: '?? .lake/build/scratch')")
        os.remove(os.path.join(pkg, ".lake", "build", "scratch"))
        with open(os.path.join(pkg, ".git", "info", "exclude"), "a") as fh:
            fh.write(".lake/\n")
        expect_s("with --strict, the checkout's own .lake, ignored, passes")
        olean = os.path.join(pkg, ".lake", "build", "A.olean")
        os.chmod(olean, 0o755)
        expect_s("with --strict, a mode change on a tracked file under an ignored .lake/build fails",
                 "(first: ' M .lake/build/A.olean')")
        os.chmod(olean, 0o644)
        for how, edit, code in (("edited", lambda: put(pkg, {".lake/build/A.olean": "y"}), "M"), ("removed", lambda: os.remove(olean), "D")):
            edit()
            got, _ = check(root)
            report(f"without --strict, a tracked file under .lake/build {how} passes (excluded from the status, index and byte checks alike)", got == [], got)
            expect_s(f"with --strict, a tracked file under .lake/build {how} fails", f"(first: ' {code} .lake/build/A.olean')")
            put(pkg, {".lake/build/A.olean": "x"})
        g("update-index", "--assume-unchanged", ".lake/build/A.olean")
        got, _ = check(root)
        report("without --strict, a marked index entry under .lake/build passes (excluded from the index check too)", got == [], got)
        expect_s("with --strict, a marked index entry under .lake/build fails", "an index entry is marked assume-unchanged or skip-worktree (first: '.lake/build/A.olean')")
        g("update-index", "--no-assume-unchanged", ".lake/build/A.olean")
        put(pkg, {".lake/build.log": "x", ".lake/compiler trace \u00e9.log": "x"})
        expect_s("with --strict, ignored files under its .lake/ outside .lake/build pass (also one whose name git quotes)")
        os.remove(os.path.join(pkg, ".lake", "build.log"))
        os.remove(os.path.join(pkg, ".lake", "compiler trace \u00e9.log"))
        real = os.path.join(tmp, "real-dep")
        os.rename(pkg, real)
        os.symlink(real, pkg)
        got, _ = check(root)
        report("a checkout that is a link passes without --strict", got == [], got)
        expect_s("a checkout that is a link fails with --strict", "Dep: .lake/packages/Dep is a symbolic link")
        os.remove(pkg)
        os.rename(real, pkg)
        pdir = os.path.join(root, ".lake", "packages")
        os.rename(pdir, os.path.join(tmp, "real-packages"))
        os.symlink(os.path.join(tmp, "real-packages"), pdir)
        expect_s("a packages directory that is a link fails with --strict", ".lake/packages: .lake/packages is a symbolic link")
        for odd in ("../shared-packages", os.path.join(root, ".lake", "packages")):
            write(pkgs_dir=odd)
            expect_s(f"packagesDir {odd!r} (outside, or absolute) fails with --strict", f"{odd}: the packages directory is not inside the workspace")
        # A manifest with no packages: the store itself must still be a real
        # directory under --strict (absent, or a regular file, fails).
        with open(os.path.join(root, "store-file"), "w") as fh:
            fh.write("x\n")
        for store, what in (("no-store", "does not exist"), ("store-file", "is not a directory")):
            with open(os.path.join(root, "lake-manifest.json"), "w") as f:
                json.dump({"version": "1.3.0", "packagesDir": store, "packages": []}, f)
            expect_s(f"--strict with no packages and a packagesDir that {what} fails", f"{store}: the packages directory {what} (--strict)")
        os.remove(os.path.join(root, "store-file"))
        write()
        os.remove(pdir)
        os.rename(os.path.join(tmp, "real-packages"), pdir)
        subprocess.run(["rm", "-rf", os.path.join(pkg, ".lake")], check=True)
        g("reset", "-q", "--hard", new)
        write()
        # Credentials in a URL are not printed.
        g("config", "--replace-all", "remote.origin.url", "https://u:s3cret@github.com/t/dep")
        got, _ = check(root)
        report("credentials in a wrong origin are not printed", len(got) == 1 and "https://***@github.com/t/dep" in got[0]
               and "s3cret" not in got[0], got)
        g("config", "--replace-all", "remote.origin.url", url)
        # Problems are reported together.
        write(rev=old)
        put(pkg, {"A.lean": "def a := 4\n"})
        rc, lines = cli(root)
        lines = [x for x in lines if " note: " not in x]  # (without tomllib)
        report("a wrong revision and an edit are both printed, one FAIL line each, with exit 1",
               rc == 1 and len(lines) == 2 and "pins" in lines[0] and "has local changes" in lines[1]
               and all(x.startswith("FAIL dep-pins: Dep: ") for x in lines), (rc, lines))
        g("checkout", "-q", "--", "A.lean")
        write()
        # 5. The package's requirements are locked.
        if tomllib is None:
            print("SKIP dep-pins selftest: requirement checks (Python 3.11 tomllib)")
        else:
            req = '[[require]]\nname = "Other"\ngit = "https://github.com/t/other.git"\nrev = "main"\n'
            reqd = commit({"lakefile.toml": 'name = "Dep"\n' + req}, "requires Other")
            write(rev=reqd)
            expect("a requirement the manifest does not lock fails", root, "Dep: it requires 'Other', which lake-manifest.json does not lock")
            other = os.path.join(root, ".lake", "packages", "Other")
            g("clone", "-q", pkg, other)
            g("remote", "set-url", "origin", "https://github.com/t/other", cwd=other)
            g("checkout", "-q", old, cwd=other)
            write(rev=reqd, extra=[{"name": "Other", "rev": old, "url": "https://github.com/t/other", "configFile": "lakefile.toml"}])
            got, notes = check(root)
            report("a requirement the manifest locks passes, at the manifest's URL and rev rather than the declared ones",
                   got == [] and notes == [], (got, notes))
            subprocess.run(["rm", "-rf", other], check=True)
            lean = commit({"lakefile.lean": "-- Lean\n"}, "a lakefile.lean")
            write(rev=lean, configFile="lakefile.lean")
            rc, lines = cli(root)
            report("a Lean configuration is skipped with a printed note, and exit 0",
                   rc == 0 and len(lines) == 2 and lines[0] == "dep-pins: note: Dep: its requirements were not checked: its configuration lakefile.lean is Lean",
                   (rc, lines))
            real_tomllib = globals()["tomllib"]
            globals()["tomllib"] = None
            try:
                write(rev=lean)
                rc, lines = cli(root)
            finally:
                globals()["tomllib"] = real_tomllib
            report("without tomllib, the requirements are skipped with a printed note naming the configuration, and exit 0",
                   rc == 0 and len(lines) == 2
                   and lines[0] == "dep-pins: note: Dep: its requirements were not checked: reading its configuration lakefile.toml needs Python 3.11 (tomllib)",
                   (rc, lines))
            for bad, want in (("name = [", "cannot be read"), ("require = 42\n", "gives require as something other than tables")):
                bc = commit({"lakefile.toml": bad}, "a bad config")
                write(rev=bc)
                expect(f"a configuration {bad!r} fails", root, want)
            g("checkout", "-q", "-f", new)
            write()
        # The exit statuses, of the script run as its callers run it.
        def status(*argv, cwd=root):
            return subprocess.run([sys.executable, "-I", os.path.abspath(__file__), *argv], capture_output=True, cwd=cwd).returncode
        statuses = [status(), status("--root", root, cwd=tmp)]
        write(rev=old)
        statuses += [status(), status("--root", root, cwd=tmp), status("--bogus"), status("--root", "")]
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            json.dump({"packages": [{"name": "Dep", "rev": new, "url": url}]}, fh)
        statuses.append(status())
        with open(os.path.join(root, "lake-manifest.json"), "w") as fh:
            fh.write("{")
        statuses.append(status("--root", root))
        report("exit 0 when clean and 1 on a problem (as the callers run it, and with --root), 2 on a usage error "
               "(an empty --root too), no packagesDir, or an unreadable manifest",
               statuses == [0, 0, 1, 1, 2, 2, 2, 2], statuses)
        # One line per problem, whatever git's messages hold.
        real_check = globals()["check"]
        globals()["check"] = lambda r: (["P: git says:\nline two"], [])
        out = io.StringIO()
        try:
            with contextlib.redirect_stdout(out):
                rc = main([])
        finally:
            globals()["check"] = real_check
        report("a problem with a line break is printed on one line", rc == 1 and out.getvalue() == "FAIL dep-pins: P: git says:\\nline two\n",
               out.getvalue())
    if fails:
        return 1
    print("dep-pins selftest: clean")
    return 0


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
