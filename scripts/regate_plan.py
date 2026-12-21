#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""regate_plan.py: which merge-gate checks and test areas a merge must re-run.

Usage: python3 -I scripts/regate_plan.py changed CHECK BASE HEAD [--repo DIR] [--manifest FILE]
       python3 -I scripts/regate_plan.py plan BASE HEAD MAIN [--merge MERGE] [--repo DIR] [--manifest FILE]
       python3 -I scripts/regate_plan.py --selftest
(Python 3.7 or later; Git 2.43 or later, for `git merge-tree --write-tree`
and `--attr-source`; plan checks the version.)
DIR is the repository, a checkout or a bare one; by default the one
holding the current directory. Files are read at the revisions named,
never from a working tree. `plan` has git merge HEAD and MAIN itself,
with HEAD's .gitattributes and the repository's configuration (rename
settings), writing objects into its store. When a merge driver is
configured (merge.*.driver, whose command may read whatever checkout git
runs in), `plan` needs --merge, and checks that before git merges
anything; with --merge, git's own merge still runs (for R1), and may run
the driver.

The inputs of each check and of each tests/run.sh area are listed in
tests/area-inputs.toml; its header gives the format. Without --manifest,
the manifest is read at each revision the command names that has one,
and the versions are joined: a file is an input if any version says so.

`changed CHECK BASE HEAD` prints the files changed between BASE and HEAD
that are inputs of CHECK (a check's or an area's name), one per line, or
"none". It exits 0 if there is one, 1 if there is none, and 2 on any
error: an unknown check, a revision git does not know, no manifest at
either revision or one it cannot read. A gate may skip CHECK on a pull
request when this gives 1 for BASE the merge base with main, provided
it does not skip what the soundness argument below needs.

`plan BASE HEAD MAIN [--merge MERGE]` is about a merge of MAIN into HEAD.
BASE is the base the pull request's full gate passed on, and must be an
ancestor of both. dH and dM are the files each side changed since BASE.
The merge is MERGE, which must be a commit whose parents are HEAD and
MAIN in that order. Without --merge it is git's own merge of the two
(`git merge-tree --write-tree`), and a merge git cannot make by itself is
an error. The command prints one line per step, then its evidence:

  full=need|skip (...)    R0: a pin differs from BASE at HEAD, MAIN or the
                          merge: lake-manifest.json's or lean-toolchain's
                          tree entry, or lakefile.toml's [[require]]
                          entries, compared parsed (a lakefile.toml that
                          changed and cannot be parsed counts, and so
                          does a pin that is a link):
                          the full gate. Every check line then says need,
                          and areas= names every area.
  build=need|skip (...)   R2: lake build.
  ax=need|skip (...)      R2: scripts/check-axioms.sh.
  deps=need|skip (...)    R3: scripts/statement-deps.sh.
  mct=need|skip (...)     R6: tests/mutation_check_test.py.
  docs=need|skip (...)    R5: scripts/doc_anchors.py.
  areas=A,B,...|none      R4: the areas of the merge's tests/run.sh to run
                          (`tests/run.sh --only A,B,...`). An area with no
                          manifest entry is always named; no area may be
                          called none.

Each check line says need when both dH and dM changed one of its inputs.
R1: when git merges HEAD and MAIN itself cleanly, every path in which
MERGE differs from that merge counts as changed on both sides. When
git's merge has a conflict (some conflicts name no file), every path
either side changed since BASE, or in which the merge differs from
either tip, counts on both sides instead (a line "conflicted merge: ..."
says so). A path in which
the merge
differs from MAIN and that dH lacks (a file git moved into a directory
HEAD renamed, say) counts as changed on HEAD's side, and the same the
other way round. The standalone content checks other than these (the
audit, spec-imports, the pipefail lint, the tracker) are not re-run on a
merge (R6, the design's ruling); their areas, if any, follow R4.

Why skipping is sound. A check's result is a function of its inputs:
their contents, modes and paths (the check's script among them). The
manifest entry is this planner's model of them, not the check's. Suppose MAIN's side,
counted as above, changes none of them. Then the check's inputs in the
merge equal HEAD's, which the gate at BASE checked. If HEAD's side
changes none of them, they equal MAIN's, and main is green. So only a
check whose inputs both sides changed can change its verdict. This holds
as far as tests/area-inputs.toml over-approximates what each check
reads, the parts its rules ignore included: modules outside a closure
must not affect the check in the merge either (so the closures read the
merge as well as the tips). That
is the point to trust and to review. A gate that skips a
step should keep this script's output as its evidence.

What counts as a changed input of an entry:
  - tests/run.sh, for an area: any change (its blocks share setup,
    files and state, so this script does not split it by block). The
    areas are what `tests/run.sh --list` prints (area_list), and the
    runner stops a run at a guard naming any other;
  - otherwise a path that matches `include`, or matches `paths` and no
    `exclude`;
  - for an entry with a closure (`closure`, `closure_lists`,
    `closure_files`, `closure_auto`), a .lean file counts only if its
    module is in the import closure of the roots, or the file matches
    `lean_paths`, or (`closure_auto`) the test scripts name it. A
    closure list's word that names a Lake target adds that target's roots
    (every module, for globs or an unreadable lakefile.toml). The import
    lines are read at every revision named, joined. An import of another
    package's module is not followed. A header this script cannot read
    makes the closure every module;
  - a .lean file's change counts even if it only touches comments: Lean
    can observe comments (custom tokens containing `--`, source
    positions, `Syntax.reprint`, reading the file), so that cannot be
    decided soundly here;
  - a .gitattributes file, anywhere, for every entry (it decides the
    bytes a checkout holds: working-tree-encoding, eol, filters);
  - when the tree has a symbolic link at any revision: every path, for
    every entry (a link can lead anywhere), and every closure is every
    module. So is every closure when lakefile.toml cannot be read (no
    TOML reader: Python before 3.11).
"""

import ast
import collections
import json
import os
import posixpath
import re
import shlex
import shutil
import signal
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST = "tests/area-inputs.toml"
CHECKS = ("build", "ax", "deps", "mct", "docs")
RUNSH = "tests/run.sh"
PIN_FILES = ("lake-manifest.json", "lean-toolchain")

# Inherited variables that would make git read another repository, other
# configuration or other pathspec rules (as scripts/dep_pins.py drops them).
DROPPED = ("GIT_CONFIG", "GIT_CONFIG_PARAMETERS", "GIT_CONFIG_COUNT", "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE",
           "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES", "GIT_COMMON_DIR", "GIT_NAMESPACE",
           "GIT_LITERAL_PATHSPECS", "GIT_GLOB_PATHSPECS", "GIT_NOGLOB_PATHSPECS", "GIT_ICASE_PATHSPECS",
           "GIT_EXTERNAL_DIFF", "GIT_DIFF_OPTS", "GIT_REPLACE_REF_BASE", "GIT_NO_REPLACE_OBJECTS", "GIT_GRAFT_FILE",
           "GIT_SHALLOW_FILE")
GIT_EXTRA = {}  # the self-test's isolation


class PlanError(Exception):
    pass


# --- Git ---------------------------------------------------------------------

def git_env():
    env = {k: v for k, v in os.environ.items() if k not in DROPPED and not re.match(r"GIT_CONFIG_(KEY|VALUE)_", k)}
    env.update(GIT_EXTRA)
    return env


def git(repo, *args, ok=(0,), stdin=None):
    try:
        r = subprocess.run(["git", "--no-replace-objects", "-C", repo, *args], input=stdin, stdout=subprocess.PIPE,
                           stderr=subprocess.PIPE, env=git_env())
    except (OSError, ValueError) as e:
        raise PlanError(f"git: {e}")
    if r.returncode not in ok:
        raise PlanError(f"git {' '.join(args)}: {r.stderr.decode('utf-8', 'replace').strip()}")
    return r


def text(b):
    return b.decode("utf-8", "surrogateescape")


def has_bad_utf8(s):
    return any("\udc80" <= c <= "\udcff" for c in s)


class Repo:
    """A repository, read at revisions (cached)."""

    def __init__(self, path):
        self.path = os.path.abspath(path)
        bare = text(git(self.path, "rev-parse", "--is-bare-repository").stdout).strip()
        if bare != "true":
            self.path = text(git(self.path, "rev-parse", "--show-toplevel").stdout).strip()
        self._trees, self._blobs = {}, {}

    def rev(self, r):
        if not r:
            raise PlanError("an empty revision")
        out = git(self.path, "rev-parse", "--verify", "-q", "--end-of-options", r + "^{commit}", ok=(0, 1, 128))
        if out.returncode:
            raise PlanError(f"unknown revision {r!r}")
        return text(out.stdout).strip()

    def tree(self, r):
        """Path to (mode, oid) of the blobs (files and links) at revision R."""
        if r not in self._trees:
            out = text(git(self.path, "ls-tree", "-r", "-z", "--full-tree", r).stdout)
            t = {}
            for ent in out.split("\0"):
                if ent:
                    meta, p = ent.split("\t", 1)
                    mode, typ, oid = meta.split()
                    t[p] = (mode, oid if typ == "blob" else typ + ":" + oid)
            self._trees[r] = t
        return self._trees[r]

    def blobs(self, oids):
        need = [o for o in dict.fromkeys(oids) if o not in self._blobs and ":" not in o]
        if need:
            data = git(self.path, "cat-file", "--batch", stdin="".join(o + "\n" for o in need).encode()).stdout
            i = 0
            for o in need:
                j = data.index(b"\n", i)
                head = data[i:j].split()
                if len(head) != 3 or head[1] != b"blob":
                    raise PlanError(f"git cat-file: no blob {o}")
                size = int(head[2])
                self._blobs[o] = text(data[j + 1:j + 1 + size])
                i = j + 1 + size + 1
        return [self._blobs.get(o, "") for o in oids]

    def show(self, r, p):
        e = self.tree(r).get(p)
        if e is not None and e[0] == "120000" and p in (RUNSH, MANIFEST):
            raise PlanError(f"{p} is a symbolic link at {r[:12]}: the planner reads it as a file (the repository has no link)")
        return None if e is None else self.blobs([e[1]])[0]

    def changed(self, a, b):
        out = text(git(self.path, "diff", "--no-renames", "--no-ext-diff", "--name-only", "-z", a, b).stdout)
        return sorted(f for f in out.split("\0") if f)


# --- The manifest ------------------------------------------------------------

def toml_loads(s, label):
    try:
        import tomllib  # Python 3.11
    except ImportError:
        tomllib = None
    if tomllib is not None:
        try:
            return tomllib.loads(s)
        except tomllib.TOMLDecodeError as e:
            raise PlanError(f"{label}: {e}")
    sys.path.insert(0, os.path.join(ROOT, "scripts", "tracker"))
    try:
        import tomlsubset
    except ImportError as e:
        raise PlanError(f"no TOML reader: {e}")
    finally:
        sys.path.pop(0)
    try:
        return tomlsubset.loads(s)
    except tomlsubset.TomlError as e:
        raise PlanError(f"{label}: {e}")


KEYS = {"name": str, "paths": list, "exclude": list, "include": list, "closure": list, "closure_lists": list,
        "closure_files": list, "closure_auto": bool, "lean_paths": list}
GLOB_KEYS = ("paths", "exclude", "include", "lean_paths", "closure_files")
CLOSURE_KEYS = ("closure", "closure_lists", "closure_files", "closure_auto")


def load_manifest(s, label):
    """The entries of a manifest's text: {"check": {name: entry}, "area": {name: entry}}."""
    t = toml_loads(s, label)
    if not isinstance(t, dict) or set(t) - {"check", "area"}:
        raise PlanError(f"{label}: only [[check]] and [[area]] tables may be given")
    out = {"check": {}, "area": {}}
    names = set()
    for kind in ("check", "area"):
        ents = t.get(kind, [])
        if not isinstance(ents, list):
            raise PlanError(f"{label}: {kind} is not an array of tables")
        for e in ents:
            if not isinstance(e, dict):
                raise PlanError(f"{label}: a [[{kind}]] entry is not a table")
            for k, v in e.items():
                if k not in KEYS:
                    raise PlanError(f"{label}: [[{kind}]] {e.get('name')!r}: unknown key {k!r}")
                if not isinstance(v, KEYS[k]) or (KEYS[k] is list and not all(isinstance(x, str) and x for x in v)):
                    raise PlanError(f"{label}: [[{kind}]] {e.get('name')!r}: {k} has the wrong type")
            n = e.get("name")
            if not n:
                raise PlanError(f"{label}: a [[{kind}]] entry has no name")
            if n in names:
                raise PlanError(f"{label}: the name {n!r} is given twice")
            if not e.get("paths") and not e.get("include"):
                raise PlanError(f"{label}: {kind} {n!r} has no paths")
            names.add(n)
            out[kind][n] = dict(e, rx={k: [glob_re(x) for x in e.get(k, [])] for k in GLOB_KEYS})
    missing = [c for c in CHECKS if c not in out["check"]]
    if missing:
        raise PlanError(f"{label}: no entry for the checks {missing}")
    return out


def glob_re(g):
    """A glob as a regular expression over a path: `**/` any directories
    (none included), `**` anything, `*` and `?` within one name."""
    i, r = 0, ""
    while i < len(g):
        if g.startswith("**/", i):
            r += "(?:.*/)?"
            i += 3
        elif g.startswith("**", i):
            r += ".*"
            i += 2
        elif g[i] == "*":
            r += "[^/]*"
            i += 1
        elif g[i] == "?":
            r += "[^/]"
            i += 1
        else:
            r += re.escape(g[i])
            i += 1
    return re.compile(r + r"\Z", re.S)


_AREA_LISTS = {}


def area_list(s):
    """The area names the tests/run.sh text S lists, in order: what
    `tests/run.sh --list` prints, run on S (bash, in a scratch directory
    of its own, with no input), each line `NAME: what it covers`. An exit
    other than 0, no area, a line of another form, an area listed twice,
    or an area named none (plan's word for no area) is an error. The runner stops a run at a
    guard naming an area it does not list, so these are all its areas."""
    s = s or ""
    if s in _AREA_LISTS:
        return list(_AREA_LISTS[s])
    d = os.path.abspath(tempfile.mkdtemp(prefix="regate-plan-runsh-",
                                         dir=os.environ.get("TMPDIR") or ("/var/tmp" if os.path.isdir("/var/tmp") else None)))
    try:
        os.mkdir(os.path.join(d, "tests"))
        with open(os.path.join(d, RUNSH), "w", encoding="utf-8") as f:
            f.write(s)
        r = subprocess.run(["bash", os.path.join(d, RUNSH), "--list"], cwd=d, stdin=subprocess.DEVNULL,
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60,
                           env={"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "LC_ALL": "C", "HOME": d, "TMPDIR": d})
    except (OSError, subprocess.TimeoutExpired) as e:
        raise PlanError(f"tests/run.sh --list could not run: {e}")
    finally:
        shutil.rmtree(d, ignore_errors=True)
    if r.returncode != 0:
        raise PlanError(f"tests/run.sh --list exits {r.returncode}: {text(r.stderr).strip()[:200]}")
    out = []
    for l in text(r.stdout).splitlines():
        m = re.fullmatch(r"([a-z-]+): \S.*", l)
        if not m:
            raise PlanError(f"tests/run.sh --list: a line this script cannot read: {l[:60]!r}")
        if m.group(1) == "none":
            raise PlanError("tests/run.sh: an area named none (plan's word for no area)")
        if m.group(1) in out:
            raise PlanError(f"tests/run.sh --list lists {m.group(1)} twice")
        out.append(m.group(1))
    if not out:
        raise PlanError("tests/run.sh --list lists no area")
    _AREA_LISTS[s] = list(out)
    return out


def manifest_errors(man, runsh_text):
    """Areas of run.sh's area_list without an entry, and entries of no area
    (an area listed twice is area_list's error)."""
    want = area_list(runsh_text)
    errs = [f"area {a} has no [[area]] entry in the manifest" for a in want if a not in man["area"]]
    errs += [f"[[area]] {a} is not an area of tests/run.sh" for a in man["area"] if a not in want]
    return errs


def manifests(repo, revs, override, lenient=()):
    """The manifest versions to use: the file OVERRIDE, or the manifest at
    each of REVS that has one, each checked against run.sh at its revision
    (not one of LENIENT: the merge's, whose areas `plan` checks itself)."""
    for r in revs:  # both metadata files, at every revision named: never a link (Repo.show)
        for f in (RUNSH, MANIFEST):
            e = repo.tree(r).get(f)
            if e is not None and e[0] == "120000":
                raise PlanError(f"{f} is a symbolic link at {r[:12]}: the planner reads it as a file (the repository has no link)")
    if override:
        if os.path.islink(override):
            raise PlanError(f"{override} is a symbolic link: give the file itself")
        try:
            with open(override, "rb") as f:
                s = f.read().decode("utf-8")
        except (OSError, UnicodeDecodeError) as e:
            raise PlanError(f"cannot read {override}: {e}")
        return [load_manifest(s, override)]
    out, seen = [], set()
    for r in revs:
        s = repo.show(r, MANIFEST)
        if s is None:
            continue
        if has_bad_utf8(s):
            raise PlanError(f"{MANIFEST} at {r[:12]} is not UTF-8")
        m = load_manifest(s, f"{MANIFEST} at {r[:12]}")
        errs = [] if r in lenient else manifest_errors(m, repo.show(r, RUNSH))
        if errs:
            raise PlanError(f"{MANIFEST} at {r[:12]}: " + "; ".join(errs))
        if s not in seen:
            seen.add(s)
            out.append(m)
    if not out:
        raise PlanError(f"no {MANIFEST} at {', '.join(r[:12] for r in revs)}")
    return out


# --- Lean: comments, modules, imports ----------------------------------------

ID_CHAR = re.compile(r"[\w'!?₀-₉ₐ-ₜᵢ-ᵪ]", re.U)


class ScanError(Exception):
    pass


def block_end(s, i):
    depth, j, n = 1, i + 2, len(s)
    while depth:
        if j >= n:
            raise ScanError("unterminated comment")
        if s.startswith("/-", j):
            depth += 1
            j += 2
        elif s.startswith("-/", j):
            depth -= 1
            j += 2
        else:
            j += 1
    return j


def skip_trivia(s, i):
    """The index past whitespace and comments (doc comments too) from I."""
    n = len(s)
    while i < n:
        if s[i].isspace():
            i += 1
        elif s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
        elif s.startswith("/-", i):
            i = block_end(s, i)
        else:
            break
    return i


CHAR_LIT = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")


def scan_lean(s):
    """S with every comment and literal blanked (line breaks kept), to find
    commands. Raises ScanError on anything unterminated."""
    out, i, n = [], 0, len(s)
    while i < n:
        c = s[i]
        if s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
            out.append(" ")
        elif s.startswith("/-", i):
            j = block_end(s, i)
            out.append(" " + "\n" * s.count("\n", i, j))
            i = j
        elif c == '"' or (c == "r" and re.match(r'r#*"', s[i:i + 256]) and (i == 0 or not ID_CHAR.match(s[i - 1]))):
            if c == "r":
                hashes = re.match(r'r(#*)"', s[i:i + 256]).group(1)
                j = s.find('"' + hashes, i + 2 + len(hashes))
                if j < 0:
                    raise ScanError("unterminated raw string")
                j += 1 + len(hashes)
            else:
                j = i + 1
                while True:
                    if j >= n:
                        raise ScanError("unterminated string")
                    if s[j] == "\\":
                        j += 2
                    elif s[j] == '"':
                        j += 1
                        break
                    else:
                        j += 1
            out.append(" " + "\n" * s.count("\n", i, j))
            i = j
        elif c == "'" and (i == 0 or not ID_CHAR.match(s[i - 1])) and CHAR_LIT.match(s, i):
            i = CHAR_LIT.match(s, i).end()
            out.append(" ")
        elif c == "«":
            j = s.find("»", i)
            if j < 0:
                raise ScanError("unterminated «name»")
            out.append(" " + "\n" * s.count("\n", i, j))
            i = j + 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


NAME_PART = r"(?:«[^»]*»|[^\W\d][^\s.«»()\[\]{},:;\"`@#$%^&*+=<>|\\/~-]*)"
NAME = re.compile(NAME_PART + r"(?:\." + NAME_PART + r")*", re.U)
ANY_IMPORT = re.compile(r"^\s*(?:(?:public|meta|private)\s+)*import\b", re.M)


def name_parts(name):
    return ".".join(p[1:-1] if p.startswith("«") and p.endswith("»") else p for p in re.findall(NAME_PART, name))


def module_name(x):
    """The module X names (a root or a list's word, as Lake decodes it:
    `«Solo»` is Solo), or None if this cannot read X as a name."""
    return name_parts(x) if isinstance(x, str) and NAME.fullmatch(x) else None


def header(s, i=0, lean=True):
    """(imports, end) of the Lean header at I of S; imports is None when a
    name does not end at a blank, a comma or a comment, or (in a Lean file,
    LEAN) when what follows `import` is not a name this reads: `import ℘`
    is a valid Lean name this does not. (A comma is no part of a Lean name,
    and the header ends there: Lean imports the names before it, as for the
    Python `import re, sys` of a here-document; in a script's text, not
    LEAN, `import (` or other prose ends the header too.)"""
    out = []
    while True:
        i = skip_trivia(s, i)
        m = re.compile(r"(prelude|module|public|meta|private)(?=\s|/-|--|\Z)").match(s, i)
        if m:
            i = m.end()
            continue
        m = re.compile(r"import(?=\s|/-|--)").match(s, i)
        if not m:
            return out, i
        at = i
        i = skip_trivia(s, m.end())
        m = re.compile(r"all(?=\s|/-|--)").match(s, i)
        if m:
            i = skip_trivia(s, m.end())
        m = NAME.match(s, i)
        if not m and not lean and i < len(s) and not (s[i].isalpha() or s[i] in "_«"):
            return out, at  # in a script's text, no name can start here (`import (`, prose): the header ends before it
        if not m or not re.compile(r"\s|/-|--|,|\Z").match(s, m.end()):
            return None, i
        out.append(name_parts(m.group(0)))
        i = m.end()
        if s.startswith(",", i):
            return out, i


def imports_of(s):
    """The modules S's header imports, or None if the header cannot be
    read: a name that does not end at a blank, a comma or a comment, or an `import`
    command (outside comments and literals) after where the reading
    stopped."""
    try:
        out, i = header(s)
        if out is None or ANY_IMPORT.search(scan_lean(s[i:])):
            return None
    except ScanError:
        return None
    return out


def lakefile(s):
    """lakefile.toml parsed, or None (absent, or not readable here)."""
    if s is None:
        return None
    try:
        import tomllib
    except ImportError:
        return None
    try:
        t = tomllib.loads(s)
    except tomllib.TOMLDecodeError:
        return None
    return t if isinstance(t, dict) else None


def targets_of(lf, kind):
    ts = lf.get(kind, []) if lf else []
    return [t for t in ts if isinstance(t, dict)] if isinstance(ts, list) else []


def src_dirs(lf, s):
    """The source directories of the libraries and executables ("" for the root)."""
    dirs = {""}
    if lf is not None:
        pkg = lf.get("srcDir", ".")
        pkg = pkg if isinstance(pkg, str) else "."
        found = [pkg] + [posixpath.join(pkg, t.get("srcDir", ".") if isinstance(t.get("srcDir", "."), str) else ".")
                         for k in ("lean_lib", "lean_exe") for t in targets_of(lf, k)]
    else:  # no TOML reader here: every srcDir string the text holds, alone and after another
        one = [m.group(2) or m.group(3) or "" for m in re.finditer(r"srcDir\s*=\s*(\"([^\"]*)\"|'([^']*)')", s or "")]
        found = one + [posixpath.join(a, b) for a in one for b in one]
    for d in found:
        d = posixpath.normpath(d).strip("/")
        dirs.add("" if d == "." else d)
    return sorted(dirs)


def modules_of(p, dirs):
    if not p.endswith(".lean"):
        return []
    return [(p[len(d) + 1:] if d else p)[:-5].replace("/", ".") for d in dirs if d == "" or p.startswith(d + "/")]


def target_name(x):
    """A target's name or a reference to one, as Lake decodes it (`«Alias»`
    is Alias); X itself if this cannot read it as a name."""
    return module_name(x) or x if isinstance(x, str) else x


def target_roots(lf):
    """{target name: root modules} of lakefile.toml's executables and
    libraries, names as Lake decodes them (target_name)."""
    out = {}
    for t in targets_of(lf, "lean_exe"):
        if isinstance(t.get("name"), str):
            out[target_name(t["name"])] = [module_name(t.get("root", t["name"]))]
    for t in targets_of(lf, "lean_lib"):
        if isinstance(t.get("name"), str):
            rs = t.get("roots", [t["name"]])
            out[target_name(t["name"])] = [module_name(x) for x in rs] if isinstance(rs, list) else [None]
    return out  # a root this cannot read is None: its users take every module


PREREQ_KEYS = ("needs", "extraDepTargets")


class Graph:
    """The import graph of the repository's own modules at a set of revisions, joined."""

    def __init__(self, repo, revs):
        self.repo, self.revs, self.edges, self.files = repo, list(revs), {}, {}
        self.unknown = set()  # modules whose header could not be read
        self.closures = {}  # Side.closure's, shared by the sides
        self.imports = {}  # blob to imports_of
        self.lake = []
        self.wide = False  # a link Lean or Lake may follow: every module counts
        for r in revs:
            s = repo.show(r, "lakefile.toml")
            lf = lakefile(s)
            self.lake.append(lf)
            dirs = src_dirs(lf, s)
            tree = repo.tree(r)
            if any(mode == "120000" for mode, o in tree.values()):
                self.wide = True  # a link can lead Lean, Lake or a script anywhere
            if lf is None and s is not None:
                self.wide = True  # no TOML reader (or not TOML): source directories and targets unknown
            if lf is not None and (any(k in lf for k in PREREQ_KEYS) or any(
                    k in t for kind in ("lean_lib", "lean_exe") for t in targets_of(lf, kind) for k in PREREQ_KEYS)):
                self.wide = True  # Lake builds these whatever the imports say
            if lf is None and s is not None and any(k in s for k in PREREQ_KEYS):
                self.wide = True
            ent = [(p, o) for p, (mode, o) in tree.items() if p.endswith(".lean")]
            texts = repo.blobs([o for _, o in ent])
            for (p, o), t in zip(ent, texts):
                if o not in self.imports:
                    self.imports[o] = imports_of(t)
                imps = self.imports[o]
                for m in modules_of(p, dirs):
                    self.files.setdefault(m, set()).add(p)
                    self.edges.setdefault(m, set())
                    if imps is None:
                        self.unknown.add(m)
                    else:
                        self.edges[m].update(imps)

    def everything(self):
        return {f for fs in self.files.values() for f in fs}

    def closure(self, roots):
        if self.wide:
            return self.everything()
        seen, st = set(), list(roots)
        while st:
            m = st.pop()
            if m in seen or m not in self.edges:
                continue
            seen.add(m)
            if m in self.unknown:
                return self.everything()
            st += self.edges[m]
        return {f for m in seen for f in self.files.get(m, ())}


EMBEDDED_IMPORT = re.compile(r"^[ \t]*(?:module|(?:(?:public|meta|private)[ \t]+)*import)\b", re.M)
IMPORT_WORD = re.compile(r"\bimport[ \t]+(?:all[ \t]+)?(" + NAME.pattern + ")", re.U)
MODULE_WORD = re.compile(r"(?<![\w.])[A-Z][\w']*(?:\.[\w']+)+")
LEAN_PATH = re.compile(r"""["']([^"'\n]*\.lean)["']|([\w./-]+\.lean)(?![\w-])""")
# The unit tests of the tools (tests/*_test.py, tests/workflow_check.py)
# are run by the scripts, tracker and workflows areas: scripts and tracker
# take every Lean file, and workflow_check.py builds and imports no Lean
# (workflows' closure_auto is for run.sh's lean-cc preflight, which the
# other test scripts' scan covers). tests/cerberus/ is run only by the
# nightly workflow, by no area (the self-test checks that no scanned
# script names it): its helper reads VerifiedCC.lean, the whole library.
SCRIPT_FILE = re.compile(r"tests/(?!cerberus/)(?!(?:[^/]*_test|workflow_check)\.py\Z).*\.(?:sh|py)\Z")
# lake, as a word or a variable holding it ($lake, ${LAKE}): not .lake/,
# lake_run, lake-x or an assignment lake=...
LAKE_WORD = re.compile(r"(?:(?<![\w./-])|(?<=[\w.-]/))(?:\$\{?)?(?:lake|LAKE)\}?(?![\w/=.-])")
MESSAGE_CMDS = {"echo", "printf", "fail", "pass", "skip", "expect", "die", "note", "warn", "log", "say", "ok", "bad"}
SH_WRAPPERS = {"env", "exec", "nice", "time", "then", "do", "else", "if", "elif", "while", "until", "!", "{"}
REDIRECT = re.compile(r"\d*(?:>>?|<<?|>&|<&|&>>?|>\|)\Z")
SPECIAL = re.compile(r"[$`*?\[\]{}~\\]")
NO_TARGET = ("env", "lean", "clean", "update", "--version", "version", "help")
CASE_ARM = re.compile(r"(?:(?<=\bin)|\A)[ \t]*\(?[^()\s;&|]*\)[ \t]*\Z")
RUN_SCRIPT = re.compile(r"""(?:(?:bash|sh|python3?|py|exec)[ \t]+(?:-\S+[ \t]+)*)?(["']?)((?:\$\{?\w+\}?/|[\w.-]+/)*[\w.-]+\.(?:sh|py))\1""")


# The crude detector (settled ruling 15): a deliberately simple superset
# match, independent of the scanner, over every script closure_auto reads.
# Each hit must be text the scanner classified (its spans), or match an
# allowlist entry (with its reason); any other hit fails the self-test.
# (A hyphen joins a word: lean-cc, lake-nogc are other names, not lean or lake.)
CRUDE = re.compile(r"(?<![\w-])(?:lake|lean|LAKE)(?![\w-])|\.lean\b|\bimport\b|LEAN_PATH")
CRUDE_ALLOW = [  # (the script it applies to, or None for any; the text; the reason)
    (None, re.compile(r"\.lake\b"), "Lake's build directory, by name: what reads it is classified where it runs"),
    (None, re.compile(r"\.lean-cc-"), "the prefix of lean-cc's scratch directories, not a Lean file"),
    (None, re.compile(r"#import <"), "a C preprocessor directive written to a C file"),
    (None, re.compile(r"\bimport(?=[,\"'])"), "the word import ending a quoted string or before a comma: no module follows it"),
    (None, re.compile(r"\blean\.h\b"), "Lean's C header, named in C text"),
    (RUNSH, re.compile(r"-u LEAN_PATH\b"), "lake_run's env -u: the variable unset, for Lake's own"),
    ("tests/driver/flags.sh", re.compile(r'"\$2\.sh"'), "flags.sh's readelf listing, a data file named $2.sh"),
    (RUNSH, re.compile(r'cp "\$plt/repo/"\*\.sh'), "the pipefail lint's fixture scripts copied: data"),
]
# A script named through a variable or a glob: a crude hit too.
VAR_SCRIPT = re.compile(r"(?:[*?}\]]|\$\{?\w+\}?)\.(?:sh|py)\b")


TOOL_AREAS = {"scripts", "tracker", "theorems", "pipefail"}
# The areas whose manifest entries take every file (no closure, nothing
# excluded but the documents): their blocks of tests/run.sh run only when
# they run, so closure_auto (every other area's) does not read them. The
# self-test checks the entries.
FULL_AREAS = {"scripts", "tracker", "theorems"}


def area_blocks(t, areas):
    """The spans of tests/run.sh's blocks (`if area ...; then` to its `fi`
    at the start of a line) whose areas are all AREAS."""
    out = []
    for m in re.finditer(r"^if area [^\n]*\n(?:.*\n)*?fi\b", t, re.M):
        names = set(re.findall(r"\barea ([a-z-]+)", t[m.start():t.find("\n", m.start())]))
        if names and names <= areas:
            out.append(m.span())
    return out


def tool_blocks(t):
    """The blocks that may run scripts/ tools (RUNSH_TOOLS)."""
    return area_blocks(t, TOOL_AREAS)


def runsh_scanned(t):
    """tests/run.sh's text as closure_auto reads it: FULL_AREAS' blocks
    blanked (lengths kept)."""
    for a, b in area_blocks(t, FULL_AREAS):
        t = t[:a] + re.sub(r"[^\n]", " ", t[a:b]) + t[b:]
    return t


def var_script_spans(p, t):
    """The variable or glob script names of T (VAR_SCRIPT) the scanner
    accounts for: under tests/ (outside tests/cerberus/), where every
    script is scanned; under scripts/ from tests/run.sh (RUNSH_TOOLS); or
    under $here, the directory of a script under tests/ that sets it from
    $0."""
    out = []
    t2 = t.replace("\\\n", "  ")
    code, _, docs, ok = shell_scan(t2) if not p.endswith(".py") else (None, None, None, False)
    here = p.startswith("tests/") and re.search(r'^[ \t]*here=\$\((?:cd "?)?\$\(dirname "\$0"\)', t, re.M)
    for m in VAR_SCRIPT.finditer(t):
        a = m.start()
        while a > 0 and (t[a - 1].isalnum() or t[a - 1] in "_./${}-\""):
            a -= 1
        x = t[a:m.end()].replace('"', "")
        x = re.sub(r"^\$\{?root\}?/", "", x)
        if (x.startswith("tests/") and not x.startswith("tests/cerberus/")) \
                or (p == RUNSH and x.startswith("scripts/") and any(u <= a < v for u, v in tool_blocks(t))) \
                or (here and re.match(r"\$\{?here\}?/[^/]*\Z", x)):
            out.append((a, m.end()))
        elif ok and code[m.start()] == "q":
            head = seg_head(t2, code, m.start(), m.start())[1]
            if head and head[0] in MESSAGE_CMDS:
                out.append((a, m.end()))  # named in a message
    return out
PY_HEREDOC = re.compile(r"\bpython3?\b(?:[^\n]|\\\n)*?\s-(?:\s(?:[^\n]|\\\n)*?)?<<-?[ \t]*(['\"])(\w+)\1[^\n]*\n(.*?)\n[ \t]*\2\n", re.S)
EXEC_HEADS = {"bash", "sh", "eval", "xargs", "command", "sudo", "nohup", "parallel", "find", "watch", "ssh", "script", "source", "."}
LEAN_WORD = re.compile(r"(?<![\w-])lean(?![\w-])")


def seg_head(t2, code, i, w0):
    """The command words before the word at W0 (I in it) of its simple
    command: assignments and SH_WRAPPERS dropped, a case pattern skipped."""
    ls = t2.rfind("\n", 0, i) + 1
    j = i
    while j > ls and code[j - 1] not in ";&|(\n`":
        j -= 1
    arm = CASE_ARM.search(code[j:w0])
    if arm and (arm.start() > 0 or j == ls or code[j - 1] in ";|"):
        j += arm.end()
    return j, [w for w in code[j:w0].split() if "=" not in w and w not in SH_WRAPPERS]


def lean_word_spans(p, t):
    """The `lean` words of the script T the scanner classifies: in a shell
    script, an argument of a command that does not run its arguments
    (EXEC_HEADS do), an assignment's value, or the command itself when it
    has a .lean operand (named: LEAN_PATH) or only --print-prefix,
    --githash, --version or --help; in Python, an identifier."""
    out = []
    if p.endswith(".py"):
        try:
            tree = ast.parse(t)
        except (SyntaxError, ValueError):
            return out
        offs = [0] + [i + 1 for i, c in enumerate(t) if c == "\n"]
        for node in ast.walk(tree):
            name = node.id if isinstance(node, ast.Name) else node.arg if isinstance(node, ast.arg) else None
            if name == "lean":
                a = offs[node.lineno - 1] + node.col_offset
                out.append((a, a + 4))
        return out
    t2 = t.replace("\\\n", "  ")
    code, _, docs, ok = shell_scan(t2)
    if not ok:
        return out
    for m in LEAN_WORD.finditer(t2):
        i = m.start()
        if code[i] == " " or docs[i] != " ":
            continue  # a comment, or a here-document's body: not classified here
        ls = t2.rfind("\n", 0, i) + 1
        le = t2.find("\n", i)
        le = len(t2) if le < 0 else le
        w0 = max(t2.rfind(" ", ls, i), t2.rfind("\t", ls, i)) + 1
        if "=" in t2[w0:i]:
            out.append(m.span())  # an assignment's value
            continue
        j, head = seg_head(t2, code, i, w0)
        lake_env = len(head) == 1 and re.fullmatch(r"(?:\S*/)?lake|\$\{?lake\}?|\$\{?LAKE\}?|q+", head[0]) and \
            LAKE_WORD.search(t2[j:w0])  # lake env lean, lake lean: lean is the command run
        if head and not (head[0] == "timeout" and len(head) == 2) and not lake_env:
            runs_args = head[0] in EXEC_HEADS or posixpath.basename(head[0]) in EXEC_HEADS
            if head[0] == "find":
                runs_args = bool(re.search(r"\s-(?:exec|execdir|ok|okdir)\b", t2[j:le]))
            if not runs_args:
                out.append(m.span())  # an argument of a command that does not run it
            continue
        k = i
        while k < le and code[k] not in ";&|)`\n":
            k += 1
        rest = t2[m.end():k]
        if LEAN_PATH.search(rest) or re.fullmatch(r"(?:\s+--(?:print-prefix|githash|version|help))+\s*(?:\d?>\S*\s*)*", rest):
            out.append(m.span())  # lean on a named file, or asked only for its configuration
    return out


def comment_spans(p, t):
    """(start, end) of each comment of the script T (shell `#`, Python tokens)."""
    out = []
    if p.endswith(".py"):
        import io
        import tokenize
        try:
            offs = [0] + [i + 1 for i, c in enumerate(t) if c == "\n"]
            for tok in tokenize.generate_tokens(io.StringIO(t).readline):
                if tok.type == tokenize.COMMENT:
                    a = offs[tok.start[0] - 1] + tok.start[1]
                    out.append((a, a + len(tok.string)))
        except (tokenize.TokenError, IndentationError, SyntaxError):
            pass
        return out
    code, _, docs, ok = shell_scan(t.replace("\\\n", "  "))
    if not ok:
        return out
    for m in re.finditer(r"(?:^|(?<=[ \t;&|(]))#[^\n]*", t, re.M):
        if code[m.start()] == " " and docs[m.start()] == " ":
            out.append(m.span())
    return out


# Mentions of a script that are data, not followed: (the mentioning
# script, a regex for the text holding them, the reason). Kept small; the
# self-test checks each still matches.
MENTION_ALLOW = [
    ("tests/bench-smoke.sh", re.compile(r"for f in bench/fetch\.sh [^;]*; do\n[ \t]*mode=\$\(git ls-files -s -- \"\$f\""),
     "the entry points' file modes are checked; none is run"),
]


def script_mentions(t, names, skip):
    """Each mention in T of a script named NAMES (basenames): (span, path
    as written, with any directory before it), outside the spans SKIP
    (comments)."""
    if not names:
        return []
    rx = re.compile(r"[\w./${}-]*?(?<![\w.-])(?:" + "|".join(re.escape(n) for n in sorted(names, key=len, reverse=True))
                    + r")(?![\w-])")
    return [(m.span(), m.group(0)) for m in rx.finditer(t) if not any(x <= m.start() < y for x, y in skip)]


def resolve_mention(x, tree):
    """The tracked scripts a mention X may name: X itself (variables before
    it dropped, dot segments resolved), else those it ends, else those
    with its basename (a variable in X: by basename)."""
    x = re.sub(r"^(?:\$\{?\w+\}?/)+", "", x)
    if "$" in x or "{" in x:
        x = posixpath.basename(x)
    x = posixpath.normpath(x)
    hit = [f for f in tree if f == x or f.endswith("/" + x)]
    return hit or [f for f in tree if posixpath.basename(f) == posixpath.basename(x)]


def unclassified_hits(repo, graph, helpers):
    """The crude detector: (hits, used, others). HITS are its hits in the
    scripts closure_auto reads that neither the scanner classified nor
    CRUDE_ALLOW admits: [(rev, path, line number, hit, line)], and each
    helper edge auto_roots skipped other than tests/run.sh's to a tool's
    unit test. USED are the CRUDE_ALLOW reasons that admitted a hit.
    OTHERS are the other tracked scripts and workflows, each with why
    closure_auto does not read it. HELPERS are the script names
    (basenames) whose mention is a hit too."""
    trace = {}
    auto_roots(repo, graph, trace)
    skipped = trace.pop("skipped", [])
    hit_rx = re.compile(CRUDE.pattern + "|" + VAR_SCRIPT.pattern + ("|" + "|".join(r"(?<![\w.-])" + re.escape(h) + r"(?![\w-])"
                                                         for h in sorted(helpers)) if helpers else ""))
    mods = set(graph.files)
    out, used = [], set()
    for r, p, f in skipped:
        if not (p == RUNSH and re.fullmatch(r"tests/(?:[^/]*_test|workflow_check)\.py", f)):
            out.append((r, p, 0, f, f"followed no further: {f} (SCRIPT_FILE excludes it)"))
    for (r, p), spans in sorted(trace.items()):
        t = repo.show(r, p) or ""
        if p == RUNSH:
            spans = list(spans) + area_blocks(t, FULL_AREAS)  # read by no closure (FULL_AREAS)
            t = runsh_scanned(t)
        tree = repo.tree(r)
        allf = {f for f in tree if f.endswith(".lean")}
        sp = list(spans) + comment_spans(p, t)
        for m in EMBEDDED_IMPORT.finditer(t):
            try:
                imps, end = header(t, m.start(), lean=False)
            except ScanError:
                imps, end = None, m.start()
            if imps is not None and end > m.start():
                sp.append((m.start(), end))  # the header as far as it was read
        sp += [m.span() for m in IMPORT_WORD.finditer(t)]
        sp += [m.span() for m in MODULE_WORD.finditer(t) if m.group(0) in mods]
        sp += [span for span, _, kind in lean_paths(p, t, tree, allf) if kind is not None]
        sp += [span for span, _ in script_mentions(t, helpers, [])]  # followed, or excluded with a reason
        sp += lean_word_spans(p, t) + var_script_spans(p, t)
        if not p.endswith(".py"):  # a Python program in a quoted here-document: read as Python
            for m in PY_HEREDOC.finditer(t):
                body, at, bsp = m.group(3), m.start(3), []
                lake_uses_py(body, bsp)
                sp += [(at + x, at + y) for x, y in bsp + lean_word_spans("heredoc.py", body)]
        for m in hit_rx.finditer(t):
            a, b = m.span()
            if any(x <= a and b <= y for x, y in sp):
                continue
            ls = t.rfind("\n", 0, a) + 1
            le = t.find("\n", a)
            line = t[ls:le if le >= 0 else len(t)]
            why = next((why for q, rx, why in CRUDE_ALLOW if q in (None, p)
                        for x in rx.finditer(line) if x.start() <= a - ls and b - ls <= x.end()), None)
            if why is not None:
                used.add(why)
                continue
            out.append((r, p, t.count("\n", 0, a) + 1, m.group(0), line.strip()))
    others = {}
    scanned = {p for _, p in trace}
    for r in graph.revs:
        for f in repo.tree(r):
            if f in scanned or f in others or not (f.endswith((".sh", ".py")) or f.startswith(".github/workflows/")):
                continue
            others[f] = ("a workflow: CI runs it, no area does" if f.startswith(".github/") else
                         "excluded (SCRIPT_FILE): a tool's unit test, or tests/cerberus/" if f.startswith("tests/") else
                         "mentioned by no script closure_auto reads (tests/run.sh's scripts/ tools: RUNSH_TOOLS)")
    return out, used, others



def lake_argv(words):
    """What `lake WORDS...` builds: ("build", TARGETS), ("exe", [NAME]),
    ("none", []) for a subcommand that builds no target (env, lean, clean
    and the like: a .lean path is read separately), or None if this
    cannot be read (another directory or lakefile, a word holding an
    expansion, an unknown subcommand)."""
    i, sub, args = 0, None, []
    while i < len(words):
        w = words[i]
        if REDIRECT.match(w):
            i += 2
            continue
        if w.isdigit() and i + 1 < len(words) and REDIRECT.match(words[i + 1]):
            i += 1
            continue
        if w in (";", "&", "|", "&&", "||", "(", ")"):
            break
        if sub is None:
            if w in ("-d", "--dir"):
                if i + 1 >= len(words) or words[i + 1] not in ("$root", "${root}"):
                    return None
                i += 2
                continue
            if w.startswith(("-d", "--dir", "-f", "--file", "-R", "--reconfigure", "-K")):
                return None
            if w.startswith("-"):
                i += 1
                continue
            if SPECIAL.search(w):
                return None
            sub = w
            if sub in NO_TARGET:
                return ("none", [])
        elif not w.startswith("-"):
            if SPECIAL.search(w):
                return None
            args.append(w)
        i += 1
    if sub is None or sub == "build":
        return ("build", args)
    if sub == "exe" and args:
        return ("exe", args[:1])
    return None


def shell_words(seg):
    """SEG split as the shell would (quotes removed), or None."""
    try:
        lx = shlex.shlex(seg, posix=True, punctuation_chars=";&|()<>")
        lx.whitespace_split = True
        return list(lx)
    except ValueError:
        return None


def lake_uses_sh(path, t, spans=None):
    """The `lake` invocations of the shell script T, each lake_argv's
    answer, and the scripts it runs (paths as written), or None if one
    cannot be read: a `lake` (or $lake) in code that is not a plain
    command this reads, in quoted text other than a message's, in a
    here-document a substitution expands, or in a quoted here-document.
    SPANS, if given, gets the (start, end) of the text each occurrence it
    classified covers (a command read, a message, a comment, a run), for
    the crude detector (unclassified_hits)."""
    spans = [] if spans is None else spans
    t = t.replace("\\\n", "  ")
    code, _, docs, ok = shell_scan(t)
    if not ok:
        return None
    lake_run_ok = path == RUNSH and len(re.findall(r"\blake_run\(\)", t)) == 1 and re.search(
        r'^[ \t]*lake_run\(\) \{\n[ \t]*lake_bg env -C "\$lk/pkg" ', t, re.M)
    uses, runs = [], []
    for m in RUN_SCRIPT.finditer(t):
        i = m.start()
        if code[i] == " " or (i and (t[i - 1].isalnum() or t[i - 1] in "_/.$-")):
            spans.append(m.span())
            continue  # a comment or here-document, or inside a longer word
        j = i
        while j > 0 and code[j - 1] not in ";&|(\n`":
            j -= 1
        head = [w for w in code[j:i].split() if "=" not in w and w not in SH_WRAPPERS]
        if not head or (head[0] == "timeout" and len(head) == 2):
            runs.append(m.group(2))  # run as a command (with bash, sh or python, or itself)
            spans.append(m.span())
        elif head[0] in MESSAGE_CMDS:
            spans.append(m.span())  # named in a message
    for m in LAKE_WORD.finditer(t):
        i = m.start()
        ls = t.rfind("\n", 0, i) + 1
        le = t.find("\n", i)
        le = len(t) if le < 0 else le
        if code[i] == " " and docs[i] == " ":
            if any(t[x] == "#" and code[x] == " " for x in range(ls, i)):
                spans.append(m.span())
                continue  # a comment
            return None  # a quoted here-document's body: data, unless something runs it
        if docs[i] != " ":
            if "$(" in t[ls:i] or "`" in t[ls:i]:
                return None
            spans.append(m.span())
            continue  # an expanding here-document's text
        i0 = i - len(re.search(r"[\w./-]*$", t[ls:i]).group(0))  # the word's start: /usr/bin/lake
        j = i0
        while j > ls and code[j - 1] not in ";&|(\n`":
            j -= 1
        arm = CASE_ARM.search(code[j:i0])  # a case pattern's `)`: after `in`, or opening a segment after ;; or |
        if arm and (arm.start() > 0 or j == ls or code[j - 1] in ";|"):
            j += arm.end()
        k = i
        while k < le and code[k] not in ";&|)`\n":
            k += 1
        if k < le and code[k] == "`":
            return None  # a backtick substitution in its words, or around it
        qcmd = code[i0] == "q" and i0 > j and t[i0 - 1] in "\"'"  # a quoted word: "$lake", say
        head = [w for w in code[j:i0 - 1 if qcmd else i0].split() if "=" not in w and w not in SH_WRAPPERS]
        if code[i] == "q" and not (qcmd and not head and m.group(0).startswith("$")):
            words = code[j:i].split()
            cmd = next((w for w in words if "=" not in w and w not in SH_WRAPPERS), None)
            if cmd in MESSAGE_CMDS or (path == RUNSH and re.match(r'[ \t]*"[a-z-]+: ', t[ls:])):
                spans.append((m.start(), k))
                continue  # a message, or an area_list item
            return None
        if head in (["command", "-v"], ["area"]):
            spans.append(m.span())
            continue
        if head == ["lake_run"] and lake_run_ok:
            argv = shell_words(t[i:k])
            if argv is None or any(w.startswith(("-d", "--dir", "-f", "--file")) for w in argv):
                return None
            spans.append((j, k))
            continue  # the lake area's scratch package
        if head and not (head[0] == "timeout" and len(head) == 2):
            return None  # lake as an argument of another command
        start = i0 - 1 if qcmd else i0
        argv = shell_words(t[start:k])
        if not argv or posixpath.basename(argv[0]) not in ("lake", "$lake", "${lake}", "$LAKE", "${LAKE}"):
            return None
        r = lake_argv(argv[1:])
        if r is None:
            return None
        uses.append(r)
        if r[0] == "none":  # lake env CMD, lake lean FILE: only lake and its subcommand; what it runs is read apart
            sub = re.match(r"(?:\s+(?:-[dfR]\s+\S+|-\S+))*\s+\S+", t[m.end():k])
            spans.append((j, m.end() + (sub.end() if sub else 0)))
        else:
            spans.append((j, k))
    return uses, runs


def _const(node):
    if isinstance(node, ast.Constant) and isinstance(node.value, str):
        return node.value
    if sys.version_info < (3, 8) and isinstance(node, getattr(ast, "Str")):
        return node.s
    return None


PROC_CALLS = {"run", "Popen", "call", "check_call", "check_output", "getoutput", "getstatusoutput", "system", "popen",
              "split", "execv", "execvp", "execl", "execlp", "spawnv", "spawnvp", "create_subprocess_exec",
              "create_subprocess_shell"}


def py_lines(t, node):
    """The (start, end) offsets in T of NODE (its lines, where Python, 3.7,
    gives no end column: the detector's check needs 3.8)."""
    offs = [0] + [i + 1 for i, c in enumerate(t) if c == "\n"] + [len(t) + 1]
    if getattr(node, "end_col_offset", None) is not None:
        return offs[node.lineno - 1] + node.col_offset, offs[node.end_lineno - 1] + node.end_col_offset
    a, b = node.lineno, getattr(node, "end_lineno", None) or node.lineno
    return offs[a - 1], offs[min(b, len(offs) - 1)] - 1


def lake_uses_py(t, spans=None):
    """The `lake` invocations of the Python script T: each argument vector
    of string literals whose first is "lake" (lake_argv's answer), or None
    if one cannot be read: such a vector extended or with another element,
    a "lake" literal anywhere else, or a string naming lake that a process
    call (subprocess, os, shlex.split) takes. Other strings (messages,
    docstrings) are no command. SPANS, as for lake_uses_sh: the lines of
    each vector read, each other string naming lake, and each import
    statement (Python's, not Lean's)."""
    spans = [] if spans is None else spans
    try:
        tree = ast.parse(t)
    except (SyntaxError, ValueError):
        return None
    parent = {}
    for node in ast.walk(tree):
        for c in ast.iter_child_nodes(node):
            parent[id(c)] = node
    uses, vec = [], set()
    for node in ast.walk(tree):
        if isinstance(node, (ast.List, ast.Tuple)) and node.elts and _const(node.elts[0]) == "lake":
            vals = [_const(e) for e in node.elts]
            up = parent.get(id(node))
            r = None if any(v is None for v in vals) or isinstance(up, (ast.BinOp, ast.AugAssign, ast.Starred)) \
                else lake_argv(vals[1:])
            if r is None:
                return None
            uses.append(r)
            vec.add(id(node.elts[0]))
            spans.append(py_lines(t, node))
        elif isinstance(node, (ast.Import, ast.ImportFrom)):
            spans.append(py_lines(t, node))
    for node in ast.walk(tree):
        v = _const(node)
        if v is None or id(node) in vec or not LAKE_WORD.search(v):
            continue
        if v.strip() == "lake":
            return None
        up, argv = parent.get(id(node)), True
        while up is not None and not isinstance(up, ast.Call) and not isinstance(up, ast.stmt):
            argv = argv and isinstance(up, (ast.List, ast.Tuple))
            up = parent.get(id(up))
        if isinstance(up, ast.Call):
            f = up.func
            name = f.attr if isinstance(f, ast.Attribute) else f.id if isinstance(f, ast.Name) else None
            if name in PROC_CALLS:
                return None
        if not (argv and isinstance(up, (ast.Assign, ast.AnnAssign))):
            spans.append(py_lines(t, node))  # a string naming lake that no process takes, not bound as a command: data
    for node in ast.walk(tree):
        if (_const(node) is None and not isinstance(node, ast.JoinedStr)) or id(node) in vec:
            continue
        up, argv = parent.get(id(node)), True
        while up is not None and not isinstance(up, ast.Call) and not isinstance(up, ast.stmt):
            argv = argv and isinstance(up, (ast.List, ast.Tuple))
            up = parent.get(id(up))
        f = up.func if isinstance(up, ast.Call) else None
        name = f.attr if isinstance(f, ast.Attribute) else f.id if isinstance(f, ast.Name) else None
        if name not in PROC_CALLS and not (argv and isinstance(up, (ast.Assign, ast.AnnAssign))):
            spans.append(py_lines(t, node))  # a string no process call takes, not bound as a command: data
    return uses, []


# Variables the scanner knows hold scratch paths though no assignment
# shows it: (script, variable, reason).
SCRATCH_PARAMS = [("tests/run.sh", "lk", "lake_fixture's parameter: the lake area's scratch package, under $out")]


def scratch_vars(p, t, tree):
    """The variables of script P (text T) that hold scratch paths: every
    assignment of each is a mktemp, or a path under another one or under
    $root/tests/out (untracked: the harness's own output), or SCRATCH_PARAMS
    names it."""
    assigns = {}
    for m in re.finditer(r"^[ \t]*(?:local[ \t]+|export[ \t]+)?(\w+)=(\S*)", t, re.M):
        assigns.setdefault(m.group(1), []).append(m.group(2).strip('"\''))
    out_tracked = any(f.startswith("tests/out/") for f in tree)
    known = {v for q, v, _ in SCRATCH_PARAMS if q == p}
    changed = True
    while changed:
        changed = False
        for v, vals in assigns.items():
            if v in known:
                continue

            def scratch(x):
                if x.startswith("$(mktemp"):
                    return True
                m = re.match(r"\$\{?(\w+)\}?(?:/|\Z)", x)
                if m and m.group(1) in known:
                    return True
                return not out_tracked and re.match(r"\$\{?root\}?/tests/out(?:/|\Z)", x) is not None
            if all(scratch(x) for x in vals):
                known.add(v)
                changed = True
    return known


def lean_paths(p, t, tree, allf):
    """Each .lean path script P (text T) names: (span, files, kind), kind
    "file" (FILES: what it resolves to: exactly, else the files it ends,
    else those with its basename), "scratch" (under a scratch variable, or
    a name the script writes itself) or None (this cannot tell: closure_auto
    takes every module, and the crude detector does not credit it)."""
    sv = scratch_vars(p, t, tree)
    here = posixpath.dirname(p) if re.search(r'^[ \t]*here=\$\((?:cd "?)?\$\(dirname "\$0"\)', t, re.M) else None
    out = []
    for m in LEAN_PATH.finditer(t):
        n = m.group(1) or m.group(2)
        span = m.span(1) if m.group(1) is not None else m.span(2)
        pre = re.match(r"(?:\$\{?\w+\}?/)*", n).group(0)
        vs = re.findall(r"\$\{?(\w+)\}?/", pre)
        rest = n[len(pre):]
        if posixpath.basename(rest) == ".lean":
            out.append((span, set(), "scratch"))  # the suffix alone (f.endswith(".lean")): no file
            continue
        if re.search(r"\s", rest) and m.group(1) is not None:
            last = re.search(r"[\w./-]+\.lean\Z", rest)  # a message ending in a name: the name
            if last and not any(f == rest or f.endswith("/" + rest) for f in allf):
                span, rest, pre, vs = (span[0] + last.start(), span[1]), last.group(0), "", []
        if vs and vs[0] in sv:
            out.append((span, set(), "scratch"))
            continue
        if vs and vs[0] == "here" and here is not None and len(vs) == 1:
            rest = posixpath.join(here, rest)
        elif vs and vs[0] not in ("root",):
            out.append((span, set(), None))
            continue
        if re.search(r"\$|`|\{", rest):  # a substitution in the name: every tracked file it can be
            wild = re.compile(r"(?:\A|.*/)" + "".join("[^/]*" if part.startswith(("$", "`", "{")) else re.escape(part)
                                                      for part in re.split(r"(\$\{?\w+\}?|\$\([^)]*\)|`[^`]*`|\{[^}]*\})", rest)
                                                      if part) + r"\Z")
            hit = {f for f in allf if wild.match(f)}
            out.append((span, hit, "file" if hit else None))
            continue
        rest = posixpath.normpath(rest)
        hit = {f for f in allf if f == rest or f.endswith("/" + rest)} or {
            f for f in allf if posixpath.basename(f) == posixpath.basename(rest)}
        if hit:
            out.append((span, hit, "file"))
        elif re.search(r">[ \t]*[\"']?(?:\./)?" + re.escape(posixpath.basename(rest)) + r"\b", t):
            out.append((span, set(), "scratch"))  # a file the script writes itself
        else:
            out.append((span, set(), None))
    return out


def auto_roots(repo, graph, trace=None):
    """For `closure_auto`: (roots, files). The roots are every executable's
    root; the imports of the .lean files under tests/ and scripts/, of the
    .lean files a test script names by path, and of Lean text embedded in
    a script (read as a header from each line starting `module` or an
    import, and each `import M` a script writes; every module if it cannot
    be read); every module a script names; and what each `lake`
    invocation of a test script builds (lake_uses_sh, lake_uses_py): a
    target's roots (every module, for a library with `globs`), a module
    (`+M`, whatever target has its name), the `defaultTargets` for a bare
    build, an executable's root for `lake exe`, and every module for an
    invocation or a word it cannot read. A test script is a .sh or .py
    file under tests/, run.sh included, but not the tools' unit tests or
    tests/cerberus/; and, followed from those, every tracked script one
    mentions outside its comments (a superset of what it runs: by path, or
    by name where the path holds a variable), but for MENTION_ALLOW's data
    mentions and tests/run.sh's mentions of scripts/ (RUNSH_TOOLS). The
    crude detector (unclassified_hits) checks the scan against the text. The files are the .lean files a script
    names by path (quoted or not, dot segments resolved; a name relative
    to the repository that no file has is matched by its last component;
    one under another variable, $work/Main.lean say, is a scratch file)."""
    roots, named = set(), set()
    mods = set(graph.files)
    for r, lf in zip(graph.revs, graph.lake):
        allf = {f for f in repo.tree(r) if f.endswith(".lean")}
        targets = target_roots(lf)
        globbed = {target_name(t.get("name")) for t in targets_of(lf, "lean_lib") if "globs" in t}
        defaults = lf.get("defaultTargets") if lf is not None else None
        if isinstance(defaults, list) and all(isinstance(d, str) for d in defaults):
            bare = set()
            for d in map(target_name, defaults):
                if d in globbed or (d not in targets and d not in mods):
                    bare = set(mods)
                    break
                bare.update(targets.get(d, [d]))
        else:
            bare = set(mods)  # Lake's defaults when the list is absent: not followed here
        for t in targets_of(lf, "lean_exe"):
            roots.update(targets.get(t.get("name"), []))
        if lf is None:
            roots |= mods
        tree = repo.tree(r)
        lean = [(p, o) for p, (mode, o) in tree.items() if p.endswith(".lean") and p.startswith(("tests/", "scripts/"))]
        for t in repo.blobs([o for _, o in lean]):
            imps = imports_of(t)
            roots |= mods if imps is None else set(imps)
        script_files = [f for f, (mode, o) in tree.items() if f.endswith((".sh", ".py"))]
        script_names = {posixpath.basename(f) for f in script_files}
        queue = [p for p in tree if SCRIPT_FILE.match(p)]
        seen = set(queue)
        while queue:
            p = queue.pop()
            t = repo.show(r, p) or ""
            if p == RUNSH:
                t = runsh_scanned(t)
            sp = [] if trace is None else trace.setdefault((r, p), [])
            got = lake_uses_py(t, sp) if p.endswith(".py") else lake_uses_sh(p, t, sp)
            if got is None:
                roots |= mods
                got = ([], [])
            uses, runs = got
            for kind, words in uses:
                if kind == "build" and not words:
                    roots |= bare
                for w in words:
                    if kind == "exe":
                        w = target_name(w)
                        roots |= set(targets[w]) if w in targets else mods
                        continue
                    if w.startswith("+"):  # a module, whatever target has its name
                        w = target_name(w[1:].split(":")[0])
                        roots |= {w} if w in mods else mods
                        continue
                    w = target_name(w.split(":")[0])
                    if w in globbed:
                        roots |= mods
                    elif w in targets:
                        roots.update(targets[w])
                    elif w in mods:
                        roots.add(w)
                    else:
                        roots |= mods  # a word this scan cannot classify
            # Every script a script mentions (outside comments) is followed:
            # a run, a source, a wrapper function, an option naming it, a
            # link to it (a superset of what runs).
            data = [m.span() for q, rx, _ in MENTION_ALLOW if q == p for m in rx.finditer(t)]
            for (a, b), x in script_mentions(t, script_names, comment_spans(p, t) + data):
                for f in resolve_mention(x, script_files):
                    if p == RUNSH and f.startswith("scripts/"):
                        continue  # the scripts, tracker, theorems and pipefail blocks' tools (RUNSH_TOOLS)
                    if f.startswith("tests/") and not SCRIPT_FILE.match(f):
                        if trace is not None:
                            trace.setdefault("skipped", []).append((r, p, f))
                        continue  # a tool's unit test, or tests/cerberus/ (SCRIPT_FILE)
                    if f not in seen:
                        seen.add(f)
                        queue.append(f)
            for m in EMBEDDED_IMPORT.finditer(t):
                try:
                    imps, _ = header(t, m.start(), lean=False)
                except ScanError:
                    imps = None
                roots |= mods if imps is None else set(imps)
            roots.update(w for w in MODULE_WORD.findall(t) if w in mods)
            roots.update(name_parts(w) for w in IMPORT_WORD.findall(t))  # a header written by printf, say
            for _, hit, kind in lean_paths(p, t, tree, allf):
                if kind is None:
                    roots |= mods  # a .lean path this cannot resolve
                named |= hit
    files = set(named)
    if files:
        for r in graph.revs:
            tree = repo.tree(r)
            ent = [tree[f][1] for f in files if f in tree]
            for t in repo.blobs(ent):
                imps = imports_of(t)
                roots |= mods if imps is None else set(imps)
    return roots, files


# --- Shell scripts -------------------------------------------------------------

def shell_scan(text):
    """(code, kept, docs, ok) for the shell script TEXT, each the same length
    as TEXT with its line breaks: CODE keeps what the shell runs as code (at
    the top or inside a command substitution), quoted text as `q`, comments
    and here-document bodies as blanks; KEPT is TEXT with its comments and
    the bodies of quoted here-documents (<<'X', <<"X") blanked; DOCS is the
    bodies of unquoted here-documents, which the shell expands, and blanks
    elsewhere. OK is false if a quote, substitution or here-document is
    left open, or a line opens two here-documents."""
    code, kept, docs = list(text), list(text), [c if c == "\n" else " " for c in text]
    stack, pending, doc, i, n, ok = [], [], None, 0, len(text), True
    line_start = True
    while i < n:
        if line_start and doc is not None:
            j = text.find("\n", i)
            j = n if j < 0 else j
            l = text[i:j]
            if (l.lstrip("\t") if doc[1] else l) == doc[0]:
                doc = None
                for k in range(i, j):
                    code[k] = kept[k] = " "
            else:
                for k in range(i, j):
                    code[k] = " "
                    if doc[2]:
                        kept[k] = " "
                    else:
                        docs[k] = text[k]
            i = j
            line_start = False
            continue
        line_start = False
        c = text[i]
        if c == "\n":
            line_start = True
            if pending and (not stack or isinstance(stack[-1], list)):
                doc = pending.pop(0)
                if pending:
                    ok = False
            i += 1
            continue
        top = stack[-1] if stack else None
        if top == "'":
            code[i] = "q"
            if c == "'":
                stack.pop()
            i += 1
        elif top == "$'":
            code[i] = "q"
            if c == "\\":
                if i + 1 < n:
                    code[i + 1] = "q"
                i += 2
                continue
            if c == "'":
                stack.pop()
            i += 1
        elif top == "`":
            if c == "\\":
                i += 2
                continue
            if c == "`":
                stack.pop()
            i += 1
        elif top == '"':
            if c == "\\":
                code[i] = "q"
                if i + 1 < n and text[i + 1] != "\n":
                    code[i + 1] = "q"
                i += 2
            elif c == '"':
                code[i] = "q"
                stack.pop()
                i += 1
            elif text.startswith("$(", i):
                stack.append(["(", 0, 0])
                i += 2
            elif c == "`":
                stack.append("`")
                i += 1
            else:
                code[i] = "q"
                i += 1
        else:
            sub = isinstance(top, list)
            if text.startswith("$'", i):
                code[i] = code[i + 1] = "q"
                stack.append("$'")
                i += 2
            elif c in "'\"":
                code[i] = "q"
                stack.append(c)
                i += 1
            elif c == "`":
                stack.append("`")
                i += 1
            elif c == "\\":
                i += 2
            elif c == "#" and (i == 0 or text[i - 1] in " \t\n;&|()"):
                j = text.find("\n", i)
                j = n if j < 0 else j
                for k in range(i, j):
                    code[k] = kept[k] = " "
                i = j
            elif text.startswith("$((", i) or (text.startswith("((", i) and (i == 0 or text[i - 1] in " \t\n;&|(")):
                # arithmetic: its << is a shift, not a here-document
                j, d = i + (3 if text[i] == "$" else 2), 2
                while j < n and d:
                    d += {"(": 1, ")": -1}.get(text[j], 0)
                    j += 1
                if d:
                    ok = False
                i = j
            elif text.startswith("$(", i):
                stack.append(["(", 0, 0])
                i += 2
            elif text.startswith("${", i):
                j = text.find("}", i)
                i = n if j < 0 else j + 1
            elif sub and text.startswith(("case", "esac"), i) and (i == 0 or not (text[i - 1].isalnum() or text[i - 1] in "_-")) \
                    and not (i + 4 < n and (text[i + 4].isalnum() or text[i + 4] in "_-")):
                top[2] += 1 if text.startswith("case", i) else -1 if top[2] else 0
                i += 4
            elif sub and c == "(":
                top[1] += 1
                i += 1
            elif sub and c == ")":
                if top[1]:
                    top[1] -= 1
                elif not top[2]:
                    stack.pop()
                i += 1  # with a case open in the substitution: an arm's )
            elif text.startswith("<<<", i):
                i += 3
            elif text.startswith("<<", i):
                m = re.match(r"<<(-?)[ \t]*(?:'([^'\n]*)'|\"([^\"\n]*)\"|([\w.-]+))", text[i:])
                if m:
                    quoted = m.group(4) is None
                    pending.append((m.group(4) if not quoted else (m.group(2) if m.group(2) is not None else m.group(3)),
                                    bool(m.group(1)), quoted))
                    i += m.end()
                else:
                    i += 2
            else:
                i += 1
    if stack or doc is not None or pending:
        ok = False
    return "".join(code), "".join(kept), "".join(docs), ok


# --- Inputs ------------------------------------------------------------------

class Side:
    """One side's change, BASE..TIP, with what the rules need of it. EXTRA
    are paths counted as changed by hand (R1) or carried by a rename."""

    def __init__(self, repo, base, tip, graph, areas, extra=()):
        self.repo, self.base, self.tip, self.graph, self.areas = repo, base, tip, graph, list(areas)
        self.extra = set(extra)
        self.files = sorted(set(repo.changed(base, tip)) | self.extra)
        self._links = None

    def inputs(self, mans, kind, name):
        """The files of this side that are inputs of NAME under any manifest version of MANS."""
        ents = [m[kind][name] for m in mans if name in m[kind]]
        return [f for f in self.files if any(self.counts(e, kind, name, f) for e in ents)]

    def counts(self, e, kind, name, f):
        rx = e["rx"]
        if self.symlinked(f) or posixpath.basename(f) == ".gitattributes":
            return True  # a link can lead anywhere; attributes change the bytes a checkout holds
        if kind == "area" and f == RUNSH:
            return True
        ok = any(r.match(f) for r in rx["include"]) or (
            any(r.match(f) for r in rx["paths"]) and not any(r.match(f) for r in rx["exclude"]))
        if not ok:
            return False
        if f.endswith(".lean"):
            if any(e.get(k) for k in CLOSURE_KEYS) and not any(r.match(f) for r in rx["lean_paths"]) \
                    and f not in self.closure(e):
                return False
        return True

    def symlinked(self, f):
        """Every path, if the tree has a symbolic link at any
        revision (a link can lead anywhere; the repository has none)."""
        if self._links is None:
            self._links = any(mode == "120000" for r in self.graph.revs for mode, o in self.repo.tree(r).values())
        return self._links

    def closure(self, e):
        key = json.dumps([e.get(k) for k in CLOSURE_KEYS])
        if key not in self.graph.closures:
            roots, files = {module_name(x) for x in e.get("closure", [])}, set()
            for r, lf in zip(self.graph.revs, self.graph.lake):
                targets = target_roots(lf)
                globbed = {target_name(t.get("name")) for t in targets_of(lf, "lean_lib") if "globs" in t}
                for lst in e.get("closure_lists", []):
                    for l in (self.repo.show(r, lst) or "").splitlines():
                        l = l.strip()
                        if l and not l.startswith("#"):
                            w = target_name(l.split()[0])
                            roots.add(module_name(w))  # a module, and what `lake build W` builds if W names a target
                            roots |= set(self.graph.files) if w in globbed or lf is None else set(targets.get(w, []))
                for p, (mode, o) in self.repo.tree(r).items():
                    if any(rx.match(p) for rx in e["rx"]["closure_files"]):
                        imps = imports_of(self.repo.blobs([o])[0])
                        roots |= set(self.graph.files) if imps is None else set(imps)
                        files.add(p)
            if e.get("closure_auto"):
                ar, af = auto_roots(self.repo, self.graph)
                roots |= ar
                files |= af
            if None in roots:  # a root this cannot read as a name: every module
                roots = set(self.graph.files)
            self.graph.closures[key] = self.graph.closure(roots) | files
        return self.graph.closures[key]


def requires(repo, r):
    """lakefile.toml's [[require]] entries at R, normalised, or a marker
    that they cannot be compared (no TOML reader, or not TOML)."""
    s = repo.show(r, "lakefile.toml")
    if s is None:
        return "absent"
    lf = lakefile(s)
    if lf is None:
        return ("unreadable", s)
    return json.dumps(lf.get("require", []), sort_keys=True, default=str)


def pins(repo, base, revs):
    """The pins that differ from BASE at some revision of REVS (R0)."""
    out = set()
    tb = repo.tree(base)
    for r in [base] + list(revs):
        out.update(f + " (a link)" for f in PIN_FILES + ("lakefile.toml",) if repo.tree(r).get(f, ("",))[0] == "120000")
    for r in revs:
        t = repo.tree(r)
        out.update(f for f in PIN_FILES if t.get(f) != tb.get(f))
        if t.get("lakefile.toml") != tb.get("lakefile.toml"):
            rb, rr = requires(repo, base), requires(repo, r)
            if rb != rr or isinstance(rb, tuple):
                out.add("lakefile.toml ([[require]])")
    return sorted(out)


# --- The commands ------------------------------------------------------------

def kind_of(mans, name):
    for kind in ("check", "area"):
        if any(name in m[kind] for m in mans):
            return kind
    raise PlanError(f"unknown check or area {name!r}")


def all_areas(mans):
    return list(dict.fromkeys(a for man in mans for a in man["area"]))


def cmd_changed(repo, man_path, name, base, head, out=sys.stdout):
    b, h = repo.rev(base), repo.rev(head)
    mans = manifests(repo, [b, h], man_path)
    kind = kind_of(mans, name)
    hits = Side(repo, b, h, Graph(repo, [b, h]), all_areas(mans)).inputs(mans, kind, name)
    print("\n".join(hits) if hits else "none", file=out)
    return 0 if hits else 1


def merge_of(repo, head, main, merge):
    """(E, both): the tree of the merge (MERGE's, or git's own merge of HEAD
    and MAIN when MERGE is None, which must then be clean; HEAD's
    attributes in either case), and the paths R1 counts on both sides:
    those in which MERGE differs from git's own merge, or None when git's
    merge conflicts (then every path either side or the merge changed)."""
    if merge is not None:
        parents = text(git(repo.path, "rev-list", "--parents", "-n", "1", merge).stdout).split()[1:]
        if parents != [head, main]:
            raise PlanError(f"--merge {merge[:12]} is not a merge of HEAD and MAIN (its parents: "
                            f"{' '.join(p[:12] for p in parents) or 'none'})")
    if merge is None:
        drivers = text(git(repo.path, "config", "--get-regexp", r"^merge\..*\.driver$", ok=(0, 1)).stdout).strip()
        if drivers:
            raise PlanError("a custom merge driver is configured (merge.*.driver), so git's merge here may not be "
                            "the one that lands: give the merge with --merge")
    r = git(repo.path, "--attr-source=" + head, "merge-tree", "--write-tree", "--name-only", "--no-messages", "-z", head, main,
            ok=(0, 1))
    parts = [p for p in text(r.stdout).split("\0") if p]
    if not parts or not re.fullmatch(r"[0-9a-f]{40,64}", parts[0].strip()):
        raise PlanError("git merge-tree gave no tree")
    auto, conflicted = parts[0].strip(), parts[1:]
    if merge is None:
        if r.returncode:
            raise PlanError("HEAD and MAIN do not merge cleanly: give the resolved merge with --merge")
        return auto, set()
    if r.returncode:
        return merge, None  # a conflict, not every one of which git names a path for
    return merge, set(repo.changed(auto, merge))


GIT_MIN = (2, 43)


def git_version(repo):
    v = re.search(r"(\d+)\.(\d+)", text(git(repo.path, "version").stdout))
    return (int(v.group(1)), int(v.group(2))) if v else (0, 0)


def cmd_plan(repo, man_path, base, head, main, merge=None, out=sys.stdout):
    if git_version(repo) < GIT_MIN:
        raise PlanError(f"git {'.'.join(map(str, GIT_MIN))} or later is needed (for merge-tree --write-tree "
                        "and --attr-source)")
    b, h, m = repo.rev(base), repo.rev(head), repo.rev(main)
    for tip in (h, m):
        if git(repo.path, "merge-base", "--is-ancestor", b, tip, ok=(0, 1)).returncode:
            raise PlanError(f"BASE {b[:12]} is not an ancestor of {tip[:12]}")
    e, conflicted = merge_of(repo, h, m, None if merge is None else repo.rev(merge))
    revs = [b, h, m, e]
    mans = manifests(repo, revs, man_path, lenient=(e,))
    g = Graph(repo, revs)
    dh, dm = set(repo.changed(b, h)), set(repo.changed(b, m))
    # What the merge holds that neither side's own change explains: R1's
    # paths, on both sides, and on one side a path in which the merge
    # differs from the other tip that this side did not change (git
    # relocating a file into a directory the side renamed, say).
    both = (dh | dm | set(repo.changed(m, e)) | set(repo.changed(h, e))) if conflicted is None else conflicted
    sh = Side(repo, b, h, g, [], both | (set(repo.changed(m, e)) - dh))
    sm = Side(repo, b, m, g, [], both | (set(repo.changed(h, e)) - dm))
    runner = area_list(repo.show(e, RUNSH))
    known = set(a for man in mans for a in man["area"])
    if not man_path:  # an area counts as listed only if the merge's own manifest has its entry
        es = repo.show(e, MANIFEST)
        known &= set(load_manifest(es, f"{MANIFEST} at {e[:12]}")["area"]) if es is not None else set()
    sh.areas = sm.areas = list(dict.fromkeys(runner + sorted(known)))
    pin = pins(repo, b, revs[1:])
    full = bool(pin)
    lines = [f"full={'need' if full else 'skip'} ({'pins changed: ' + ', '.join(pin) if full else 'no pin changed'})"]
    for c in CHECKS:
        x, z = sh.inputs(mans, "check", c), sm.inputs(mans, "check", c)
        if full:
            lines.append(f"{c}=need (full gate)")
        elif x and z:
            lines.append(f"{c}=need (both sides: head {short(x)}; main {short(z)})")
        elif x or z:
            lines.append(f"{c}=skip (only {'head' if x else 'main'} changed inputs)")
        else:
            lines.append(f"{c}=skip (no input changed on either side)")
    unlisted = [a for a in dict.fromkeys(runner) if a not in known]
    need = [a for a in dict.fromkeys(runner)
            if full or a in unlisted or (sh.inputs(mans, "area", a) and sm.inputs(mans, "area", a))]
    lines.append(f"areas={','.join(need) if need else 'none'}")
    if unlisted:
        lines.append(f"areas without a manifest entry (run): {short(unlisted)}")
    if conflicted is None:
        lines.append("conflicted merge: git's own merge of HEAD and MAIN conflicts, so every path either side "
                     "or the merge changed counts on both sides")
    made = sorted((set() if conflicted is None else conflicted) | (set(repo.changed(m, e)) - dh)
                  | (set(repo.changed(h, e)) - dm))
    if made:
        lines.append(f"made by the merge (counted on both sides or on the other): {short(made)}")
    print("\n".join(lines), file=out)
    return 0


def short(fs, k=3):
    return ", ".join(fs[:k]) + (f" and {len(fs) - k} more" if len(fs) > k else "")


# --- Self-test ---------------------------------------------------------------

def raises(f):
    try:
        f()
    except PlanError:
        return True
    return False


def selftest():
    results, fails = [], []

    def check(name, ok):
        results.append(name)
        print(("PASS " if ok else "FAIL ") + "regate_plan: " + name)
        if not ok:
            fails.append(name)

    # The repository's own manifest, as this checkout has it: it reads (the
    # same with tomlsubset as with tomllib, where tomllib exists) and names
    # exactly run.sh's areas, once each.
    try:
        with open(os.path.join(ROOT, MANIFEST), encoding="utf-8") as f:
            mtext = f.read()
        with open(os.path.join(ROOT, RUNSH), encoding="utf-8") as f:
            errs = manifest_errors(load_manifest(mtext, MANIFEST), f.read())
        check(f"{MANIFEST} has one entry per tests/run.sh area and every check" + ("" if not errs else ": " + "; ".join(errs)),
              errs == [])
        sys.path.insert(0, os.path.join(ROOT, "scripts", "tracker"))
        try:
            import tomlsubset
        finally:
            sys.path.pop(0)
        sub = tomlsubset.loads(mtext)
        try:
            import tomllib
        except ImportError:
            tomllib = None
        if tomllib is not None:
            check(f"{MANIFEST} reads the same with tomlsubset as with tomllib (Python 3.7 to 3.10)", tomllib.loads(mtext) == sub)
        else:
            check(f"{MANIFEST} reads with tomlsubset, every check and area there (no tomllib here)",
                  isinstance(sub, dict) and not manifest_errors(load_manifest(mtext, MANIFEST),
                                                                open(os.path.join(ROOT, RUNSH), encoding="utf-8").read()))
    except (PlanError, OSError, ValueError, ImportError) as e:
        check(f"{MANIFEST} loads: {e}", False)
    # The crude detector (settled 15) over this repository's committed
    # tree: every hit in a script closure_auto reads is classified, and
    # every allowlist entry is still used.
    try:
        rp = Repo(ROOT)
        hd = rp.rev("HEAD")
        tr = rp.tree(hd)
        helpers = {posixpath.basename(f) for f in tr if f.endswith((".sh", ".py"))}
        hits, used, others = unclassified_hits(rp, Graph(rp, [hd]), helpers)
        dead = [why for _, _, why in CRUDE_ALLOW if why not in used]
        for q, rx, why in MENTION_ALLOW:
            qt = rp.show(hd, q) or ""
            if not any(script_mentions(qt[a:b], helpers, []) for a, b in (m.span() for m in rx.finditer(qt))):
                dead.append(why)
        if sys.version_info < (3, 8):
            check("crude detector: needs Python 3.8's node positions (skipped here)", True)
        else:
            check(f"crude detector: every lake, LAKE, lean, .lean, import, LEAN_PATH and script-name hit in the scripts "
                  f"closure_auto reads (this repository's HEAD) is classified by the scanner or admitted by an allowlist "
                  f"entry, every entry admits one, and each other tracked script has its reason ({len(others)}: "
                  + ", ".join(f"{n} {w.split(':')[0]}" for w, n in sorted(collections.Counter(others.values()).items())) + ")"
                  + "".join(f"; {p}:{n}: {h}" for _, p, n, h, _ in hits[:8]) + ("; dead: " + ", ".join(dead) if dead else ""),
                  not hits and not dead)
        # FULL_AREAS' blocks are not read by closure_auto: their entries take every file.
        man_now = load_manifest(rp.show(hd, MANIFEST) or "", MANIFEST)
        notfull = [a for a in sorted(FULL_AREAS) if a not in man_now["area"] or man_now["area"][a].get("paths") != ["**"]
                   or any(man_now["area"][a].get(k) for k in CLOSURE_KEYS)
                   or not set(man_now["area"][a].get("exclude", [])) <= {"*.md", "docs/**/*.md"}]
        check("closure_auto: FULL_AREAS' (" + ", ".join(sorted(FULL_AREAS)) + ") entries take every file but the documents, "
              "so their blocks of tests/run.sh need no closure" + (f": not {notfull}" if notfull else ""), not notfull)
        bench_lp = man_now["area"].get("bench", {}).get("lean_paths", [])
        check("manifest: bench's lean_paths take bench/embench's Lean entries (bench/run.py checks them)",
              any(glob_re(g).match("bench/embench/Probe.lean") for g in bench_lp))
    except (PlanError, OSError) as e:
        check(f"crude detector: this repository: {e}", False)
    # closure_auto does not follow tests/run.sh into scripts/ (RUNSH_TOOLS):
    # that holds while run.sh mentions a script there (outside comments)
    # only in the scripts, tracker and theorems blocks (which take every
    # Lean file) and the pipefail block (pipefail-lint.sh reads no Lean),
    # and elsewhere only scripts/dep_pins.py (which reads no Lean) and the
    # area_list declaration's descriptions.
    try:
        with open(os.path.join(ROOT, RUNSH), encoding="utf-8") as f:
            rtext = f.read()
        script_names = set()
        for d, _, fs in os.walk(os.path.join(ROOT, "scripts")):
            script_names |= {f for f in fs if f.endswith((".sh", ".py"))}

        def tool_mentions(text):
            """The scripts/ tools TEXT mentions outside comments (what auto_roots would follow)."""
            return {x for _, x in script_mentions(text, script_names, comment_spans(RUNSH, text))
                    if any(f.startswith("scripts/") for f in resolve_mention(x, ["scripts/" + n for n in script_names]))}
        bad, outside, block, names = [], [], [], None
        decl = re.search(r"^area_list=\(\n.*?^\)\n", rtext, re.M | re.S)
        for line in (rtext[:decl.start()] + rtext[decl.end():] if decl else rtext).split("\n"):
            if names is None and line.startswith("if area "):
                names, block = set(re.findall(r"\barea ([a-z-]+)", line)), [line]
            elif names is not None:
                block.append(line)
                if re.match(r"fi\b", line):
                    runs = tool_mentions("\n".join(block) + "\n")
                    if runs and not names <= {"scripts", "tracker", "theorems", "pipefail"}:
                        bad.append(f"{'/'.join(sorted(names))}: {sorted(runs)}")
                    names = None
            else:
                outside.append(line)
        runs = {posixpath.basename(x) for x in tool_mentions("\n".join(outside) + "\n")}
        if not decl or not runs <= {"dep_pins.py"}:
            bad.append(f"setup: {sorted(runs) if decl else 'no area_list declaration'}")
        check("tests/run.sh mentions a script under scripts/ only in the scripts, tracker, theorems and pipefail blocks, and elsewhere "
              "only scripts/dep_pins.py and area_list's descriptions (RUNSH_TOOLS)" + ("" if not bad else ": " + "; ".join(bad)), not bad)
        named = []
        for d, _, fs in os.walk(os.path.join(ROOT, "tests")):
            for fn in fs:
                rel = posixpath.relpath(os.path.join(d, fn), ROOT).replace(os.sep, "/")
                if (SCRIPT_FILE.match(rel) or rel == RUNSH) and "cerberus" in open(os.path.join(d, fn), encoding="utf-8",
                                                                                    errors="replace").read():
                    named.append(rel)
        check("no script closure_auto scans names tests/cerberus/ (SCRIPT_FILE)" + ("" if not named else ": " + ", ".join(named)),
              not named)
    except OSError as e:
        check(f"tests/run.sh and tests/ read: {e}", False)

    check("imports: the header's imports, not a commented one, not one after the header",
          imports_of("/-! doc\nimport X -/\nmodule\nimport A.B\n-- import C\n/- import D -/\nimport E -- c\n"
                     "public import G\nimport all H\nimport\n  I.J\nimport «K».L\nimport M /- x\ny -/\nimport N\n\ndef f := 1\n"
                     "/-- a docstring's\nimport Z -/\ndef g := 2\n") == ["A.B", "E", "G", "H", "I.J", "K.L", "M", "N"])
    check("imports: in a Lean file, an operand this cannot read as a name (`import ℘`) makes the header unknown; in a "
          "script's text, prose after import ends it before the import", imports_of("import ℘\n") is None
          and imports_of("import (\n") is None and header("import (x)\n", lean=False) == ([], 0)
          and header("import A\nimport ℘\n", lean=False) == (["A"], 9))
    check("names: a root or list word is read as Lake decodes it (`«Solo»` is Solo); one this cannot read is None",
          target_roots({"lean_lib": [{"name": "S", "roots": ["«Solo»", "A.«b c»"]}], "lean_exe": [{"name": "e", "root": "℘"}]})
          == {"S": ["Solo", "A.b c"], "e": [None]} and module_name("«Solo»") == "Solo")
    check("imports: a comma ends the header, after the name before it", header("import re, sys\nt = 1\n") == (["re"], 9))
    check("imports: an import after where the header could be read: unknown (everything)",
          imports_of("import A\ndef f := 1\nimport B\n") is None)
    check("imports: a name is read to its end", imports_of("import Lib.Num℘\n") == ["Lib.Num℘"]
          and imports_of("import Lib.Num+\n") is None)
    check("glob: **/*.md matches a top-level file and a nested one, not a .mdx",
          all(glob_re("**/*.md").match(x) for x in ("a.md", "d/e/a.md")) and not glob_re("**/*.md").match("a.mdx"))
    check("glob: * stays within a directory, ** spans a newline",
          bool(glob_re("scripts/*.lean").match("scripts/A.lean")) and not glob_re("scripts/*.lean").match("scripts/x/A.lean")
          and bool(glob_re("**").match("a\nb/c")))
    LS = 'if [ "${1:-}" = --list ]; then printf "%s\n" "${area_list[@]}"; exit; fi\n'
    AL = 'area_list=(\n  "a: x"\n  "b: y"\n)\n'
    check("run.sh area_list: the names --list prints, in order", area_list(AL + LS) == ["a", "b"])
    check("run.sh area_list: a line of another form, an area named none, no area, or a failing --list is an error",
          raises(lambda: area_list("area_list=(\n  \"a: x\"\n  'b'\n)\n" + LS))
          and raises(lambda: area_list('area_list=(\n  "none: x"\n)\n' + LS))
          and raises(lambda: area_list("cat <<'EOF'\n" + AL + "EOF\n" + LS)) and raises(lambda: area_list("exit 3\n" + AL + LS)))
    check("run.sh area_list: an area listed twice is an error", raises(lambda: area_list(AL.replace('"b: y"', '"b: y"\n  "a: z"') + LS)))
    saved_cwd, saved_tmp = os.getcwd(), os.environ.get("TMPDIR")
    rel_root = tempfile.mkdtemp(prefix="regate-plan-rel-", dir=saved_tmp or None)
    try:
        os.chdir(rel_root)
        os.mkdir("rel")
        os.environ["TMPDIR"] = "rel"
        _AREA_LISTS.clear()
        rel_ok = area_list(AL + LS) == ["a", "b"]
    except PlanError:
        rel_ok = False
    finally:
        os.chdir(saved_cwd)
        if saved_tmp is None:
            os.environ.pop("TMPDIR", None)
        else:
            os.environ["TMPDIR"] = saved_tmp
        shutil.rmtree(rel_root, ignore_errors=True)
    check("run.sh area_list: a relative TMPDIR", rel_ok)
    check("run.sh area_list: what the shell holds at --list: a declaration in a subshell is none; a here-document's "
          "expansion that adds an item adds it",
          raises(lambda: area_list("(" + AL + ")\n" + LS))
          and area_list(AL + ": <<EOF\n${area_list[2]:=c: z}\nEOF\n" + LS) == ["a", "b", "c"])
    try:
        with open(os.path.join(ROOT, RUNSH), encoding="utf-8") as f:
            rtext = f.read()
        mark = "# For this script's self-test (the scripts area): print the areas `area`"
        for label, line, decl, ign in (
                ("an area it does not list", "x=$(area no-such-area && echo y)", None, False),
                ("two listed names in one argument", 'x=$(area "fixtures separate-link" && echo y)', None, False),
                ("an area it does not list, with SIGTERM ignored on entry", "x=$(area no-such-area && echo y)", None, True),
                ("a listed name, when an area_list entry has two names", "x=$(area fixtures && echo y)",
                 '  "fixtures driver: x"\n', False)):
            probe = rtext.replace(mark, line + '\necho "ran on"\n' + mark, 1)
            if decl:
                probe = probe.replace("area_list=(\n", "area_list=(\n" + decl, 1)
            d = os.path.abspath(tempfile.mkdtemp(prefix="regate-plan-guard-", dir=os.environ.get("TMPDIR") or None))
            try:
                os.mkdir(os.path.join(d, "tests"))
                with open(os.path.join(d, RUNSH), "w", encoding="utf-8") as f:
                    f.write(probe)
                r = subprocess.run(["bash", os.path.join(d, RUNSH), "--selftest-areas", "--only", "scripts"], cwd=d,
                                   stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=60,
                                   env=dict(os.environ, VCC_RUN_SH_SELFTEST="1"),
                                   preexec_fn=(lambda: signal.signal(signal.SIGTERM, signal.SIG_IGN)) if ign else None)
            finally:
                shutil.rmtree(d, ignore_errors=True)
            why = b"does not start with one name" if decl else b"not in area_list"
            check(f"run.sh: this repository's runner stops the run at {'its start' if decl else 'a guard (in a substitution)'} "
                  f"naming {label}", mark in rtext and r.returncode != 0 and b"ran on" not in r.stdout and why in r.stderr)
    except (OSError, subprocess.SubprocessError) as e:
        check(f"run.sh: the unlisted-guard probe: {e}", False)
    try:
        with open(os.path.join(ROOT, RUNSH), encoding="utf-8") as f:
            names = area_list(f.read())
        check("run.sh area_list: this repository's tests/run.sh --list reads (more than ten areas)", len(names) > 10)
    except (OSError, PlanError) as e:
        check(f"run.sh area_list: this repository's tests/run.sh: {e}", False)

    scratch = os.path.abspath(tempfile.mkdtemp(prefix="regate-plan-", dir=os.environ.get("TMPDIR") or None))
    saved = dict(GIT_EXTRA)
    try:
        GIT_EXTRA.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, HOME=scratch, XDG_CONFIG_HOME=scratch,
                         GIT_ATTR_NOSYSTEM="1", GIT_AUTHOR_NAME="t",
                         GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t", GIT_COMMITTER_EMAIL="t@t")
        selftest_repo(scratch, check)
    except Exception as e:  # a setup failure is a failed test, never a pass
        check(f"the planted repositories: {type(e).__name__}: {e}", False)
    finally:
        GIT_EXTRA.clear()
        GIT_EXTRA.update(saved)
        shutil.rmtree(scratch, ignore_errors=True)
    print(f"regate-plan: {len(results)} results")
    return 1 if fails else 0


PLANT_MANIFEST = '''
[[check]]
name = "build"
paths = ["**"]
exclude = ["**/*.md", "golden/**"]
[[check]]
name = "ax"
paths = ["**/*.lean"]
[[check]]
name = "deps"
paths = ["**/*.lean", "golden/**"]
closure_lists = ["thms.txt"]
[[check]]
name = "mct"
paths = ["**/*.lean", "mc.py"]
[[check]]
name = "docs"
paths = ["**/*.md", "docs/**"]
[[area]]
name = "intake"
paths = ["**"]
exclude = ["**/*.md", "golden/**"]
closure = ["Drv.Main"]
lean_paths = ["tests/lean/**/*.lean"]
[[area]]
name = "driver"
paths = ["**"]
exclude = ["**/*.md", "golden/**"]
include = ["NOTES.md"]
closure_auto = true
[[area]]
name = "lint"
paths = ["**/*.sh"]
'''

PLANT_RUNSH = '''#!/usr/bin/env bash
area_list=(
  "intake: intake"
  "driver: driver"
  "lint: lint"
)
if [ "${1:-}" = --list ]; then printf '%s\n' "${area_list[@]}"; exit; fi
shared=1
:
:
if area intake; then
echo intake 1
:
:
:
echo intake 2
fi # intake

if area driver; then
echo driver 1
:
:
:
echo driver 2
fi # driver

if area lint; then
echo lint
fi # lint
'''

PLANT_LAKE = ('name = "p"\ndefaultTargets = ["drv", "Alias"]\n\n[[require]]\nname = "Dep"\nrev = "aaa" # pin\n\n[[lean_exe]]\nname = "drv"\nroot = "Drv.Main"\n\n'
              '[[lean_lib]]\nname = "Tests"\nsrcDir = "tests/lean"\nroots = ["T1"]\n\n'
              '[[lean_lib]]\nname = "Alias"\nroots = ["Tool.W"]\n\n'
              '[[lean_lib]]\nname = "Xtra"\nroots = ["Tool.X"]\n')  # Xtra: no default target


class Buf:
    def __init__(self):
        self.text = ""

    def write(self, s):
        self.text += s


def selftest_repo(scratch, check):
    repo_dir = os.path.join(scratch, "r")
    os.makedirs(repo_dir)
    man = os.path.join(scratch, "m.toml")
    with open(man, "w", encoding="utf-8") as f:
        f.write(PLANT_MANIFEST)
    try:
        import tomllib  # noqa: F401
        have_toml = True
    except ImportError:
        have_toml = False

    def pcheck(name, ok):
        # Closure precision: without a TOML reader every closure is every module.
        if have_toml:
            check(name, ok)

    def wide(precise, without_tomllib):
        # Without a TOML reader lakefile.toml's targets are unknown, and
        # closure_auto and a closure list take every module.
        return precise if have_toml else without_tomllib

    def g(*a, ok=(0,)):
        return git(repo_dir, "-c", "commit.gpgsign=false", "-c", "core.hooksPath=" + os.devnull, *a, ok=ok)

    def write(files):
        for p, t in files.items():
            fp = os.path.join(repo_dir, p)
            if t is None:
                os.remove(fp)
                continue
            os.makedirs(os.path.dirname(fp), exist_ok=True)
            if isinstance(t, tuple):  # a symbolic link
                if os.path.lexists(fp):
                    os.remove(fp)
                os.symlink(t[1], fp)
            else:
                with open(fp, "w", encoding="utf-8") as f:
                    f.write(t)

    def head():
        return text(g("rev-parse", "HEAD").stdout).strip()

    def commit(files, msg):
        write(files)
        g("add", "-A")
        g("commit", "-q", "--allow-empty", "-m", msg)
        return head()

    g("init", "-q")
    g("checkout", "-q", "-b", "main")
    base = commit({
        "lakefile.toml": PLANT_LAKE, "lean-toolchain": "v1\n", "lake-manifest.json": "{}\n",
        "thms.txt": "Spec.Stmt Spec.Stmt.s\n",
        "Spec/Stmt.lean": "import Spec.Def\ndef s := Spec.Def.d\n", "Spec/Def.lean": "def d := 1\n\n\n\n-- c\n",
        "Drv/Main.lean": "import Drv.Core\n", "Drv/Core.lean": "def core := 1\n",
        "Proof/P.lean": "import Spec.Stmt\ntheorem p : True := trivial -- x\n\n\n\n-- end\n", "Proof/Q.lean": "def q := 1\n",
        "Tool/U.lean": "def u := 1\n", "Tool/W.lean": "def w := 1\n", "Tool/X.lean": "def x := 1\n", "Solo.lean": "def solo := 1\n",
        "tests/lean/T1.lean": "def t1 := 1\n", "tests/tool.sh": "echo\n",
        "golden/s.txt": "s\n", "mc.py": "x = 1\n", "README.md": "a\n", "NOTES.md": "n1\n\n\n\nn2\n", "notes/x.txt": "x\n",
        "tests/run.sh": PLANT_RUNSH, "draft.txt": "def dr := 1\n"}, "base")
    repo = Repo(repo_dir)

    def branch(name, files, frm=None):
        g("checkout", "-q", "-B", name, frm or base)
        return commit(files, name)

    def plan(h, m, merge=None, manifest=man, b=None):
        buf = Buf()
        cmd_plan(repo, manifest, b or base, h, m, merge=merge, out=buf)
        return {l.split("=", 1)[0]: l.split("=", 1)[1] for l in buf.text.splitlines() if re.match(r"[a-z]+=", l)}

    def step(p, k):
        return p[k].split(" ")[0]

    def steps(p):
        return tuple(step(p, k) for k in ("full",) + CHECKS) + (p["areas"],)

    def merged(h, m, files):
        """The merge of M into H, with FILES written over git's result."""
        g("checkout", "-q", "--detach", h)
        r = g("merge", "-q", "--no-edit", "--no-ff", "--no-commit", m, ok=(0, 1))
        write(files)
        g("add", "-A")
        g("commit", "-q", "--allow-empty", "-m", "merge")
        return r.returncode, head()

    def cli(*args, repo_arg=True, cwd=None, env=None):
        r = subprocess.run([sys.executable, "-I", os.path.abspath(__file__), *args] + (["--repo", repo_dir] if repo_arg else []),
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE, cwd=cwd, env=env or git_env())
        return r.returncode, text(r.stdout).split()

    # changed, through the command line
    h_mc = branch("h-mc", {"mc.py": "x = 2\n"})
    h_doc = branch("h-doc", {"README.md": "b\n"})
    check("changed: an input of mct changed: exit 0, the file named", cli("changed", "mct", base, h_mc, "--manifest", man) == (0, ["mc.py"]))
    check("changed: no input of mct changed: exit 1, none", cli("changed", "mct", base, h_doc, "--manifest", man) == (1, ["none"]))
    check("changed: an unknown check: exit 2", cli("changed", "nope", base, h_mc, "--manifest", man)[0] == 2)
    check("changed: an unknown revision: exit 2", cli("changed", "mct", base, "nosuchrev", "--manifest", man)[0] == 2)
    check("changed: a missing manifest file: exit 2",
          cli("changed", "mct", base, h_mc, "--manifest", os.path.join(scratch, "no.toml"))[0] == 2)
    check("changed: an empty --manifest or --repo: exit 2", cli("changed", "mct", base, h_mc, "--manifest", "")[0] == 2
          and cli("changed", "mct", base, h_mc, "--manifest", man, "--repo", "", repo_arg=False)[0] == 2)
    for label, body in (("a check that is not a table", b"check = 1\n"), ("a manifest not in UTF-8", b"\xff\xfe\n"),
                        ("a manifest without the docs check", PLANT_MANIFEST.replace('name = "docs"', 'name = "doc"').encode())):
        bad = os.path.join(scratch, "bad.toml")
        with open(bad, "wb") as f:
            f.write(body)
        check(f"changed: {label}: exit 2", cli("changed", "mct", base, h_mc, "--manifest", bad)[0] == 2)
    check("changed: no manifest at either revision: exit 2", cli("changed", "mct", base, h_mc)[0] == 2)
    check("changed: run from a subdirectory, with GIT_DIR naming another repository",
          cli("changed", "mct", base, h_mc, "--manifest", man, repo_arg=False, cwd=os.path.join(repo_dir, "tests"),
              env=dict(git_env(), GIT_DIR=os.path.join(scratch, "nowhere"))) == (0, ["mc.py"]))
    with_man = branch("with-man", {MANIFEST: PLANT_MANIFEST})
    wm_mc = branch("wm-mc", {"mc.py": "y\n"}, with_man)
    check("changed: the manifest read at the revisions", cli("changed", "mct", with_man, wm_mc) == (0, ["mc.py"]))
    wm_bad = branch("wm-bad", {"tests/run.sh": PLANT_RUNSH.replace('  "lint: lint"\n', '  "lint: lint"\n  "new: new"\n')}, with_man)
    check("changed: a manifest missing an area of run.sh at that revision: exit 2", cli("changed", "mct", with_man, wm_bad)[0] == 2)
    wm_join = branch("wm-join", {MANIFEST: PLANT_MANIFEST.replace('paths = ["**/*.lean", "mc.py"]', 'paths = ["**/*.lean", "mc.py", "x.cfg"]')}, with_man)
    wm_cfg = branch("wm-cfg", {"x.cfg": "1\n"}, wm_join)
    check("changed: the manifests at both revisions are joined", cli("changed", "mct", with_man, wm_cfg) == (0, ["x.cfg"])
          and cli("changed", "mct", wm_cfg, with_man) == (0, ["x.cfg"]))

    # Lean comments count like code, for every check
    h_cm = branch("h-cm", {"Spec/Def.lean": "def d := 1\n\n\n\n-- other\n"})
    m_code = branch("m-code", {"Spec/Def.lean": "def d := 2\n\n\n\n-- c\n", "Drv/Core.lean": "def core := 2\n"})
    h_cm2 = branch("h-cm2", {"Proof/P.lean": "import Spec.Stmt\ntheorem p : True := trivial -- why\n\n\n\n-- end\n"})
    pcheck("plan: a Lean change only to a comment counts as code (build, ax, mct)",
          steps(plan(h_cm2, m_code)) == ("skip", "need", "need", wide("skip", "need"), "need", "skip", wide("none", "driver")))
    if not have_toml:
        check("plan: without a TOML reader every closure is every module (a proof counts for deps and every area)",
              steps(plan(h_cm2, m_code)) == ("skip", "need", "need", "need", "need", "skip", "intake,driver"))
    h_code = branch("h-code", {"Spec/Stmt.lean": "import Spec.Def\ndef s := Spec.Def.d + 0\n"})
    pcheck("plan: the statements' closure changed on both sides: build, ax, deps, mct, no area",
          steps(plan(h_code, m_code)) == ("skip", "need", "need", "need", "need", "skip", wide("none", "driver")))
    h_proof = branch("h-proof", {"Proof/P.lean": "import Spec.Stmt\ntheorem p : True := by trivial -- x\n\n\n\n-- end\n"})
    pcheck("plan: a proof outside the statements' closure: build, ax, mct; no deps, no area",
          steps(plan(h_proof, m_code)) == ("skip", "need", "need", wide("skip", "need"), "need", "skip", wide("none", "driver")))
    h_drv = branch("h-drv", {"Drv/Main.lean": "import Drv.Core\ndef m := 1\n"})
    check("plan: both sides change the driver's closure: its areas", plan(h_drv, m_code)["areas"] == "intake,driver")
    h_t = branch("h-t", {"tests/lean/T1.lean": "def t1 := 2\n"})
    check("plan: a lean_paths file counts outside the closure", plan(h_t, m_code)["areas"] == wide("intake", "intake,driver"))
    m_imp = branch("m-imp", {"Drv/Core.lean": "import Proof.Q\ndef core := 1\n"})
    h_q = branch("h-q", {"Proof/Q.lean": "def q := 2\n"})
    check("plan: a module the other side imports into the closure counts", plan(h_q, m_imp)["areas"] == "intake,driver")
    # closure_auto, one way in at a time
    h_w = branch("h-w", {"Tool/W.lean": "def w := 2\n"})
    m_alias = branch("m-alias", {"tests/tool.sh": "lake build Alias\n"})
    m_galias = branch("m-galias", {"tests/tool.sh": "lake build \u00abAlias\u00bb\n"})
    pcheck("plan: closure_auto reads a guillemet target name (`\u00abAlias\u00bb` is Alias)",
           plan(branch("h-w", {"Tool/W.lean": "def w := 2\n"}), m_galias)["areas"] == "driver"
           and plan(branch("h-x2", {"Tool/X.lean": "def x := 2\n"}), m_galias)["areas"] == "none")
    pcheck("plan: closure_auto follows a `lake build` of a target to its roots (driver); closure does not (intake)",
          plan(h_w, m_alias)["areas"] == "driver")
    h_tx = branch("h-tx", {"Tool/X.lean": "def x := 2\n"})
    m_bare1 = branch("m-bare1", {"tests/tool.sh": "lake build\n"})
    pcheck("plan: a target outside the defaults is not built by a bare `lake build`", plan(h_tx, m_bare1)["areas"] == "none")
    m_echo = branch("m-echo", {"tests/tool.sh": 'echo "building"; lake -d "$root" build \\\n  Xtra\n'})
    pcheck("plan: closure_auto reads `lake -d DIR build`, a continued line, and a build after a message",
          plan(h_tx, m_echo)["areas"] == "driver")
    m_py = branch("m-py", {"tests/tool.py": 'subprocess.run(["lake", "build", "Xtra"])\n'})
    pcheck("plan: closure_auto reads a Python argument vector", plan(h_tx, m_py)["areas"] == "driver")
    for k, (label, body) in enumerate((("`lake \"build\" X`", 'lake "build" Xtra\n'), ("a target from a backtick substitution",
                        "lake build `echo Xtra`\n"), ("a build in an expanding here-document",
                        "cat <<EOF\n$(lake build Xtra)\nEOF\n"), ("a build piped from a word lake_run",
                        "printf lake_run | lake build Xtra\n"))):
        pcheck(f"plan: closure_auto counts {label}",
               plan(h_tx, branch(f"m-form{k}", {"tests/tool.sh": body}))["areas"] == "driver")
    m_pf = branch("m-pf", {"tests/tool.sh": "printf 'import Solo\\n#eval 1\\n' > t.lean\nlake env lean t.lean\n"})
    m_ap = branch("m-ap", {"tests/tool.sh": "printf '%s\\n' \"we're building\"; lake build Alias\n"})
    pcheck("plan: closure_auto reads a build after a message holding an apostrophe", plan(h_w, m_ap)["areas"] == "driver")
    m_thm = branch("m-thm", {"thms.txt": "Spec.Stmt Spec.Stmt.s\nAlias\n", "golden/s.txt": "t\n"})
    m_gold = branch("m-gold", {"golden/s.txt": "t\n"})
    check("plan: a closure list's word naming a target counts that target's roots (deps)",
          step(plan(h_w, m_thm), "deps") == "need" and step(plan(h_w, m_gold), "deps") == wide("skip", "need"))
    h_solo = branch("h-solo", {"Solo.lean": "def solo := 2\n"})
    m_emb = branch("m-emb", {"tests/tool.sh": "cat <<EOF\nimport Solo\nEOF\n"})
    pcheck("plan: closure_auto follows Lean text embedded in a script", plan(h_solo, m_emb)["areas"] == "driver")
    m_pyh = branch("m-pyh", {"tests/tool.sh": "python3 - <<'EOF'\nimport re, sys\nprint(1)\nEOF\n"})
    pcheck("plan: a Python here-document's `import re, sys` is read as its names, not as every module",
          plan(h_solo, m_pyh)["areas"] == wide("none", "driver"))
    h_u = branch("h-u", {"Tool/U.lean": "def u := 2\n"})
    m_path = branch("m-path", {"tests/tool.sh": "lake env lean --run Tool/U.lean\n"})
    pcheck("plan: closure_auto counts a .lean file a script names by path", plan(h_u, m_path)["areas"] == "driver")
    m_bare = branch("m-bare", {"tests/tool.sh": 'lake build "$t"\n'})
    pcheck("plan: closure_auto takes every module for a `lake build` of a variable", plan(h_solo, m_bare)["areas"] == "driver")
    pcheck("plan: closure_auto reads a header a script writes with printf", plan(h_solo, m_pf)["areas"] == "driver")
    m_sub = branch("m-sub", {"tests/tool.sh": 'echo "$(lake build Xtra)"\n'})
    m_abs = branch("m-abs", {"tests/tool.sh": 'out=$(/usr/bin/lake build Xtra)\n'})
    pcheck("plan: closure_auto reads a build in a command substitution inside a message, and lake by its path",
          plan(h_tx, m_sub)["areas"] == "driver" and plan(h_tx, m_abs)["areas"] == "driver")
    m_forced = branch("m-forced", {"tests/tool.sh": "lake build +Solo\n"})
    pcheck("plan: closure_auto reads `+M` as a module", plan(h_solo, m_forced)["areas"] == "driver"
          and plan(h_w, m_forced)["areas"] == wide("none", "driver"))
    m_bare0 = branch("m-bare0", {"tests/tool.sh": "lake build\n"})
    pcheck("plan: closure_auto takes the default targets for a bare `lake build`",
          plan(h_w, m_bare0)["areas"] == "driver" and plan(h_solo, m_bare0)["areas"] == wide("none", "driver"))
    m_embm = branch("m-embm", {"tests/tool.sh": "cat <<EOF\nmodule\npublic import\n  Solo\nEOF\n"})
    pcheck("plan: closure_auto reads an embedded header with module, public and a line break", plan(h_solo, m_embm)["areas"] == "driver")
    m_needs = branch("m-needs", {"lakefile.toml": PLANT_LAKE.replace('root = "Drv.Main"\n', 'root = "Drv.Main"\nneeds = ["+Solo"]\n'),
                                 "tests/x.txt": "1\n"})
    check("plan: a target's `needs` makes every module count", plan(h_solo, m_needs)["areas"] == wide("intake,driver", "intake,driver,lint"))
    m_msg = branch("m-msg", {"tests/tool.sh": 'echo "run lake build $x"\nfail "lake build failed"\n  # lake build $z\n'})
    pcheck("plan: closure_auto skips `lake build` in a message and a comment",
          plan(h_solo, m_msg)["areas"] == wide("none", "driver"))
    m_lr = branch("m-lr", {"tests/tool.sh": 'lake_run() { "$@"; }\nlake_run lake build Xtra\n'})
    pcheck("plan: lake_run is the lake area's scratch wrapper only in tests/run.sh, as defined there",
          plan(h_tx, m_lr)["areas"] == "driver")
    # Read exactly: Xtra counts (h_tx), and nothing else does (h_solo).
    for k, (label, body) in enumerate((
            ("redirections before the target", 'lake build 2>&1 Xtra\nlake build >"$log" Xtra\n'),
            ("`lake -d \"$root\" build`", 'lake -d "$root" build Xtra\n'),
            ("a Python vector over several lines", 'import subprocess\nsubprocess.run([\n    "lake",\n    "build",\n    "Xtra",\n])\n'),
            ("a build inside a case arm in a substitution", 'x=$(case $a in b) lake build Xtra ;; esac)\n'))):
        f = "tests/tool.py" if "Python" in label else "tests/tool.sh"
        mb = branch(f"m-exact{k}", {f: body})
        pcheck(f"plan: closure_auto reads {label} exactly", plan(h_tx, mb)["areas"] == "driver" and plan(h_solo, mb)["areas"] == "none")
    # Unreadable: every module counts.
    for k, (label, body) in enumerate((
            ("an ANSI-C quoted subcommand", "lake $'build' Xtra\n"),
            ("another directory", 'lake -d "$work" build Xtra\n'),
            ("a Python vector built by addition", 'import subprocess\nsubprocess.run(["lake", "build"] + targets)\n'))):
        f = "tests/tool.py" if "Python" in label else "tests/tool.sh"
        pcheck(f"plan: closure_auto takes every module for {label}",
               plan(h_solo, branch(f"m-wide{k}", {f: body}))["areas"] == "driver")
    for k, body in enumerate(("cat <<EOF\nimport all Solo\nEOF\n", "printf 'import \u00abSolo\u00bb\\n' > t.lean\n")):
        pcheck(f"plan: closure_auto reads {('`import all M`', 'a guillemet name')[k]}",
               plan(h_solo, branch(f"m-imp{k}", {"tests/tool.sh": body}))["areas"] == "driver")
    m_dots = branch("m-dots", {"tests/tool.sh": 'work=$(mktemp -d)\nlake env lean "$root/tests/../Tool/U.lean"\nlake env lean "$work/U.lean"\n'})
    pcheck("plan: closure_auto resolves a quoted path's dot segments, and skips a scratch file under a mktemp variable",
           plan(h_u, m_dots)["areas"] == "driver" and plan(h_solo, m_dots)["areas"] == "none")
    m_repo = branch("m-repo", {"tests/tool.sh": 'repo=$PWD\nlean --run "$repo/Xtra.lean"\n'})
    pcheck("plan: closure_auto widens for a .lean path under a variable it cannot read (`repo=$PWD`)",
           plan(h_solo, m_repo)["areas"] == "driver")
    m_help = branch("m-help", {"tests/tool.sh": 'bash "$root/bench/helper.sh"\n', "bench/helper.sh": "lake build Xtra\n"})
    pcheck("plan: closure_auto follows a test script into a helper outside tests/",
           plan(h_tx, m_help)["areas"] == "driver" and plan(h_solo, m_help)["areas"] == "none")
    # docs, includes, symlinks
    m_doc = branch("m-doc", {"CHANGES.md": "c\n"})
    check("plan: documents on both sides: docs only", steps(plan(h_doc, m_doc)) == ("skip",) * 5 + ("need", "none"))
    h_n = branch("h-n", {"NOTES.md": "h1\n\n\n\nn2\n"})
    m_n = branch("m-n", {"NOTES.md": "n1\n\n\n\nm2\n"})
    check("plan: a document an area includes counts for it, despite its exclude", plan(h_n, m_n)["areas"] == "driver")
    h_x = branch("h-x", {"notes/x.txt": "y\n"})
    m_link = branch("m-link", {"docs/ref.md": ("link", "../notes/x.txt")})
    check("plan: with a link in the tree, any change counts for every entry", step(plan(h_x, m_link), "docs") == "need"
          and step(plan(h_x, m_doc), "docs") == "skip" and step(plan(h_mc, m_link), "ax") == "need")
    check("plan: with a link in the tree, a Lean change counts for every area", plan(h_solo, m_link)["areas"] == "intake,driver,lint")
    m_rl = branch("m-rl", {"tests/run-real.sh": PLANT_RUNSH, RUNSH: ("link", "run-real.sh")})
    m_ml = branch("m-ml", {"tests/m-real.toml": PLANT_MANIFEST, MANIFEST: ("link", "m-real.toml")})
    check("plan: tests/run.sh or tests/area-inputs.toml as a symbolic link is an error, not its target's name read as text",
          raises(lambda: plan(h_solo, m_rl)) and raises(lambda: plan(h_solo, m_ml, manifest=None))
          and raises(lambda: plan(h_solo, m_ml)))
    # The crude detector's controls: each new form below is a hit the
    # scanner does not classify (red); the clean script has none (green).
    def crude(files):
        rv = branch("m-crude", files)
        tr = repo.tree(rv)
        helpers = {posixpath.basename(f) for f in tr if f.endswith((".sh", ".py"))}
        return [h for h in unclassified_hits(repo, Graph(repo, [rv]), helpers)[0] if h[1] in files]
    red = {"lean on a variable": 'lean "$f"\n', "an import of a variable": "printf 'import %s\\n' \"$m\" > t.lean\n",
           "a script named by a variable outside tests/": 'bash "$root/bench/$x.sh"\n',
           "lake in a here-document's Python": "python3 - <<'EOF'\nimport subprocess\ncmd = 'lake build Xtra'\nsubprocess.run(cmd, shell=True)\nEOF\n",
           "$LAKE on a variable target": '"$LAKE" build "$t"\n', "lake env lean on a variable": 'lake env lean "$file"\n',
           "an embedded import this cannot read": "printf 'import \u2118\\n' > t.lean\n",
           "a script named by a positional parameter": 'exec "$2.sh"\n'}
    missed = [k for k, body in red.items() if not crude({"tests/tool.sh": body})]
    missed += ["a lake command string bound to a name (Python)"] if not crude(
        {"tests/tool.py": "import subprocess\ncmd = 'lake build Xtra'\nsubprocess.run(cmd, shell=True)\n"}) else []
    missed += ["Python statements on one line"] if not crude(
        {"tests/tool.py": "import subprocess; cmd = 'lake build Xtra'; subprocess.run(cmd, shell=True)\n"}) else []
    missed += ["a scripts/ path under a variable in a non-tool block of tests/run.sh"] if not crude(
        {RUNSH: PLANT_RUNSH.replace("echo driver 1", 'python3 "$root/scripts/$x.py"')}) else []
    missed += ["a chain into tests/cerberus through bench/"] if not crude(
        {"tests/tool.sh": 'bash "$root/bench/h.sh"\n', "bench/h.sh": 'bash "$root/tests/cerberus/c.sh"\n',
         "tests/cerberus/c.sh": "lake build Xtra\n"}) else []
    clean = crude({"tests/tool.sh": 'lake build Xtra\necho "lean-cc: lake build failed"\nfor w in gcc lean; do :; done\n'
                                    'bash "$root/tests/other.sh"\n# lean "$f"\n', "tests/other.sh": "echo\n"})
    check("crude detector: a new unclassified form turns it red (" + ", ".join(red) + ", a bound lake string); a script "
          "the scanner reads whole has no hit" + (f": missed {missed}" if missed else "") + (f": clean has {clean}" if clean else ""),
          not missed and not clean)
    m_ga = branch("m-ga", {".gitattributes": "*.txt text\n"})
    m_gc = branch("m-gc", {"notes/y.txt": "y\n"})  # the controls: a file no check takes, and a document no area takes
    pg, pc = (lambda h: plan(h, m_ga)), (lambda h: plan(h, m_gc))
    check("plan: a .gitattributes change counts for every entry, against the other side's inputs",
          (step(pg(h_doc), "docs"), step(pc(h_doc), "docs"), step(pg(h_solo), "ax"), step(pc(h_solo), "ax"),
           pg(h_n)["areas"], plan(h_n, m_doc)["areas"]) == ("need", "skip", "need", "skip", "driver", "none"))
    # The merge's manifest decides which areas have entries.
    mi = PLANT_MANIFEST.replace('name = "intake"\npaths = ["**"]', 'name = "intake"\npaths = ["tests/intake/**"]')
    h_mi = branch("h-mi", {MANIFEST: mi, "mc.py": "x = 3\n"})
    m_mi = branch("m-mi", {MANIFEST: mi, "Tool/U.lean": "def u := 3\n"})
    rc, mg = merged(h_mi, m_mi, {MANIFEST: mi.replace('name = "intake"', 'name = "intake-old"')})
    p0, p1 = Buf(), Buf()
    cmd_plan(repo, None, base, h_mi, m_mi, out=p0)
    cmd_plan(repo, None, base, h_mi, m_mi, merge=mg, out=p1)
    check("plan: an area whose entry the merge's manifest drops runs, whatever the tips' manifests say",
          "intake" not in re.search(r"^areas=(.*)$", p0.text, re.M).group(1).split(",")
          and "intake" in re.search(r"^areas=(.*)$", p1.text, re.M).group(1).split(","))
    # pins (R0)
    pin_cases = [("lean-toolchain", {"lean-toolchain": "v2\n"}), ("lake-manifest.json", {"lake-manifest.json": "{ }\n"}),
                 ("a [[require]] rev", {"lakefile.toml": PLANT_LAKE.replace('"aaa" # pin', '"bbb"')}),
                 ("a [[ require ]] header spelt with blanks and a # in a string", {"lakefile.toml": PLANT_LAKE.replace(
                     '[[require]]\nname = "Dep"\nrev = "aaa" # pin', '[[ require ]]\nname = "Dep"\nrev = \'a#b\'')}),
                 ("a [[require]] added", {"lakefile.toml": PLANT_LAKE + '\n[[require]]\nname = "Two"\n'})]
    for label, files in pin_cases:
        p = plan(branch("h-pin", files), m_doc)
        check(f"plan: {label} changed on one side: the full gate", steps(p) == ("need",) * 6 + ("intake,driver,lint",))
    h_d2 = branch("h-d2", {"README.md": "c\n"})
    rc, mg = merged(h_doc, h_d2, {"README.md": "resolved\n", "lean-toolchain": "v3\n"})
    check("plan: a pin changed in the merge's resolution: the full gate", rc != 0 and step(plan(h_doc, h_d2, merge=mg), "full") == "need")
    if have_toml:
        p = plan(branch("h-pc", {"lakefile.toml": PLANT_LAKE.replace(" # pin", " # the pin")}), m_doc)
        check("plan: a comment beside a pin is not a pin change", step(p, "full") == "skip")
        p = plan(branch("h-roots", {"lakefile.toml": PLANT_LAKE.replace('roots = ["T1"]', 'roots = ["T1", "T2"]')}), m_code)
        check("plan: lakefile.toml's roots (not a pin): no full gate, but build", step(p, "full") == "skip" and step(p, "build") == "need")
        h_lk = branch("h-lk", {"lakefile.toml": PLANT_LAKE.replace('name = "p"\n', 'name = "p"\ndescription = """\nx\n"""\n')})
        m_lk = branch("m-lk", {"lakefile.toml": PLANT_LAKE + '\n[[lean_lib]]\nname = "More"\n'})
        check("plan: lakefile.toml changed on both sides, no [[require]] changed in git's merge: no full gate",
              step(plan(h_lk, m_lk), "full") == "skip")
    # run.sh blocks
    rs = PLANT_RUNSH.split("\n")

    def runsh(old, new):
        return "\n".join(new if l == old else l for l in rs)
    h_ri = branch("h-ri", {"tests/run.sh": runsh("echo intake 2", "echo intake 3")})
    m_rd = branch("m-rd", {"tests/run.sh": runsh("echo driver 2", "echo driver 3")})
    check("plan: run.sh changed on both sides, in different blocks: every area",
          plan(h_ri, m_rd)["areas"] == "intake,driver,lint")
    check("plan: run.sh changed on one side only: no area for it", plan(h_doc, m_rd)["areas"] == "none")
    m_glob = os.path.join(scratch, "m2.toml")
    with open(m_glob, "w", encoding="utf-8") as f:
        f.write(PLANT_MANIFEST.replace('name = "intake"\npaths = ["**"]', 'name = "intake"\npaths = ["tests/intake/**"]'))
    check("plan: run.sh counts for an area whatever its globs say", plan(h_ri, m_rd, manifest=m_glob)["areas"] == "intake,driver,lint")
    branch("h-rx", {})
    os.chmod(os.path.join(repo_dir, "tests/run.sh"), 0o755)
    h_rx = commit({}, "mode")
    check("plan: a mode change of run.sh counts for every area", plan(h_rx, m_rd)["areas"] == "intake,driver,lint")
    m_new = branch("m-new", {"tests/run.sh": runsh('  "lint: lint"', '  "lint: lint"\n  "extra: extra"')})
    p = plan(h_mc, m_new)
    check("plan: an area of the merge's run.sh without a manifest entry is run", p["areas"] == "intake,driver,extra")
    m_gone = branch("m-gone", {"tests/run.sh": runsh('  "lint: lint"', "").replace("if area lint; then\necho lint\nfi # lint\n", "")})
    check("plan: an area the merge's run.sh no longer has is not named", "lint" not in plan(branch("h-pin", {"lean-toolchain": "v2\n"}), m_gone)["areas"])
    h_man = branch("h-man", {MANIFEST: PLANT_MANIFEST})
    m_area = branch("m-area", {"tests/run.sh": runsh('  "lint: lint"', '  "lint: lint"\n  "extra: extra"') + "if area extra; then\n:\nfi # extra\n"})
    buf = Buf()
    cmd_plan(repo, None, base, h_man, m_area, out=buf)
    check("plan: tracked manifests, and an area the merge's run.sh adds without an entry: it runs", "areas=" in buf.text
          and "extra" in re.search(r"^areas=(.*)$", buf.text, re.M).group(1).split(","))
    # R1 and the merge
    rc, mg = merged(h_doc, h_d2, {"README.md": "resolved\n", "mc.py": "x = 9\n"})
    p = plan(h_doc, h_d2, merge=mg)
    check("plan: a file edited in the merge (R1) counts on both sides", rc != 0 and step(p, "mct") == "need"
          and step(p, "docs") == "need" and step(p, "build") == "need")
    rc, mg = merged(h_ri, h_doc, {"tests/run.sh": runsh("echo intake 2", "echo intake 3").replace("echo driver 1", "echo driver 1 by hand")})
    check("plan: a run.sh line edited by hand in the merge counts on both sides (R1)", rc == 0 and plan(h_ri, h_doc)["areas"] == "none"
          and plan(h_ri, h_doc, merge=mg)["areas"] == "intake,driver,lint")
    # R1 alone: git relocates MAIN's new olddir/new.sh into the directory
    # HEAD renamed; the recorded merge keeps it where MAIN put it. Only the
    # merge-vs-git's-merge comparison gives HEAD's side a .sh path (lint).
    c_r1 = branch("c-r1", {"olddir/a.txt": "a\n", "olddir/b.txt": "b\n"})
    h_r1 = branch("h-r1", {"olddir/a.txt": None, "olddir/b.txt": None, "newdir/a.txt": "a\n", "newdir/b.txt": "b\n"}, frm=c_r1)
    m_r1 = branch("m-r1", {"olddir/new.sh": "echo\n"}, frm=c_r1)
    g("config", "merge.directoryRenames", "true")
    try:
        rc, mg = merged(h_r1, m_r1, {"newdir/new.sh": None, "olddir/new.sh": "echo\n"})
        auto = text(git(repo_dir, "merge-tree", "--write-tree", h_r1, m_r1).stdout).split()[0]
        check("plan: a merge that keeps a path where git's own merge relocated it counts that path on both sides (R1)",
              rc == 0 and "newdir/new.sh" in text(git(repo_dir, "ls-tree", "-r", "--name-only", auto).stdout).split()
              and plan(h_r1, m_r1, merge=mg, b=c_r1)["areas"] == "intake,driver,lint")
    finally:
        g("config", "--unset", "merge.directoryRenames")
    # A conflict counts every path either side changed on both: HEAD's own
    # mc.py edit, kept by the resolution, with MAIN's README edit (mct).
    h_dmc = branch("h-dmc", {"mc.py": "x = 4\n"}, frm=h_doc)
    rc, mg = merged(h_dmc, h_d2, {"README.md": "resolved\n"})
    check("plan: in a conflicted merge, a path one side changed counts on both sides", rc != 0
          and text(g("show", mg + ":mc.py").stdout) == "x = 4\n" and step(plan(h_dmc, h_d2, merge=mg), "mct") == "need")
    h_del = branch("h-del", {"Proof/Q.lean": None})
    m_qc = branch("m-qc", {"Proof/Q.lean": "def q := 1 -- c\n"})
    rc, mg = merged(h_del, m_qc, {})
    auto = text(git(repo_dir, "merge-tree", "--write-tree", h_del, m_qc, ok=(1,)).stdout).split()[0]
    p = plan(h_del, m_qc, merge=mg)
    check("plan: a modify/delete conflict resolved to git's own tree counts on both sides", rc != 0
          and text(g("rev-parse", mg + "^{tree}").stdout).strip() == auto and step(p, "build") == "need")
    check("plan: no --merge when HEAD and MAIN conflict is an error", raises(lambda: plan(h_del, m_qc)))
    buf = Buf()
    cmd_plan(repo, man, base, h_del, m_qc, merge=mg, out=buf)
    clean = Buf()
    cmd_plan(repo, man, base, h_mc, h_doc, out=clean)
    check("plan: a conflicted merge says so on a line of its own, a clean one does not",
          "\nconflicted merge: " in buf.text and "conflicted merge" not in clean.text)
    ran = os.path.join(scratch, "driver-ran")
    h_drv1 = branch("h-drv1", {".gitattributes": "notes/x.txt merge=custom\n", "notes/x.txt": "h\n"})
    m_drv1 = branch("m-drv1", {"notes/x.txt": "m\n"})
    g("config", "merge.custom.driver", f"touch '{ran}'; cp %B %A")
    try:
        check("plan: no --merge when a custom merge driver is configured is an error, and the driver does not run",
              raises(lambda: plan(h_drv1, m_drv1)) and not os.path.exists(ran)
              and step(plan(h_mc, h_doc, merge=merged(h_mc, h_doc, {})[1]), "mct") == "skip")
    finally:
        g("config", "--unset", "merge.custom.driver")
    saved_min = GIT_MIN
    globals()["GIT_MIN"] = (99, 0)
    try:
        check("plan: a git older than GIT_MIN is an error", raises(lambda: plan(h_mc, h_doc)))
    finally:
        globals()["GIT_MIN"] = saved_min
    rc, mg = merged(h_mc, m_alias, {})
    check("plan: a clean merge git made itself adds nothing", rc == 0 and plan(h_mc, m_alias, merge=mg) == plan(h_mc, m_alias))
    check("plan: --merge of a commit that is not the merge of HEAD and MAIN is an error", raises(lambda: plan(h_doc, h_d2, merge=h_mc)))
    check("plan: an empty --merge is an error (exit 2)", cli("plan", base, h_doc, m_doc, "--merge", "", "--manifest", man)[0] == 2)
    check("plan: a BASE that is not an ancestor of both tips is an error", raises(lambda: plan(base, h_mc, b=h_doc)))
    # a rename carries the other side's edit
    h_ren = branch("h-ren", {"draft.txt": None, "Drv/Trial.lean": "def dr := 1\n", "Drv/Main.lean": "import Drv.Core\nimport Drv.Trial\n"})
    m_dr = branch("m-dr", {"draft.txt": "def dr := 2\n"})
    p = plan(h_ren, m_dr)
    check("plan: a rename on one side carries the other side's edit of the old path to the new one (ax takes .lean "
          "files only: MAIN's draft.txt counts as Drv/Trial.lean)",
          step(p, "ax") == "need" and "main Drv/Trial.lean" in p["ax"] and step(p, "build") == "need")
    # the manifest's area list against run.sh
    mm = load_manifest(PLANT_MANIFEST, "m")
    check("manifest: an area of run.sh without an entry is reported",
          manifest_errors(mm, PLANT_RUNSH.replace('  "lint: lint"\n', '  "lint: lint"\n  "lake: lake"\n'))
          == ["area lake has no [[area]] entry in the manifest"])
    check("manifest: an entry of no area is reported",
          manifest_errors(mm, PLANT_RUNSH.replace('  "lint: lint"\n', "").replace("if area lint; then\necho lint\nfi # lint\n", ""))
          == ["[[area]] lint is not an area of tests/run.sh"])
    check("manifest: an area listed twice in run.sh is an error",
          raises(lambda: manifest_errors(mm, PLANT_RUNSH.replace('  "lint: lint"\n', '  "lint: lint"\n  "driver: again"\n'))))


def main(argv):
    opts, rest, i = {}, [], 0
    while i < len(argv):
        if argv[i] in ("--manifest", "--merge", "--repo"):
            if i + 1 >= len(argv) or argv[i] in opts:
                print(f"regate_plan: {argv[i]} needs one value, once", file=sys.stderr)
                return 2
            if argv[i] != "--merge" and not argv[i + 1]:
                print(f"regate_plan: {argv[i]} is empty", file=sys.stderr)
                return 2
            opts[argv[i]] = argv[i + 1]
            i += 2
        else:
            rest.append(argv[i])
            i += 1
    try:
        if rest == ["--selftest"] and not opts:
            return selftest()
        if len(rest) == 4 and (rest[0] == "plan" or (rest[0] == "changed" and "--merge" not in opts)):
            repo = Repo(opts.get("--repo", os.getcwd()))
            if rest[0] == "changed":
                return cmd_changed(repo, opts.get("--manifest"), rest[1], rest[2], rest[3])
            return cmd_plan(repo, opts.get("--manifest"), rest[1], rest[2], rest[3], merge=opts.get("--merge"))
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    except PlanError as e:
        print(f"regate_plan: {e}", file=sys.stderr)
        return 2
    except Exception as e:  # anything unforeseen is an error, never "no input changed"
        print(f"regate_plan: {type(e).__name__}: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
