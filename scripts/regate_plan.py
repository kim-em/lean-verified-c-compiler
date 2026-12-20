#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""regate_plan.py: which merge-gate checks and test areas a merge must re-run.

Usage: python3 -I scripts/regate_plan.py changed CHECK BASE HEAD [--repo DIR] [--manifest FILE]
       python3 -I scripts/regate_plan.py plan BASE HEAD MAIN [--merge MERGE] [--repo DIR] [--manifest FILE]
       python3 -I scripts/regate_plan.py --selftest
(Python 3.7 or later; Git 2.40 or later, for `git merge-tree --write-tree`
and `--attr-source`.
DIR is the repository, a checkout or a bare one; by default the one
holding the current directory. Files are read at the revisions named,
never from a working tree. `plan` has git merge HEAD and MAIN itself,
with HEAD's .gitattributes and the repository's configuration (merge
drivers, rename settings), writing objects into its store.)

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
an error. The command prints one line per step:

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
                          manifest entry is always named.

Each check line says need when both dH and dM changed one of its inputs.
R1: every path git reports as conflicted when it merges HEAD and MAIN
itself, and every path in which MERGE differs from that merge, counts as
changed on both sides. When git's merge has a conflict (some conflicts
name no file), every path either side or the merge changed counts on
both instead. A path in which the merge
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
reads, which is the point to trust and to review. A gate that skips a
step should keep this script's output as its evidence.

What counts as a changed input of an entry:
  - tests/run.sh, for an area: if the entry says `runsh_whole`, any
    change; otherwise a change whose deleted or inserted lines lie in the
    area's block (`if area NAME; then` to `fi # NAME`, or the guarded loop
    `for h in A B; do` / `area "$h" || continue` to `done`), or outside
    every block (the shared setup), which counts for every area. So does
    a mode change, a change git shows no lines for, a change counted by
    R1, and any change when the blocks at either end are not well formed.
    This rule comes before the globs;
  - otherwise a path that matches `include`, or matches `paths` and no
    `exclude`;
  - for an entry with a closure (`closure`, `closure_lists`,
    `closure_files`, `closure_auto`), a .lean file counts only if its
    module is in the import closure of the roots, or the file matches
    `lean_paths`, or (`closure_auto`) the test scripts name it. The import
    lines are read at every revision named, joined. An import of another
    package's module is not followed. A header this script cannot read,
    or a link where Lake looks for sources, makes the closure every
    module;
  - with `comment_lean`, a .lean file whose change is only in comments
    does not count. That is decided conservatively: the two versions
    must be equal once the text of each line comment, and the inside of
    each ordinary block comment that ends its line, are taken out, with
    the line breaks kept. So no token changes line or column. Doc
    comments (`/--`, `/-!`), the comment delimiters, string, character
    and raw-string literals and «names» all count as code. A file with
    an interpolated string (`!"`), or one the scan cannot read, counts as
    changed. So does a file some Lean file names (`X.lean`) or that may
    itself read source (`readFile`, `getFileMap`, ...), and every file
    when some Lean code (outside comments) may see comments: source maps
    or syntax trivia (`getTrailing`, `SourceInfo`, ...), at any revision
    named. This is for checks that only elaborate the Lean;
  - with `symlinks`: when the tree has a symbolic link at any revision,
    every path (a link can lead anywhere).
"""

import json
import os
import posixpath
import re
import shutil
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
        "closure_files": list, "closure_auto": bool, "lean_paths": list, "comment_lean": bool, "runsh_whole": bool,
        "symlinks": bool}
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


def area_list(s):
    """The area names of run.sh's area_list, in order."""
    m = re.search(r"^area_list=\(\n(.*?)^\)", s or "", re.M | re.S)
    if not m:
        raise PlanError("tests/run.sh: no area_list")
    if len(re.findall(r"\barea_list(?:\+?=|\[[^\]]*\]\+?=)", s)) != 1 or re.search(r"\b(?:unset|declare|readarray|mapfile)\b[^\n]*\barea_list\b", s):
        raise PlanError("tests/run.sh: area_list is assigned or changed outside its declaration")
    out = []
    for l in m.group(1).splitlines():
        if not l.strip() or l.strip().startswith("#"):
            continue
        mm = re.fullmatch(r'\s*"([a-z-]+): [^"$`\\]*"\s*', l)
        if not mm:
            raise PlanError(f"tests/run.sh: an area_list item this script cannot read: {l.strip()[:60]!r}")
        out.append(mm.group(1))
    return out


def manifest_errors(man, runsh_text):
    """Areas of run.sh's area_list without an entry, entries of no area, and areas listed twice."""
    want = area_list(runsh_text)
    errs = [f"area {a} is listed {want.count(a)} times in tests/run.sh" for a in sorted(set(want)) if want.count(a) > 1]
    errs += [f"area {a} has no [[area]] entry in the manifest" for a in dict.fromkeys(want) if a not in man["area"]]
    errs += [f"[[area]] {a} is not an area of tests/run.sh" for a in man["area"] if a not in want]
    return errs


def manifests(repo, revs, override, lenient=()):
    """The manifest versions to use: the file OVERRIDE, or the manifest at
    each of REVS that has one, each checked against run.sh at its revision
    (not one of LENIENT: the merge's, whose areas `plan` checks itself)."""
    if override:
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


def scan_lean(s, compare=True):
    """S with comments masked. COMPARE: for comment_only, where only text
    that cannot move or change a token is masked: the text of a line
    comment, and the inside of an ordinary block comment that ends its
    line (its line breaks kept, so no token changes line or column).
    Doc comments (`/--`, `/-!`) and everything else are kept as they are.
    Otherwise (to find commands): every comment and literal becomes a
    space. Raises ScanError where the scan is not exact (an interpolated
    string, when COMPARE; anything unterminated)."""
    out, i, n = [], 0, len(s)
    while i < n:
        c = s[i]
        if s.startswith("--", i):
            j = s.find("\n", i)
            j = n if j < 0 else j
            out.append("--" if compare else " ")
            i = j
        elif s.startswith("/-", i):
            j = block_end(s, i)
            body = s[i:j]
            k = s.find("\n", j)
            rest = s[j:n if k < 0 else k].strip()
            if not compare:
                out.append(" " + "\n" * body.count("\n"))
            elif body.startswith(("/--", "/-!")) or not (rest == "" or rest.startswith("--")):
                out.append(body)
            else:
                out.append("/-" + "\n" * body.count("\n") + "-/")
            i = j
        elif c == '"' or (c == "r" and re.match(r'r#*"', s[i:i + 256]) and (i == 0 or not ID_CHAR.match(s[i - 1]))):
            if compare and i > 0 and s[i - 1] == "!":
                raise ScanError("an interpolated string")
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
            out.append(s[i:j] if compare else " " + "\n" * s.count("\n", i, j))
            i = j
        elif c == "'" and (i == 0 or not ID_CHAR.match(s[i - 1])) and CHAR_LIT.match(s, i):
            j = CHAR_LIT.match(s, i).end()
            out.append(s[i:j] if compare else " ")
            i = j
        elif c == "«":
            j = s.find("»", i)
            if j < 0:
                raise ScanError("unterminated «name»")
            out.append(s[i:j + 1] if compare else " " + "\n" * s.count("\n", i, j))
            i = j + 1
        else:
            out.append(c)
            i += 1
    return "".join(out)


def comment_only(old, new):
    """Whether OLD and NEW (one .lean file's texts; None: absent) differ only in masked comment text."""
    if old is None or new is None or has_bad_utf8(old) or has_bad_utf8(new):
        return False
    try:
        return scan_lean(old) == scan_lean(new)
    except ScanError:
        return False


NAME_PART = r"(?:«[^»]*»|[^\W\d][^\s.«»()\[\]{},:;\"`@#$%^&*+=<>|\\/~-]*)"
NAME = re.compile(NAME_PART + r"(?:\." + NAME_PART + r")*", re.U)
ANY_IMPORT = re.compile(r"^\s*(?:(?:public|meta|private)\s+)*import\b", re.M)


def name_parts(name):
    return ".".join(p[1:-1] if p.startswith("«") and p.endswith("»") else p for p in re.findall(NAME_PART, name))


def header(s, i=0):
    """(imports, end) of the Lean header at I of S; imports is None when a
    name does not end at a blank or a comment."""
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
        i = skip_trivia(s, m.end())
        m = re.compile(r"all(?=\s|/-|--)").match(s, i)
        if m:
            i = skip_trivia(s, m.end())
        m = NAME.match(s, i)
        if not m or not re.compile(r"\s|/-|--|\Z").match(s, m.end()):
            return None, i
        out.append(name_parts(m.group(0)))
        i = m.end()


def imports_of(s):
    """The modules S's header imports, or None if the header cannot be
    read: a name that does not end at a blank or a comment, or an `import`
    command (outside comments and literals) after where the reading
    stopped."""
    try:
        out, i = header(s)
        if out is None or ANY_IMPORT.search(scan_lean(s[i:], compare=False)):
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


def target_roots(lf):
    """{target name: root modules} of lakefile.toml's executables and libraries."""
    out = {}
    for t in targets_of(lf, "lean_exe"):
        if isinstance(t.get("name"), str):
            out[t["name"]] = [t.get("root", t["name"])]
    for t in targets_of(lf, "lean_lib"):
        if isinstance(t.get("name"), str):
            rs = t.get("roots", [t["name"]])
            out[t["name"]] = [x for x in rs if isinstance(x, str)] if isinstance(rs, list) else []
    return out


PREREQ_KEYS = ("needs", "extraDepTargets")
# Lean that can read source text, its own or another file's.
SOURCE_READ = re.compile(r"\b(?:getFileMap|getInputContext|getFileName|include_str|readFile|readBinFile|IO\.FS\.lines|"
                         r"IO\.FS\.Handle|FileMap)\b")


# Lean that can see comments from anywhere: source maps, syntax trivia.
TRIVIA_API = re.compile(r"\b(?:getTrailing|getLeading|SourceInfo|getHeadInfo|getTailInfo|getFileMap|getInputContext|"
                        r"getFileName|FileMap|include_str)\b")


class Graph:
    """The import graph of the repository's own modules at a set of revisions, joined."""

    def __init__(self, repo, revs):
        self.repo, self.revs, self.edges, self.files = repo, list(revs), {}, {}
        self.unknown = set()  # modules whose header could not be read
        self.closures = {}  # Side.closure's, shared by the sides
        self.imports = {}  # blob to imports_of
        self.mentions = set()  # the .lean file names Lean text names
        self.readers = set()  # the .lean files that may read Lean source
        self.trivia = False  # some Lean code may see comments (source maps, syntax trivia)
        self.lake = []
        self.wide = False  # a link Lean or Lake may follow: every module counts
        for r in revs:
            s = repo.show(r, "lakefile.toml")
            lf = lakefile(s)
            self.lake.append(lf)
            dirs = src_dirs(lf, s)
            tree = repo.tree(r)
            if any(mode == "120000" and (p.endswith(".lean") or any(d == p or d.startswith(p + "/") for d in dirs))
                   for p, (mode, o) in tree.items()):
                self.wide = True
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
                    self.mentions.update(posixpath.basename(x) for x in LEAN_PATH.findall(t))
                    if SOURCE_READ.search(t):
                        self.readers.add(p)
                    if TRIVIA_API.search(t):
                        try:
                            code = scan_lean(t, compare=False)
                        except ScanError:
                            code = t
                        if TRIVIA_API.search(code):
                            self.trivia = True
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


LAKE_BUILD = re.compile(r"(?<![\w.-])lake\b(?!/)([^\n;&|]{0,80}?)(?<=[\s\"',])build\b(?!/)([^\n;&|<>`\])}=\\]*)")
EMBEDDED_IMPORT = re.compile(r"^[ \t]*(?:module|(?:(?:public|meta|private)[ \t]+)*import)\b", re.M)
MODULE_WORD = re.compile(r"(?<![\w.])[A-Z][\w']*(?:\.[\w']+)+")
LEAN_PATH = re.compile(r"[\w./-]+\.lean\b")
MESSAGE = re.compile(r"\b(?:echo|printf|fail|pass|skip)\s+([\"'])")
# The unit tests of the tools (tests/*_test.py, tests/workflow_check.py)
# are run by the scripts, tracker and workflows areas, which have no
# automatic closure: scripts and tracker take every Lean file, and
# workflow_check.py builds and imports no Lean.
SCRIPT_FILE = re.compile(r"tests/(?!(?:[^/]*_test|workflow_check)\.py\Z).*\.(?:sh|py)\Z")


def not_a_build(before):
    """Whether `lake ... build` after BEFORE (the text before it on its
    line) is no build of this package: in a shell comment, inside a
    message's quoted text, or run.sh's lake_run (the lake area's scratch
    package) in the same command."""
    if before.lstrip().startswith("#"):
        return True
    m = None
    for m in MESSAGE.finditer(before):
        pass
    if m and before.count(m.group(1), m.end()) % 2 == 0 and "$(" not in before[m.end():] and "`" not in before[m.end():]:
        return True  # the message's string is still open, and no command substitution
    return bool(re.search(r"\blake_run\s+(?:\S+\s+)*$", re.split(r";|&&|\|\|", before)[-1]))


def auto_roots(repo, graph):
    """For `closure_auto`: (roots, files). The roots are every executable's
    root; the imports of the .lean files under tests/ and scripts/, of the
    .lean files a test script names by path, and of Lean text embedded in
    a script (read as a header from each line starting `module` or an
    import; every module if it cannot be read); every module a script
    names; and what each `lake ... build` of a test script builds: a
    target's roots (every module, for a library with `globs`), a module
    (`+M`, whatever target has its name), the `defaultTargets` for a bare
    one, and every module for an argument it cannot classify (a variable,
    an unknown word) or defaults it cannot resolve. Not counted: one in a
    shell comment, in a message's quoted text (outside a command
    substitution), or in the lake area's scratch package (lake_run). The
    files are the .lean files a script names by path. A test script is a
    .sh or .py file under tests/, run.sh included, but not the tools' unit
    tests (the end-to-end areas run neither them nor a script under
    scripts/ that builds or imports Lean; checked 21 Dec 2026)."""
    roots, named = set(), set()
    mods = set(graph.files)
    for r, lf in zip(graph.revs, graph.lake):
        targets = target_roots(lf)
        globbed = {t.get("name") for t in targets_of(lf, "lean_lib") if "globs" in t}
        defaults = lf.get("defaultTargets") if lf is not None else None
        if isinstance(defaults, list) and all(isinstance(d, str) for d in defaults):
            bare = set()
            for d in defaults:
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
        scripts = [(p, o) for p, (mode, o) in tree.items() if SCRIPT_FILE.match(p)]
        for t in repo.blobs([o for _, o in scripts]):
            t = t.replace("\\\n", " ")
            for m in LAKE_BUILD.finditer(t):
                if not_a_build(t[t.rfind("\n", 0, m.start()) + 1:m.start()]):
                    continue
                words = []
                for w in re.split(r"[\s\"',\[(]+", re.split(r"\s\d*$", m.group(2).rstrip())[0] if re.search(r"\s\d+$", m.group(2).rstrip()) else m.group(2)):
                    if w.startswith("#"):
                        break
                    if w and not w.startswith("-"):
                        words.append(w)
                if not words:
                    roots |= bare
                for w in words:
                    if w.startswith("+"):  # a module, whatever target has its name
                        w = w[1:].split(":")[0]
                        roots |= {w} if w in mods else mods
                        continue
                    w = w.split(":")[0]
                    if w in globbed:
                        roots |= mods
                    elif w in targets:
                        roots.update(targets[w])
                    elif w in mods:
                        roots.add(w)
                    else:
                        roots |= mods  # a variable or a word this scan cannot classify
            for m in EMBEDDED_IMPORT.finditer(t):
                try:
                    imps, _ = header(t, m.start())
                except ScanError:
                    imps = None
                roots |= mods if imps is None else set(imps)
            roots.update(w for w in MODULE_WORD.findall(t) if w in mods)
            named.update(LEAN_PATH.findall(t))
    files = set()
    if named:
        allf = graph.everything()
        for n in named:
            n = n.lstrip("./")
            files.update(f for f in allf if f == n or f.endswith("/" + n))
        for r in graph.revs:
            tree = repo.tree(r)
            ent = [tree[f][1] for f in files if f in tree]
            for t in repo.blobs(ent):
                imps = imports_of(t)
                roots |= mods if imps is None else set(imps)
    return roots, files


# --- run.sh's area blocks ----------------------------------------------------

SH_KEYWORDS = {"if", "then", "else", "elif", "fi", "case", "esac", "for", "while", "until", "do", "done"}


def shell_keywords(lines):
    """For each line, the reserved words at a command's start, in order
    (outside quotes, command substitutions, comments and here-documents);
    None at the end if one of those is left open."""
    out, stack, pending, doc = [], [], [], None
    for l in lines:
        kws = []
        if doc is not None:
            if (l.lstrip("\t") if doc[1] else l) == doc[0]:
                doc = None
            out.append(kws)
            continue
        i, n, start, word = 0, len(l), True, ""

        def end_word():
            nonlocal start, word
            if word:
                if start and word in SH_KEYWORDS:
                    kws.append(word)
                    start = word in ("then", "else", "elif", "do", "if", "while", "until")
                else:
                    start = False
            word = ""
        while i < n:
            c = l[i]
            top = stack[-1] if stack else None
            if top == "'":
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
                    i += 2
                elif c == '"':
                    stack.pop()
                    i += 1
                elif l.startswith("$(", i):
                    stack.append(["(", 0])
                    i += 2
                elif c == "`":
                    stack.append("`")
                    i += 1
                else:
                    i += 1
            else:  # code: the top level, or inside $( )
                sub = isinstance(top, list)
                if c in "'\"`":
                    stack.append(c)
                    word += "q"
                    i += 1
                elif c == "\\":
                    word += "q"
                    i += 2
                elif c == "#" and not word and (i == 0 or l[i - 1] in " \t;&|()"):
                    break
                elif l.startswith("$(", i):
                    stack.append(["(", 0])
                    word += "v"
                    i += 2
                elif c == "$" and l.startswith("${", i):
                    j = l.find("}", i)
                    word += "v"
                    i = n if j < 0 else j + 1
                elif sub and c == "(":
                    top[1] += 1
                    i += 1
                elif sub and c == ")":
                    if top[1]:
                        top[1] -= 1
                    else:
                        stack.pop()
                    i += 1
                elif sub:
                    i += 1
                elif l.startswith("<<<", i):
                    end_word()
                    i += 3
                elif l.startswith("<<", i):
                    m = re.match(r"<<(-?)\s*(['\"]?)([\w.-]+)\2", l[i:])
                    if m:
                        pending.append((m.group(3), bool(m.group(1))))
                        i += m.end()
                    else:
                        i += 2
                    end_word()
                elif c in ";&|(){}":
                    end_word()
                    start = True
                    i += 1
                elif c.isspace():
                    end_word()
                    i += 1
                else:
                    word += c
                    i += 1
        if not stack:
            end_word()
            if pending:
                doc = pending.pop(0)
                if pending:
                    return out + [kws, None]  # two here-documents on a line: not followed
        out.append(kws)
    return out + ([None] if stack or doc else [])


def runsh_owners(s):
    """Line number (1-based) to the set of areas whose block holds it
    (empty: no block), or None if this script cannot establish the blocks.
    A block is `if area NAME; then` to its `fi # NAME`, `if area A || area
    B ...; then` to its `fi` (both at the start of a line, the `fi` ending
    the `if` by the shell's nesting), or the guarded loop `for h in A B; do`
    / `area "$h" || continue` to `done`. Not well formed: an `else` or
    `elif` of a block's own `if`, a block opened inside another, a closing
    marker that does not close the block open (or none), a block or a
    quote left open."""
    lines = (s or "").split("\n")
    kw = shell_keywords(lines)
    if kw and kw[-1] is None:
        return None
    owner, cur, depth, loop, marker = {}, None, 0, None, None
    for n, l in enumerate(lines, 1):
        k = kw[n - 1] if n - 1 < len(kw) else []
        if cur is None and loop is None:
            m = re.match(r"if area ([a-z-]+); then$", l)
            mm = re.match(r"if area [a-z-]+(?: \|\| area [a-z-]+)+; then$", l)
            if m or mm:
                cur = {m.group(1)} if m else set(re.findall(r"area ([a-z-]+)", l))
                marker = f"fi # {m.group(1)}" if m else None
                depth = 1
                owner[n] = cur
                continue
            m = re.match(r"for h in ([a-z -]+); do$", l)
            if m and n < len(lines) and re.match(r'\s+area "\$h" \|\| continue$', lines[n]):
                loop = set(m.group(1).split())
                owner[n] = loop
                continue
            if re.match(r"\s*(?:if|elif|while|until)\s+area\b|fi #", l):
                return None
            owner[n] = set()
            continue
        owner[n] = cur or loop
        if loop is not None:
            if re.match(r"\s*(?:if|elif)\s+area\b|for h in", l):
                return None
            if l == "done":
                loop = None
            continue
        if re.match(r"\s*(?:if|elif|while|until)\s+area\b", l):
            return None
        for i, w in enumerate(k):
            if w == "if":
                depth += 1
            elif w in ("else", "elif") and depth == 1:
                return None
            elif w == "fi":
                depth -= 1
                if depth == 0:
                    if i != len(k) - 1 or not (l == marker if marker else re.match(r"fi\b", l)):
                        return None
                    cur = None
    return None if cur or loop else owner


def runsh_areas(repo, a, b, areas):
    """The areas the change A..B of tests/run.sh touches; every area when
    it touches a line outside every block, the mode, or no line git shows,
    or when the blocks at either end are not well formed."""
    ea, eb = repo.tree(a).get(RUNSH), repo.tree(b).get(RUNSH)
    if ea == eb:
        return set()
    if ea is None or eb is None or ea[0] != eb[0]:
        return set(areas)
    ob, nb = runsh_owners(repo.show(a, RUNSH)), runsh_owners(repo.show(b, RUNSH))
    if ob is None or nb is None:
        return set(areas)
    diff = text(git(repo.path, "diff", "--no-renames", "--no-ext-diff", "--no-textconv", "--text", "-U0", a, b,
                    "--", ":(top,literal)" + RUNSH).stdout)
    hit, hunks = set(), 0
    for m in re.finditer(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", diff, re.M):
        hunks += 1
        os_, oc = int(m.group(1)), int(m.group(2) if m.group(2) is not None else 1)
        ns, nc = int(m.group(3)), int(m.group(4) if m.group(4) is not None else 1)
        for o in [ob.get(k) for k in range(os_, os_ + oc)] + [nb.get(k) for k in range(ns, ns + nc)]:
            if not o:
                return set(areas)
            hit |= o
    return hit if hunks else set(areas)


# --- Inputs ------------------------------------------------------------------

class Side:
    """One side's change, BASE..TIP, with what the rules need of it. EXTRA
    are paths counted as changed by hand (R1) or carried by a rename."""

    def __init__(self, repo, base, tip, graph, areas, extra=()):
        self.repo, self.base, self.tip, self.graph, self.areas = repo, base, tip, graph, list(areas)
        self.extra = set(extra)
        self.files = sorted(set(repo.changed(base, tip)) | self.extra)
        self._comment, self._runsh, self._links = {}, None, None

    def comment_only(self, f):
        """A comment-only change, under the scan, of a file no Lean reads as
        text: not one some Lean file names (`X.lean`), and not one that
        itself may read source, at any revision named; and none at all if
        some Lean code there may see comments (source maps, syntax trivia)."""
        if f in self.extra or self.graph.trivia or posixpath.basename(f) in self.graph.mentions or f in self.graph.readers:
            return False
        if f not in self._comment:
            self._comment[f] = comment_only(self.repo.show(self.base, f), self.repo.show(self.tip, f))
        return self._comment[f]

    def runsh(self):
        if self._runsh is None:
            self._runsh = set(self.areas) if RUNSH in self.extra else runsh_areas(self.repo, self.base, self.tip, self.areas)
        return self._runsh

    def inputs(self, mans, kind, name):
        """The files of this side that are inputs of NAME under any manifest version of MANS."""
        ents = [m[kind][name] for m in mans if name in m[kind]]
        return [f for f in self.files if any(self.counts(e, kind, name, f) for e in ents)]

    def counts(self, e, kind, name, f):
        rx = e["rx"]
        if e.get("symlinks") and self.symlinked(f):
            return True
        if kind == "area" and f == RUNSH:
            return bool(e.get("runsh_whole")) or name in self.runsh()
        ok = any(r.match(f) for r in rx["include"]) or (
            any(r.match(f) for r in rx["paths"]) and not any(r.match(f) for r in rx["exclude"]))
        if not ok:
            return False
        if f.endswith(".lean"):
            if any(e.get(k) for k in CLOSURE_KEYS) and not any(r.match(f) for r in rx["lean_paths"]) \
                    and f not in self.closure(e):
                return False
            if e.get("comment_lean") and self.comment_only(f):
                return False
        return True

    def symlinked(self, f):
        """For `symlinks`: every path, if the tree has a symbolic link at any
        revision (a link can lead anywhere; the repository has none)."""
        if self._links is None:
            self._links = any(mode == "120000" for r in self.graph.revs for mode, o in self.repo.tree(r).values())
        return self._links

    def closure(self, e):
        key = json.dumps([e.get(k) for k in CLOSURE_KEYS])
        if key not in self.graph.closures:
            roots, files = set(e.get("closure", [])), set()
            for r in self.graph.revs:
                for lst in e.get("closure_lists", []):
                    for l in (self.repo.show(r, lst) or "").splitlines():
                        l = l.strip()
                        if l and not l.startswith("#"):
                            roots.add(l.split()[0])
                for p, (mode, o) in self.repo.tree(r).items():
                    if any(rx.match(p) for rx in e["rx"]["closure_files"]):
                        imps = imports_of(self.repo.blobs([o])[0])
                        roots |= set(self.graph.files) if imps is None else set(imps)
                        files.add(p)
            if e.get("closure_auto"):
                ar, af = auto_roots(self.repo, self.graph)
                roots |= ar
                files |= af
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


def cmd_plan(repo, man_path, base, head, main, merge=None, out=sys.stdout):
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
    made = sorted(both | (set(repo.changed(m, e)) - dh) | (set(repo.changed(h, e)) - dm))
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

    co = comment_only
    check("scan: a line comment's text is comment-only", co("def f := 1 -- a\n", "def f := 1 -- bb\n"))
    check("scan: removing a line comment is code (its line changes)", not co("def f := 1 -- a\n", "def f := 1\n"))
    check("scan: the text of a block comment that ends its line is comment-only",
          co("/- a /- b -/\n c -/\ndef f := 1 /- x -/\n", "/- x\n y -/\ndef f := 1 /- yy -/\n"))
    check("scan: a block comment gaining a line is code (positions move)", not co("/- a -/\ndef f := 1\n", "/- a\n -/\ndef f := 1\n"))
    check("scan: an inline block comment before code is code (columns move)",
          not co("def o := f /- e -/ a\n", "def o := f /- longer -/ a\n"))
    check("scan: a block comment becoming a module doc is code", not co("/- x -/\nimport A\n", "/-! x -/\nimport A\n"))
    check("scan: a module doc's text is code", not co("/-! x -/\ndef f := 1\n", "/-! y -/\ndef f := 1\n"))
    check("scan: a declaration's docstring text is code", not co("/-- a. -/\ndef f := 1\n", "/-- b. -/\ndef f := 1\n"))
    check("scan: a docstring #guard_msgs reads is code",
          not co('/-- info: 1 -/\n#guard_msgs in #eval 1\n', '/-- info: 2 -/\n#guard_msgs in #eval 1\n'))
    check("scan: a comment line inserted before a position-sensitive guard is code",
          not co("#guard_msgs (positions:=true) in\n#check Nat\n", "-- c\n#guard_msgs (positions:=true) in\n#check Nat\n"))
    check("scan: a changed definition is code", not co("def f := 1\n", "def f := 2\n"))
    check("scan: removing an inline block comment that separates tokens is code", not co("def o := f/- e -/a\n", "def o := fa\n"))
    check("scan: an interpolated string is code", not co('def s := s!"{ "v -- a" }"\n', 'def s := s!"{ "v -- b" }"\n'))
    check("scan: `--` inside a string is not a comment", not co('def s := "a -- b"\n', 'def s := "a -- c"\n'))
    check("scan: a trailing blank after code is code", not co("def f := 1 \n", "def f := 1\n"))
    check("scan: a character literal '\"' does not open a string",
          co("def c := '\"' -- x\ndef d := 1\n", "def c := '\"' -- y\ndef d := 1\n"))
    check("scan: a primed name is not a character literal", not co("def f' := 1\ndef g' := 2\n", "def f' := 1\ndef g' := 3\n"))
    check("scan: a raw string's `--` is kept", not co('def s := r#"a -- b"#\n', 'def s := r#"a -- c"#\n'))
    check("scan: a «name» is kept exactly, its trailing blank too", not co("def «a \nb» := 1\n", "def «a\nb» := 1\n"))
    check("scan: an unterminated comment counts as changed", not co("/- x\ndef f := 1\n", "/- y\ndef f := 1\n"))
    check("scan: an added file counts as changed", not co(None, "def f := 1\n"))
    check("imports: the header's imports, not a commented one, not one after the header",
          imports_of("/-! doc\nimport X -/\nmodule\nimport A.B\n-- import C\n/- import D -/\nimport E -- c\n"
                     "public import G\nimport all H\nimport\n  I.J\nimport «K».L\nimport M /- x\ny -/\nimport N\n\ndef f := 1\n"
                     "/-- a docstring's\nimport Z -/\ndef g := 2\n") == ["A.B", "E", "G", "H", "I.J", "K.L", "M", "N"])
    check("imports: an import after where the header could be read: unknown (everything)",
          imports_of("import A\ndef f := 1\nimport B\n") is None)
    check("imports: a name is read to its end", imports_of("import Lib.Num℘\n") == ["Lib.Num℘"]
          and imports_of("import Lib.Num+\n") is None)
    check("glob: **/*.md matches a top-level file and a nested one, not a .mdx",
          all(glob_re("**/*.md").match(x) for x in ("a.md", "d/e/a.md")) and not glob_re("**/*.md").match("a.mdx"))
    check("glob: * stays within a directory, ** spans a newline",
          bool(glob_re("scripts/*.lean").match("scripts/A.lean")) and not glob_re("scripts/*.lean").match("scripts/x/A.lean")
          and bool(glob_re("**").match("a\nb/c")))
    check("run.sh owners: the guarded loop's lines belong to its areas, the next line to none",
          runsh_owners('for h in difftest abi; do\n  area "$h" || continue\n  x\ndone\ny')
          == {1: {"difftest", "abi"}, 2: {"difftest", "abi"}, 3: {"difftest", "abi"}, 4: {"difftest", "abi"}, 5: set()})
    check("run.sh owners: a closing marker naming no open block, or a block left open: not well formed",
          runsh_owners("if area a; then\nx\nfi # end a\nif area b; then\ny\nfi # b\n") is None
          and runsh_owners("if area a; then\nx\n") is None and runsh_owners("x\nfi # a\n") is None)
    check("run.sh area_list: an item this script cannot read is an error",
          raises(lambda: area_list("area_list=(\n  \"a: x\"\n  'b: y'\n)\n")))
    check("run.sh area_list: an append elsewhere is an error",
          raises(lambda: area_list('area_list=(\n  "a: x"\n)\narea_list+=("b: y")\n')))
    check("run.sh owners: an else of an area block's own if is not well formed; a nested one is",
          runsh_owners("if area a; then\nx\nelse\ny\nfi # a\n") is None
          and runsh_owners('if area a; then\nif [ 1 ]; then x\nelse y; fi\necho "fi # a"\ncat <<EOF\nfi # a\nEOF\nfi # a\n')
          == {1: {"a"}, 2: {"a"}, 3: {"a"}, 4: {"a"}, 5: {"a"}, 6: {"a"}, 7: {"a"}, 8: {"a"}, 9: set()})
    check("run.sh owners: a compound guard's lines belong to each of its areas",
          runsh_owners("if area a || area b; then\nx\nfi\ny\n") == {1: {"a", "b"}, 2: {"a", "b"}, 3: {"a", "b"}, 4: set(), 5: set()})
    try:
        with open(os.path.join(ROOT, RUNSH), encoding="utf-8") as f:
            real = runsh_owners(f.read())
        check("run.sh owners: this repository's tests/run.sh has well-formed blocks, each area's lines its own",
              real is not None and {a for v in real.values() for a in v} >= set(area_list(open(os.path.join(ROOT, RUNSH), encoding="utf-8").read())))
    except (OSError, PlanError) as e:
        check(f"run.sh owners: this repository's tests/run.sh: {e}", False)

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
comment_lean = true
[[check]]
name = "ax"
paths = ["**/*.lean"]
comment_lean = true
[[check]]
name = "deps"
paths = ["**/*.lean", "golden/**"]
closure_lists = ["thms.txt"]
comment_lean = true
[[check]]
name = "mct"
paths = ["**/*.lean", "mc.py"]
[[check]]
name = "docs"
paths = ["**/*.md", "docs/**"]
symlinks = true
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
runsh_whole = true
'''

PLANT_RUNSH = '''#!/usr/bin/env bash
area_list=(
  "intake: intake"
  "driver: driver"
  "lint: lint"
)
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
              '[[lean_lib]]\nname = "Alias"\nroots = ["Tool.W"]\n')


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

    def wide(precise, without_tomllib):
        # Without a TOML reader lakefile.toml's targets are unknown, and
        # closure_auto takes every module.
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
        "Tool/U.lean": "def u := 1\n", "Tool/W.lean": "def w := 1\n", "Solo.lean": "def solo := 1\n",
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

    # comment-only Lean: raw for mct, not for build
    h_cm = branch("h-cm", {"Spec/Def.lean": "def d := 1\n\n\n\n-- other\n"})
    m_code = branch("m-code", {"Spec/Def.lean": "def d := 2\n\n\n\n-- c\n", "Drv/Core.lean": "def core := 2\n"})
    check("plan: a comment-only change and a code change to one file, merged cleanly: build, ax and deps skip",
          steps(plan(h_cm, m_code))[1:4] == ("skip",) * 3)
    h_cm2 = branch("h-cm2", {"Proof/P.lean": "import Spec.Stmt\ntheorem p : True := trivial -- why\n\n\n\n-- end\n"})
    check("plan: a comment-only change on one side, code on the other: build, ax and deps skip; mct reads raw text",
          steps(plan(h_cm2, m_code)) == ("skip", "skip", "skip", "skip", "need", "skip", wide("none", "driver")))
    h_code = branch("h-code", {"Spec/Stmt.lean": "import Spec.Def\ndef s := Spec.Def.d + 0\n"})
    check("plan: the statements' closure changed on both sides: build, ax, deps, mct, no area",
          steps(plan(h_code, m_code)) == ("skip", "need", "need", "need", "need", "skip", wide("none", "driver")))
    h_proof = branch("h-proof", {"Proof/P.lean": "import Spec.Stmt\ntheorem p : True := by trivial -- x\n\n\n\n-- end\n"})
    check("plan: a proof outside the statements' closure: build, ax, mct; no deps, no area",
          steps(plan(h_proof, m_code)) == ("skip", "need", "need", "skip", "need", "skip", wide("none", "driver")))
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
    check("plan: closure_auto follows a `lake build` of a target to its roots (driver); closure does not (intake)",
          plan(h_w, m_alias)["areas"] == "driver")
    m_echo = branch("m-echo", {"tests/tool.sh": 'echo "building"; lake -d "$root" build \\\n  Alias\n'})
    check("plan: closure_auto reads `lake -d DIR build`, a continued line, and a build after a message",
          plan(h_w, m_echo)["areas"] == "driver")
    m_py = branch("m-py", {"tests/tool.py": 'subprocess.run(["lake", "build", "Alias"])\n'})
    check("plan: closure_auto reads a Python argument vector", plan(h_w, m_py)["areas"] == "driver")
    h_solo = branch("h-solo", {"Solo.lean": "def solo := 2\n"})
    m_emb = branch("m-emb", {"tests/tool.sh": "cat <<EOF\nimport Solo\nEOF\n"})
    check("plan: closure_auto follows Lean text embedded in a script", plan(h_solo, m_emb)["areas"] == "driver")
    h_u = branch("h-u", {"Tool/U.lean": "def u := 2\n"})
    m_path = branch("m-path", {"tests/tool.sh": "lake env lean --run Tool/U.lean\n"})
    check("plan: closure_auto counts a .lean file a script names by path", plan(h_u, m_path)["areas"] == "driver")
    m_bare = branch("m-bare", {"tests/tool.sh": 'lake build "$t"\n'})
    check("plan: closure_auto takes every module for a `lake build` of a variable", plan(h_solo, m_bare)["areas"] == "driver")
    m_sub = branch("m-sub", {"tests/tool.sh": 'echo "$(lake build Alias)"\nout=$(/usr/bin/lake build Alias)\n'})
    check("plan: closure_auto reads a build in a command substitution inside a message, and lake by its path",
          plan(h_w, m_sub)["areas"] == "driver")
    m_forced = branch("m-forced", {"tests/tool.sh": "lake build +Solo\n"})
    check("plan: closure_auto reads `+M` as a module", plan(h_solo, m_forced)["areas"] == "driver"
          and plan(h_w, m_forced)["areas"] == wide("none", "driver"))
    m_bare0 = branch("m-bare0", {"tests/tool.sh": "lake build\n"})
    check("plan: closure_auto takes the default targets for a bare `lake build`",
          plan(h_w, m_bare0)["areas"] == "driver" and plan(h_solo, m_bare0)["areas"] == wide("none", "driver"))
    m_embm = branch("m-embm", {"tests/tool.sh": "cat <<EOF\nmodule\npublic import\n  Solo\nEOF\n"})
    check("plan: closure_auto reads an embedded header with module, public and a line break", plan(h_solo, m_embm)["areas"] == "driver")
    m_needs = branch("m-needs", {"lakefile.toml": PLANT_LAKE.replace('root = "Drv.Main"\n', 'root = "Drv.Main"\nneeds = ["+Solo"]\n'),
                                 "tests/x.txt": "1\n"})
    check("plan: a target's `needs` makes every module count", plan(h_solo, m_needs)["areas"] == wide("intake,driver", "intake,driver,lint"))
    m_msg = branch("m-msg", {"tests/tool.sh": 'echo "run lake build $x"\nlake_run lake build $y\n  # lake build $z\n'})
    check("plan: closure_auto skips `lake build` in a message, a comment and the lake area's scratch package",
          plan(h_solo, m_msg)["areas"] == wide("none", "driver"))
    # comment-only, and Lean that reads source
    h_qc = branch("h-qc", {"Proof/P.lean": "import Spec.Stmt\ntheorem p : True := trivial -- why\n\n\n\n-- end\n"})
    m_rdr = branch("m-rdr", {"Proof/Q.lean": "def q := 1\n#eval IO.FS.readFile \"Proof/P.lean\"\n"})
    check("plan: a comment-only change to a file some Lean names counts", step(plan(h_qc, m_rdr), "build") == "need")
    m_fm = branch("m-fm", {"Proof/P.lean": "import Spec.Stmt\ntheorem p : True := trivial -- x\n\n\n\n-- end\n#eval do let m ← Lean.Elab.Command.getFileMap\n"})
    check("plan: a comment-only change to a file that may read its own source counts", step(plan(h_qc, m_fm), "build") == "need")
    m_tr = branch("m-tr", {"Tool/U.lean": "open Lean in\ndef u (s : Syntax) := s.getTrailing?\n-- getFileMap\n"})
    m_trc = branch("m-trc", {"Tool/U.lean": "def u := 1 -- getTrailing, in a comment\n"})
    check("plan: Lean code that may see syntax trivia anywhere makes every comment count; a mention in a comment does not",
          step(plan(h_qc, m_tr), "build") == "need" and step(plan(h_qc, m_trc), "build") == "skip")
    # docs, includes, symlinks
    m_doc = branch("m-doc", {"CHANGES.md": "c\n"})
    check("plan: documents on both sides: docs only", steps(plan(h_doc, m_doc)) == ("skip",) * 5 + ("need", "none"))
    h_n = branch("h-n", {"NOTES.md": "h1\n\n\n\nn2\n"})
    m_n = branch("m-n", {"NOTES.md": "n1\n\n\n\nm2\n"})
    check("plan: a document an area includes counts for it, despite its exclude", plan(h_n, m_n)["areas"] == "driver")
    h_x = branch("h-x", {"notes/x.txt": "y\n"})
    m_link = branch("m-link", {"docs/ref.md": ("link", "../notes/x.txt")})
    check("plan: with a link in the tree, any change counts for docs", step(plan(h_x, m_link), "docs") == "need"
          and step(plan(h_x, m_doc), "docs") == "skip")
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
    check("plan: run.sh's intake block on one side, its driver block on the other: only the whole-file reader",
          plan(h_ri, m_rd)["areas"] == "lint")
    m_ri = branch("m-ri", {"tests/run.sh": runsh("echo intake 1", "echo intake 0")})
    check("plan: run.sh's intake block on both sides: intake", plan(h_ri, m_ri)["areas"] == "intake,lint")
    m_rs = branch("m-rs", {"tests/run.sh": runsh("shared=1", "shared=2")})
    check("plan: run.sh's shared setup on one side, a block on the other: that block's area",
          plan(h_ri, m_rs)["areas"] == "intake,lint")
    h_rins = branch("h-rins", {"tests/run.sh": runsh("echo driver 1", "echo driver 1\necho driver 1b")})
    check("plan: a line inserted inside a block counts for its area only", plan(h_rins, m_ri)["areas"] == "lint"
          and plan(h_rins, m_rd)["areas"] == "driver,lint")
    h_rdel = branch("h-rdel", {"tests/run.sh": "\n".join(l for l in rs if l != "echo driver 1")})
    check("plan: a line deleted from a block counts for its area only", plan(h_rdel, m_ri)["areas"] == "lint"
          and plan(h_rdel, m_rd)["areas"] == "driver,lint")
    h_rfi = branch("h-rfi", {"tests/run.sh": runsh("fi # intake", "fi # end intake")})
    check("plan: blocks that are not well formed count for every area", plan(h_rfi, m_rd)["areas"] == "driver,lint")
    branch("h-rx", {})
    os.chmod(os.path.join(repo_dir, "tests/run.sh"), 0o755)
    h_rx = commit({}, "mode")
    check("plan: a mode change of run.sh counts for every area", plan(h_rx, m_ri)["areas"] == "intake,lint")
    m_glob = os.path.join(scratch, "m2.toml")
    with open(m_glob, "w", encoding="utf-8") as f:
        f.write(PLANT_MANIFEST.replace('name = "intake"\npaths = ["**"]', 'name = "intake"\npaths = ["tests/intake/**"]'))
    check("plan: run.sh's block rule holds whatever an area's globs say", plan(h_ri, m_ri, manifest=m_glob)["areas"] == "intake,lint")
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
    rc, mg = merged(h_ri, m_rd, {"tests/run.sh": runsh("echo intake 2", "echo intake 3").replace("echo driver 2", "echo driver 3")
                                 .replace("echo driver 1", "echo driver 1 by hand")})
    check("plan: a line edited by hand in the merge counts on both sides (R1)", rc == 0 and plan(h_ri, m_rd)["areas"] == "lint"
          and plan(h_ri, m_rd, merge=mg)["areas"] == "intake,driver,lint")
    h_del = branch("h-del", {"Proof/Q.lean": None})
    m_qc = branch("m-qc", {"Proof/Q.lean": "def q := 1 -- c\n"})
    rc, mg = merged(h_del, m_qc, {})
    auto = text(git(repo_dir, "merge-tree", "--write-tree", h_del, m_qc, ok=(1,)).stdout).split()[0]
    p = plan(h_del, m_qc, merge=mg)
    check("plan: a modify/delete conflict resolved to git's own tree counts on both sides", rc != 0
          and text(g("rev-parse", mg + "^{tree}").stdout).strip() == auto and step(p, "build") == "need")
    check("plan: no --merge when HEAD and MAIN conflict is an error", raises(lambda: plan(h_del, m_qc)))
    rc, mg = merged(h_mc, m_alias, {})
    check("plan: a clean merge git made itself adds nothing", rc == 0 and plan(h_mc, m_alias, merge=mg) == plan(h_mc, m_alias))
    check("plan: --merge of a commit that is not the merge of HEAD and MAIN is an error", raises(lambda: plan(h_doc, h_d2, merge=h_mc)))
    check("plan: an empty --merge is an error (exit 2)", cli("plan", base, h_doc, m_doc, "--merge", "", "--manifest", man)[0] == 2)
    check("plan: a BASE that is not an ancestor of both tips is an error", raises(lambda: plan(base, h_mc, b=h_doc)))
    # a rename carries the other side's edit
    h_ren = branch("h-ren", {"draft.txt": None, "Drv/Trial.lean": "def dr := 1\n", "Drv/Main.lean": "import Drv.Core\nimport Drv.Trial\n"})
    m_dr = branch("m-dr", {"draft.txt": "def dr := 2\n"})
    p = plan(h_ren, m_dr)
    check("plan: a rename on one side carries the other side's edit of the old path (build, mct)",
          step(p, "build") == "need" and step(p, "mct") == "need")
    # the manifest's area list against run.sh
    mm = load_manifest(PLANT_MANIFEST, "m")
    check("manifest: an area of run.sh without an entry is reported",
          manifest_errors(mm, PLANT_RUNSH.replace('  "lint: lint"\n', '  "lint: lint"\n  "lake: lake"\n'))
          == ["area lake has no [[area]] entry in the manifest"])
    check("manifest: an entry of no area is reported",
          manifest_errors(mm, PLANT_RUNSH.replace('  "lint: lint"\n', "")) == ["[[area]] lint is not an area of tests/run.sh"])
    check("manifest: an area listed twice in run.sh is reported",
          manifest_errors(mm, PLANT_RUNSH.replace('  "lint: lint"\n', '  "lint: lint"\n  "driver: again"\n'))
          == ["area driver is listed 2 times in tests/run.sh"])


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
