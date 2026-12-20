#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""regate_plan.py: which merge-gate checks and test areas a merge must re-run.

Usage: python3 -I scripts/regate_plan.py changed CHECK BASE HEAD [--repo DIR] [--manifest FILE]
       python3 -I scripts/regate_plan.py plan BASE HEAD MAIN [--merge MERGE] [--repo DIR] [--manifest FILE]
       python3 -I scripts/regate_plan.py --selftest
(Python 3.7 or later; Git 2.38 or later, for `git merge-tree --write-tree`.
DIR is the repository, a checkout or a bare one; by default the one
holding the current directory. Files are read at the revisions named,
never from a working tree.)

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
BASE is the base the pull request's full gate passed on; dH and dM are
the files each side changed since BASE. It prints one line per step:

  full=need|skip (...)    R0: a pin differs from BASE at HEAD, MAIN or
                          MERGE (lake-manifest.json, lean-toolchain, or
                          lakefile.toml's [[require]] entries, compared
                          parsed; a lakefile.toml that cannot be parsed
                          counts as changed): the full gate, and every
                          line below says need.
  build=need|skip (...)   R2: lake build.
  ax=need|skip (...)      R2: scripts/check-axioms.sh.
  deps=need|skip (...)    R3: scripts/statement-deps.sh.
  mct=need|skip (...)     R6: tests/mutation_check_test.py.
  docs=need|skip (...)    R5: scripts/doc_anchors.py.
  areas=A,B,...|none      R4: the tests/run.sh areas to run
                          (`tests/run.sh --only A,B,...`).

Each says need when both dH and dM changed one of its inputs. R1: with
`--merge MERGE`, which must be a commit whose parents are HEAD and MAIN
in that order, every path git reports as conflicted when it merges HEAD
and MAIN itself (`git merge-tree --write-tree`), and every path in which
MERGE differs from that merge, counts as changed on both sides. Without
--merge, the plan is for the merge git makes by itself. A rename on one
side carries the other side's edit of the old path to the new one, so
the new path counts as changed on the other side too. The other content
checks (audit, spec-imports, the pipefail lint) are not re-run on a merge
(R6, the design's ruling).

Why skipping is sound. A check's result is a function of its inputs.
Suppose dM, with what the merge carries along, changes none of them.
Then the check's inputs in the merge equal HEAD's, which the gate at
BASE checked with the same check (its script is among its inputs). If dH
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
    a mode change, or a change git shows no lines for;
  - otherwise a path that matches `include`, or matches `paths` and no
    `exclude`;
  - for an entry with a closure (`closure`, `closure_lists`,
    `closure_files`, `closure_auto`), a .lean file counts only if its
    module is in the import closure of the roots, or the file matches
    `lean_paths`, or (`closure_auto`) the test scripts name it. The import
    lines are read at every revision named, joined; an import of another
    package's module is not followed, and a header this script cannot
    read makes the closure every module;
  - with `comment_lean`, a .lean file whose change is only in comments
    does not count. A deliberately narrow scanner decides that: it drops
    line comments and block comments (one on a single line becomes a
    space, one over several lines its line breaks), module docs, and the
    text of a docstring followed by a declaration keyword (its presence
    still counts); it keeps string, character and raw-string literals and
    «names» exactly, and drops trailing blanks and blank lines. A file
    holding an interpolated string (`!"`), `positions := true` or
    `doc.verso`, or one the scanner cannot read, counts as changed;
  - with `symlinks`, also a path that is a symbolic link at a revision,
    and a path inside the target of a link under docs/ or at the top.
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

    def renames(self, a, b):
        """(old, new) for each rename or copy git finds between A and B."""
        out = text(git(self.path, "diff", "-M", "--no-ext-diff", "--name-status", "-z", a, b).stdout).split("\0")
        res, i = [], 0
        while i < len(out):
            st = out[i]
            if st[:1] in ("R", "C"):
                res.append((out[i + 1], out[i + 2]))
                i += 3
            elif st:
                i += 2
            else:
                i += 1
        return res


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
    return [mm.group(1) for mm in (re.match(r'\s*"([a-z-]+):', l) for l in m.group(1).splitlines()) if mm]


def manifest_errors(man, runsh_text):
    """Areas of run.sh's area_list without an entry, entries of no area, and areas listed twice."""
    want = area_list(runsh_text)
    errs = [f"area {a} is listed {want.count(a)} times in tests/run.sh" for a in sorted(set(want)) if want.count(a) > 1]
    errs += [f"area {a} has no [[area]] entry in the manifest" for a in dict.fromkeys(want) if a not in man["area"]]
    errs += [f"[[area]] {a} is not an area of tests/run.sh" for a in man["area"] if a not in want]
    return errs


def manifests(repo, revs, override):
    """The manifest versions to use: the file OVERRIDE, or the manifest at
    each of REVS that has one, each checked against run.sh at its revision."""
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
        errs = manifest_errors(m, repo.show(r, RUNSH))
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
DECL_AFTER_DOC = re.compile(r"(?:@\[|(?:private|protected|public|noncomputable|partial|unsafe|nonrec|def|theorem|lemma|"
                            r"abbrev|structure|inductive|class|instance|opaque|axiom|example|mutual|macro|syntax|elab|"
                            r"macro_rules|elab_rules|declare_syntax_cat|initialize|builtin_initialize)\b)")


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


def skip_trivia(s, i, docs=False):
    """The index past whitespace and comments from I (doc comments too if DOCS)."""
    n = len(s)
    while i < n:
        if s[i].isspace():
            i += 1
        elif s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
        elif s.startswith("/-", i) and (docs or not (s.startswith("/--", i) or s.startswith("/-!", i))):
            i = block_end(s, i)
        else:
            break
    return i


CHAR_LIT = re.compile(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'")


def strip_lean(s, strict=True):
    """S without its comments, as (code, literals): the literals are kept
    apart, exactly, so the normalisation cannot touch them. Raises
    ScanError where the scanner does not claim to be exact (STRICT: for a
    comparison of the code; otherwise only to find a command)."""
    if strict and ("positions := true" in s or "doc.verso" in s):
        raise ScanError("positions or Verso docstrings matter here")
    out, lits, i, n = [], [], 0, len(s)

    def lit(t):
        lits.append(t)
        out.append(f"\0{len(lits) - 1}\0")

    while i < n:
        c = s[i]
        if s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
        elif s.startswith("/-", i):
            j = block_end(s, i)
            body = s[i:j]
            if s.startswith("/--", i):
                if DECL_AFTER_DOC.match(s, skip_trivia(s, j)):
                    out.append(" \x01doc\x01 ")  # a declaration's docstring: its presence, not its text
                else:
                    lit(body)  # a docstring something may read (#guard_msgs, a field's): code
            else:
                out.append("\n" * body.count("\n") if "\n" in body else " ")
            i = j
        elif c == '"' or (c == "r" and re.match(r'r#*"', s[i:i + 256]) and (i == 0 or not ID_CHAR.match(s[i - 1]))):
            if strict and i > 0 and s[i - 1] == "!":
                raise ScanError("an interpolated string")
            if c == "r":
                hashes = re.match(r'r(#*)"', s[i:i + 256]).group(1)
                end = '"' + hashes
                j = s.find(end, i + 2 + len(hashes))
                if j < 0:
                    raise ScanError("unterminated raw string")
                j += len(end)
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
            lit(s[i:j])
            i = j
        elif c == "'" and (i == 0 or not ID_CHAR.match(s[i - 1])):
            m = CHAR_LIT.match(s, i)
            if m:
                lit(m.group(0))
                i = m.end()
            else:
                out.append(c)
                i += 1
        elif c == "«":
            j = s.find("»", i)
            if j < 0:
                raise ScanError("unterminated «name»")
            lit(s[i:j + 1])
            i = j + 1
        else:
            out.append(c)
            i += 1
    lines = [l.rstrip() for l in "".join(out).split("\n")]
    return "\n".join(l for l in lines if l), lits


def comment_only(old, new):
    """Whether OLD and NEW (one .lean file's texts; None: absent) differ only in comments."""
    if old is None or new is None or has_bad_utf8(old) or has_bad_utf8(new):
        return False
    try:
        return strip_lean(old) == strip_lean(new)
    except ScanError:
        return False


NAME_PART = r"(?:«[^»]*»|[^\W\d][\w'!?₀-₉ₐ-ₜᵢ-ᵪ]*)"
NAME = re.compile(NAME_PART + r"(?:\." + NAME_PART + r")*", re.U)
ANY_IMPORT = re.compile(r"^\s*(?:(?:public|meta|private)\s+)*import\b", re.M)


def imports_of(s):
    """The modules S's header imports, or None if the header cannot be
    read (an `import` command, outside comments and literals, after where
    the reading stopped)."""
    out, i = [], 0
    try:
        while True:
            i = skip_trivia(s, i, docs=True)
            m = re.compile(r"(prelude|module|public|meta|private)\b").match(s, i)
            if m:
                i = m.end()
                continue
            m = re.compile(r"import\b").match(s, i)
            if not m:
                break
            i = skip_trivia(s, m.end(), docs=True)
            m = re.compile(r"all\b").match(s, i)
            if m:
                i = skip_trivia(s, m.end(), docs=True)
            m = NAME.match(s, i)
            if not m:
                return None
            out.append(".".join(p.strip("«»") for p in re.findall(NAME_PART, m.group(0))))
            i = m.end()
        if ANY_IMPORT.search(strip_lean(s[i:], strict=False)[0]):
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
        found = [t.get("srcDir", ".") for k in ("lean_lib", "lean_exe") for t in targets_of(lf, k)]
    else:  # no TOML reader here: every srcDir string the text holds
        found = [m.group(2) or m.group(3) or "" for m in re.finditer(r"srcDir\s*=\s*(\"([^\"]*)\"|'([^']*)')", s or "")]
    for d in found:
        if isinstance(d, str):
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


class Graph:
    """The import graph of the repository's own modules at a set of revisions, joined."""

    def __init__(self, repo, revs):
        self.repo, self.revs, self.edges, self.files = repo, list(revs), {}, {}
        self.unknown = set()  # modules whose header could not be read
        self.closures = {}  # Side.closure's, shared by the sides
        self.imports = {}  # blob to imports_of
        self.lake = []
        for r in revs:
            s = repo.show(r, "lakefile.toml")
            lf = lakefile(s)
            self.lake.append(lf)
            dirs = src_dirs(lf, s)
            ent = [(p, o) for p, (mode, o) in repo.tree(r).items() if p.endswith(".lean")]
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


LAKE_BUILD = re.compile(r"\blake[ \t]+(?:-\S+[ \t]+)*build(?=[ \t\n;&|)>]|\Z)((?:[ \t]+[^\s;&|)<>]+)*)")
EMBEDDED_IMPORT = re.compile(r"^[ \t]*import[ \t]+(" + NAME_PART + r"(?:\." + NAME_PART + r")*)", re.M | re.U)
MODULE_WORD = re.compile(r"(?<![\w.])[A-Z][\w']*(?:\.[\w']+)+")
LEAN_PATH = re.compile(r"[\w./-]+\.lean\b")
# What comes before `lake build` on its line when that is not a build of
# this package: a comment, a message's text, or the lake area's scratch
# package (run.sh's lake_run).
NOT_RUN = re.compile(r"^\s*#|\b(?:echo|printf|fail|pass|skip)\s+[\"']|\blake_run\b|\benv\s+-C\b")
SCRIPT_FILE = re.compile(r"tests/.*\.(?:sh|py)\Z")


def auto_roots(repo, graph):
    """For `closure_auto`: (roots, files). The roots are every executable's
    root, every target or module a `lake build` line of a test script
    names (every target, for a bare `lake build` or one naming a
    variable; not one in a comment, in a message, or in the lake area's
    scratch package), the imports of the .lean files under tests/ and scripts/
    and of Lean text embedded in a script, and every module a script names;
    the files are the .lean files a script names by path. A test script
    is a .sh or .py file under tests/, run.sh included (the end-to-end
    areas run no script under scripts/ that builds or imports Lean;
    checked 21 Dec 2026)."""
    roots, named = set(), set()
    mods = set(graph.files)
    for r, lf in zip(graph.revs, graph.lake):
        targets = target_roots(lf)
        every_target = {m for rs in targets.values() for m in rs} if lf is not None else mods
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
            for m in LAKE_BUILD.finditer(t):
                before = t[t.rfind("\n", 0, m.start()) + 1:m.start()]
                if NOT_RUN.search(before):
                    continue
                words = [w.strip("'\"") for w in m.group(1).split() if not w.startswith("-")]
                if not words or any("$" in w or "`" in w for w in words):
                    roots |= every_target
                for w in words:
                    w = w.lstrip("+@/").split(":")[0]
                    roots.update(targets.get(w, [w]))
            roots.update(".".join(p.strip("«»") for p in re.findall(NAME_PART, m.group(1)))
                         for m in EMBEDDED_IMPORT.finditer(t))
            roots.update(w for w in MODULE_WORD.findall(t) if w in mods)
            named.update(LEAN_PATH.findall(t))
    files = set()
    if named:
        allf = graph.everything()
        for n in named:
            n = n.lstrip("./")
            files.update(f for f in allf if f == n or f.endswith("/" + n))
    return roots, files


# --- run.sh's area blocks ----------------------------------------------------

def runsh_owners(s):
    """Line number (1-based) to the set of areas whose block holds it (empty: no block)."""
    owner, cur, loop = {}, None, None
    lines = (s or "").split("\n")
    for n, l in enumerate(lines, 1):
        if cur is None and loop is None:
            m = re.match(r"if area ([a-z-]+); then$", l)
            if m:
                cur = m.group(1)
                owner[n] = {cur}
                continue
            m = re.match(r"for h in ([a-z -]+); do$", l)
            if m and n < len(lines) and re.match(r'\s+area "\$h" \|\| continue$', lines[n]):
                loop = set(m.group(1).split())
                owner[n] = loop
                continue
        owner[n] = {cur} if cur else (loop or set())
        if cur and l == f"fi # {cur}":
            cur = None
        if loop and l == "done":
            loop = None
    return owner


def runsh_areas(repo, a, b, areas):
    """The areas the change A..B of tests/run.sh touches; every area when
    it touches a line outside every block, the mode, or no line git shows."""
    ea, eb = repo.tree(a).get(RUNSH), repo.tree(b).get(RUNSH)
    if ea == eb:
        return set()
    if ea is None or eb is None or ea[0] != eb[0]:
        return set(areas)
    ob, nb = runsh_owners(repo.show(a, RUNSH)), runsh_owners(repo.show(b, RUNSH))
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
        if f in self.extra:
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
        if kind == "area" and f == RUNSH:
            return bool(e.get("runsh_whole")) or name in self.runsh()
        ok = any(r.match(f) for r in rx["include"]) or (
            any(r.match(f) for r in rx["paths"]) and not any(r.match(f) for r in rx["exclude"]))
        if not ok and e.get("symlinks"):
            ok = self.symlinked(f)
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
        if self._links is None:
            self._links, self._targets = set(), set()
            for r in self.graph.revs:
                for p, (mode, o) in self.repo.tree(r).items():
                    if mode == "120000":
                        self._links.add(p)
                        if p.startswith("docs/") or "/" not in p:
                            tgt = posixpath.normpath(posixpath.join(posixpath.dirname(p), self.repo.blobs([o])[0]))
                            self._targets.add("" if tgt == "." else tgt)
        return f in self._links or any(t == "" or f == t or f.startswith(t + "/") for t in self._targets)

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


def merge_resolved(repo, head, main, merge):
    """The paths R1 counts on both sides: those git's own merge of HEAD and
    MAIN reports as conflicted, and those in which MERGE differs from it."""
    parents = text(git(repo.path, "rev-list", "--parents", "-n", "1", merge).stdout).split()[1:]
    if parents != [head, main]:
        raise PlanError(f"--merge {merge[:12]} is not a merge of HEAD and MAIN (its parents: "
                        f"{' '.join(p[:12] for p in parents) or 'none'})")
    r = git(repo.path, "merge-tree", "--write-tree", "--name-only", "--no-messages", "-z", head, main, ok=(0, 1))
    parts = [p for p in text(r.stdout).split("\0") if p]
    if not parts or not re.fullmatch(r"[0-9a-f]{40,64}", parts[0].strip()):
        raise PlanError("git merge-tree gave no tree")
    auto, conflicted = parts[0].strip(), parts[1:]
    return sorted(set(conflicted) | set(repo.changed(auto, merge)))


def cmd_plan(repo, man_path, base, head, main, merge=None, out=sys.stdout):
    b, h, m = repo.rev(base), repo.rev(head), repo.rev(main)
    revs = [b, h, m]
    extra = []
    if merge is not None:
        mg = repo.rev(merge)
        extra = merge_resolved(repo, h, m, mg)
        revs.append(mg)
    mans = manifests(repo, revs, man_path)
    areas = all_areas(mans)
    g = Graph(repo, revs)
    dh, dm = set(repo.changed(b, h)), set(repo.changed(b, m))
    to_main = [new for old, new in repo.renames(b, h) if old in dm]  # main's edit of OLD lands in NEW
    to_head = [new for old, new in repo.renames(b, m) if old in dh]
    sh = Side(repo, b, h, g, areas, extra + to_head)
    sm = Side(repo, b, m, g, areas, extra + to_main)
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
    need = [a for a in areas if full or (sh.inputs(mans, "area", a) and sm.inputs(mans, "area", a))]
    lines.append(f"areas={','.join(need) if need else 'none'}")
    if extra:
        lines.append(f"resolved by hand or conflicted (both sides): {short(extra)}")
    carried = sorted(set(to_main) | set(to_head))
    if carried:
        lines.append(f"carried by a rename (both sides): {short(carried)}")
    print("\n".join(lines), file=out)
    return 0


def short(fs, k=3):
    return ", ".join(fs[:k]) + (f" and {len(fs) - k} more" if len(fs) > k else "")


# --- Self-test ---------------------------------------------------------------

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
    check("strip: a changed line comment is comment-only", co("def f := 1 -- a\n", "def f := 1 -- b\n"))
    check("strip: a removed line comment is comment-only", co("def f := 1 -- a\n", "def f := 1\n"))
    check("strip: a nested block comment on its own lines is comment-only", co("/- a /- b -/\n c -/\ndef f := 1\n", "def f := 1\n"))
    check("strip: a module doc is comment-only", co("/-! x -/\ndef f := 1\n", "/-! y\nz -/\ndef f := 1\n"))
    check("strip: a declaration's docstring text is comment-only", co("/-- x -/\ndef f := 1\n", "/-- y\n z -/\ndef f := 1\n"))
    check("strip: adding a declaration's docstring is code", not co("def f := 1\n", "/-- y -/\ndef f := 1\n"))
    check("strip: a docstring #guard_msgs reads is code",
          not co('/-- info: 1 -/\n#guard_msgs in #eval 1\n', '/-- info: 2 -/\n#guard_msgs in #eval 1\n'))
    check("strip: a docstring with comments before #guard_msgs is code",
          not co('/-- info: 1 -/\n-- c\n/- d -/\n#guard_msgs in #eval 1\n', '/-- info: 2 -/\n-- c\n/- d -/\n#guard_msgs in #eval 1\n'))
    check("strip: a field's docstring is code", not co("structure S where\n  /-- a -/\n  x : Nat\n", "structure S where\n  /-- b -/\n  x : Nat\n"))
    check("strip: a changed definition is code", not co("def f := 1\n", "def f := 2\n"))
    check("strip: removing an inline block comment that separates tokens is code (no fusion)",
          not co("def o := f/- e -/a\n", "def o := fa\n"))
    check("strip: an inline block comment's text is comment-only", co("def o := f /- e -/ a\n", "def o := f /- x -/ a\n"))
    check("strip: an interpolated string is code", not co('def s := s!"{ "v -- a" }"\n', 'def s := s!"{ "v -- b" }"\n'))
    check("strip: a file with positions := true is code",
          not co("-- a\n#guard_msgs (positions := true) in\n#check Nat\n", "-- b\n#guard_msgs (positions := true) in\n#check Nat\n"))
    check("strip: `--` inside a string is not a comment", not co('def s := "a -- b"\n', 'def s := "a -- c"\n'))
    check("strip: a string's trailing blank is kept", not co('def s := "a \nb"\n', 'def s := "a\nb"\n'))
    check("strip: a character literal '\"' does not open a string",
          co("def c := '\"' -- x\ndef d := 1\n", "def c := '\"' -- y\ndef d := 1\n"))
    check("strip: a primed name is not a character literal", not co("def f' := 1\ndef g' := 2\n", "def f' := 1\ndef g' := 3\n"))
    check("strip: a raw string's `--` is kept", not co('def s := r#"a -- b"#\n', 'def s := r#"a -- c"#\n'))
    check("strip: a «name» is kept exactly, its trailing blank too", not co("def «a \nb» := 1\n", "def «a\nb» := 1\n"))
    check("strip: a comment joining two lines is code",
          not co("theorem t : True := by\n  skip /- c\n -/ trivial\n", "theorem t : True := by\n  skip trivial\n"))
    check("strip: a token moved by a comment's removal is code", not co("  /- c -/ x\n", "  x\n"))
    check("strip: an unterminated comment counts as changed", not co("/- x\ndef f := 1\n", "/- y\ndef f := 1\n"))
    check("strip: an added file counts as changed", not co(None, "def f := 1\n"))
    check("imports: the header's imports, not a commented one, not one after the header",
          imports_of("/-! doc\nimport X -/\nimport A.B\n-- import C\n/- import D -/\nimport E -- c\n"
                     "public import G\nimport all H\nimport\n  I.J\nimport «K».L\nimport M /- x\ny -/\nimport N\n\ndef f := 1\n")
          == ["A.B", "E", "G", "H", "I.J", "K.L", "M", "N"])
    check("imports: an import after where the header could be read: unknown (everything)",
          imports_of("import A\ndef f := 1\nimport B\n") is None)
    check("glob: **/*.md matches a top-level file and a nested one, not a .mdx",
          all(glob_re("**/*.md").match(x) for x in ("a.md", "d/e/a.md")) and not glob_re("**/*.md").match("a.mdx"))
    check("glob: * stays within a directory, ** spans a newline",
          bool(glob_re("scripts/*.lean").match("scripts/A.lean")) and not glob_re("scripts/*.lean").match("scripts/x/A.lean")
          and bool(glob_re("**").match("a\nb/c")))
    check("run.sh owners: the guarded loop's lines belong to its areas, the next line to none",
          runsh_owners('for h in difftest abi; do\n  area "$h" || continue\n  x\ndone\ny')
          == {1: {"difftest", "abi"}, 2: {"difftest", "abi"}, 3: {"difftest", "abi"}, 4: {"difftest", "abi"}, 5: set()})

    scratch = os.path.abspath(tempfile.mkdtemp(prefix="regate-plan-", dir=os.environ.get("TMPDIR") or None))
    saved = dict(GIT_EXTRA)
    try:
        GIT_EXTRA.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull, HOME=scratch, GIT_AUTHOR_NAME="t",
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
if area intake; then
echo intake 1
echo intake 2
fi # intake

if area driver; then
echo driver 1
echo driver 2
fi # driver

if area lint; then
echo lint
fi # lint
'''

PLANT_LAKE = ('name = "p"\n\n[[require]]\nname = "Dep"\nrev = "aaa" # pin\n\n[[lean_exe]]\nname = "drv"\nroot = "Drv.Main"\n\n'
              '[[lean_lib]]\nname = "Tests"\nsrcDir = "tests/lean"\nroots = ["T1"]\n')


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
        "Spec/Stmt.lean": "import Spec.Def\ndef s := Spec.Def.d\n", "Spec/Def.lean": "def d := 1 -- c\n",
        "Drv/Main.lean": "import Drv.Core\n", "Drv/Core.lean": "def core := 1\n",
        "Proof/P.lean": "import Spec.Stmt\ntheorem p : True := trivial\n", "Proof/Q.lean": "def q := 1\n",
        "Tool/U.lean": "def u := 1\n", "tests/lean/T1.lean": "def t1 := 1\n", "tests/tool.sh": "echo\n",
        "golden/s.txt": "s\n", "mc.py": "x = 1\n", "README.md": "a\n", "NOTES.md": "n\n", "notes/x.txt": "x\n",
        "docs/ref.md": ("link", "../notes/x.txt"), "tests/run.sh": PLANT_RUNSH, "draft.txt": "def dr := 1\n"}, "base")
    repo = Repo(repo_dir)

    def branch(name, files, frm=None):
        g("checkout", "-q", "-B", name, frm or base)
        return commit(files, name)

    def plan(h, m, merge=None, manifest=man):
        buf = Buf()
        cmd_plan(repo, manifest, base, h, m, merge=merge, out=buf)
        return {l.split("=", 1)[0]: l.split("=", 1)[1] for l in buf.text.splitlines() if re.match(r"[a-z]+=", l)}

    def step(p, k):
        return p[k].split(" ")[0]

    def steps(p):
        return tuple(step(p, k) for k in ("full",) + CHECKS) + (p["areas"],)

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

    # comment-only Lean: raw for mct, not for build
    h_cm = branch("h-cm", {"Spec/Def.lean": "def d := 1 -- other\n"})
    m_code = branch("m-code", {"Spec/Def.lean": "def d := 2 -- c\n", "Drv/Core.lean": "def core := 2\n"})
    check("plan: a comment-only Lean change on one side skips build, ax and deps; mct reads raw text",
          steps(plan(h_cm, m_code)) == ("skip", "skip", "skip", "skip", "need", "skip", wide("none", "driver")))
    h_code = branch("h-code", {"Spec/Def.lean": "def d := 3 -- c\n"})
    check("plan: the statements' closure changed on both sides: build, ax, deps, mct, no area",
          steps(plan(h_code, m_code)) == ("skip", "need", "need", "need", "need", "skip", wide("none", "driver")))
    h_proof = branch("h-proof", {"Proof/P.lean": "import Spec.Stmt\ntheorem p : True := by trivial\n"})
    check("plan: a proof outside the statements' closure: build, ax, mct; no deps, no area",
          steps(plan(h_proof, m_code)) == ("skip", "need", "need", "skip", "need", "skip", wide("none", "driver")))
    h_drv = branch("h-drv", {"Drv/Core.lean": "def core := 3\n"})
    check("plan: both sides change the driver's closure: its areas", plan(h_drv, m_code)["areas"] == "intake,driver")
    h_t = branch("h-t", {"tests/lean/T1.lean": "def t1 := 2\n"})
    check("plan: a lean_paths file counts outside the closure", plan(h_t, m_code)["areas"] == wide("intake", "intake,driver"))
    m_imp = branch("m-imp", {"Drv/Core.lean": "import Proof.Q\ndef core := 1\n"})
    h_q = branch("h-q", {"Proof/Q.lean": "def q := 2\n"})
    check("plan: a module the other side imports into the closure counts", plan(h_q, m_imp)["areas"] == "intake,driver")
    m_tool = branch("m-tool", {"tests/tool.sh": "lake build Tool.U\n"})
    h_u = branch("h-u", {"Tool/U.lean": "def u := 2\n"})
    check("plan: closure_auto follows a `lake build` target a test script names (driver); closure does not (intake)",
          plan(h_u, m_tool)["areas"] == "driver")
    m_tool2 = branch("m-tool2", {"tests/tool.sh": "cat <<EOF\nimport Proof.Q\nEOF\n# reads Tool/U.lean\n"})
    h_uq = branch("h-uq", {"Tool/U.lean": "def u := 3\n", "Proof/Q.lean": "def q := 3\n"})
    p = plan(h_uq, m_tool2)
    check("plan: closure_auto follows Lean text embedded in a script and a .lean path a script names", p["areas"] == "driver")
    m_bare = branch("m-bare", {"tests/tool.sh": 'lake build "$t"\n'})
    check("plan: closure_auto takes every target for a `lake build` of a variable", plan(h_t, m_bare)["areas"] == "intake,driver")
    m_msg = branch("m-msg", {"tests/tool.sh": 'echo "run lake build"\nlake_run lake build\n  # lake build\n'})
    check("plan: closure_auto skips `lake build` in a message, a comment and the lake area's scratch package",
          plan(h_t, m_msg)["areas"] == wide("intake", "intake,driver"))
    # docs, includes, symlinks
    m_doc = branch("m-doc", {"README.md": "c\n"})
    check("plan: documents on both sides: docs only", steps(plan(h_doc, m_doc)) == ("skip",) * 5 + ("need", "none"))
    h_n = branch("h-n", {"NOTES.md": "h\n"})
    m_n = branch("m-n", {"NOTES.md": "m\n"})
    check("plan: a document an area includes counts for it, despite its exclude", plan(h_n, m_n)["areas"] == "driver")
    h_x = branch("h-x", {"notes/x.txt": "y\n"})
    check("plan: a change in a docs link's target counts for docs", step(plan(h_x, m_doc), "docs") == "need")
    # pins (R0)
    pin_cases = [("lean-toolchain", {"lean-toolchain": "v2\n"}), ("lake-manifest.json", {"lake-manifest.json": "{ }\n"}),
                 ("a [[require]] rev", {"lakefile.toml": PLANT_LAKE.replace('"aaa" # pin', '"bbb"')}),
                 ("a [[ require ]] header spelt with blanks and a # in a string", {"lakefile.toml": PLANT_LAKE.replace(
                     '[[require]]\nname = "Dep"\nrev = "aaa" # pin', '[[ require ]]\nname = "Dep"\nrev = \'a#b\'')}),
                 ("a [[require]] added", {"lakefile.toml": PLANT_LAKE + '\n[[require]]\nname = "Two"\n'})]
    for label, files in pin_cases:
        p = plan(branch("h-pin", files), m_doc)
        check(f"plan: {label} changed on one side: the full gate", steps(p) == ("need",) * 6 + ("intake,driver,lint",))
    g("checkout", "-q", "--detach", h_doc)
    r = g("merge", "-q", "--no-edit", "m-doc", ok=(0, 1))
    write({"README.md": "resolved\n", "lean-toolchain": "v3\n"})
    g("add", "-A")
    g("commit", "-q", "-m", "merge")
    check("plan: a pin changed in the merge's resolution: the full gate", step(plan(h_doc, m_doc, merge=head()), "full") == "need")
    if have_toml:
        p = plan(branch("h-pc", {"lakefile.toml": PLANT_LAKE.replace(" # pin", " # the pin")}), m_doc)
        check("plan: a comment beside a pin is not a pin change", step(p, "full") == "skip")
        p = plan(branch("h-roots", {"lakefile.toml": PLANT_LAKE.replace('roots = ["T1"]', 'roots = ["T1", "T2"]')}), m_code)
        check("plan: lakefile.toml's roots (not a pin): no full gate, but build", step(p, "full") == "skip" and step(p, "build") == "need")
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
    check("plan: a line inserted inside a block counts for its area only", plan(h_rins, m_ri)["areas"] == "lint")
    branch("h-rx", {})
    os.chmod(os.path.join(repo_dir, "tests/run.sh"), 0o755)
    h_rx = commit({}, "mode")
    check("plan: a mode change of run.sh counts for every area", plan(h_rx, m_ri)["areas"] == "intake,lint")
    m_glob = os.path.join(scratch, "m2.toml")
    with open(m_glob, "w", encoding="utf-8") as f:
        f.write(PLANT_MANIFEST.replace('name = "intake"\npaths = ["**"]', 'name = "intake"\npaths = ["tests/intake/**"]'))
    check("plan: run.sh's block rule holds whatever an area's globs say", plan(h_ri, m_ri, manifest=m_glob)["areas"] == "intake,lint")
    # R1: a hand resolution and a conflict count on both sides
    g("checkout", "-q", "--detach", h_doc)
    r = g("merge", "-q", "--no-edit", "m-doc", ok=(0, 1))
    write({"README.md": "resolved\n", "mc.py": "x = 9\n"})
    g("add", "-A")
    g("commit", "-q", "-m", "merge")
    p = plan(h_doc, m_doc, merge=head())
    check("plan: a file edited in the merge (R1) counts on both sides", r.returncode != 0 and step(p, "mct") == "need"
          and step(p, "docs") == "need" and step(p, "build") == "need")
    g("checkout", "-q", "--detach", h_mc)
    g("merge", "-q", "--no-edit", "m-tool")
    check("plan: a clean merge git made itself adds nothing", plan(h_mc, m_tool, merge=head()) == plan(h_mc, m_tool))
    try:
        plan(h_doc, m_doc, merge=h_mc)
        check("plan: --merge of a commit that is not the merge of HEAD and MAIN is an error", False)
    except PlanError:
        check("plan: --merge of a commit that is not the merge of HEAD and MAIN is an error", True)
    check("plan: an empty --merge is an error (exit 2)", cli("plan", base, h_doc, m_doc, "--merge", "", "--manifest", man)[0] == 2)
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
