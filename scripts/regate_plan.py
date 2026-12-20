#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""regate_plan.py: which merge-gate checks and test areas a merge must re-run.

Usage: python3 -I scripts/regate_plan.py changed CHECK BASE HEAD [--manifest FILE]
       python3 -I scripts/regate_plan.py plan BASE HEAD MAIN [--merge MERGE] [--manifest FILE]
       python3 -I scripts/regate_plan.py --selftest
(Python 3.7 or later; run inside the repository's checkout.)

The inputs of each check and each tests/run.sh area are listed in
tests/area-inputs.toml (its header gives the format).

`changed CHECK BASE HEAD` prints the files changed between BASE and HEAD
(`git diff --name-only BASE HEAD`) that are inputs of CHECK, one per line,
or "none". It exits 0 if there is one, 1 if there is none and 2 on any
error (an unknown check, a revision git does not know, a manifest it
cannot read). CHECK is a check's or an area's name. The merge gate uses
it to skip tests/mutation_check_test.py when a pull request changes none
of its inputs against main.

`plan BASE HEAD MAIN` takes BASE as the base the pull request's full gate
passed on, HEAD as its head and MAIN as main now. With dH = BASE..HEAD and
dM = BASE..MAIN (the files each changed), it prints one line per step:

  full=need|skip (...)    R0: either side changed a pin (lake-manifest.json,
                          lean-toolchain, or a [[require]] entry of
                          lakefile.toml, its `rev =` among them): the full
                          gate, and every line below says need.
  build=need|skip (...)   R2: lake build, when both sides changed its inputs
                          (a .lean change only in comments does not count).
  ax=need|skip (...)      R2: scripts/check-axioms.sh, likewise.
  deps=need|skip (...)    R3: scripts/statement-deps.sh, when both sides
                          changed its inputs (the import closure of the
                          theorem lists' modules, the scripts, the goldens).
  mct=need|skip (...)     R6: tests/mutation_check_test.py, when both sides
                          changed its inputs (comments count: it reads raw text).
  docs=need|skip (...)    R5: the documents' check (scripts/doc_anchors.py),
                          when both sides changed a document. A document
                          forces an area only where the manifest lists it
                          (the few the areas' tests read).
  areas=A,B,...|none      R4: the tests/run.sh areas both sides changed
                          inputs of (`tests/run.sh --only A,B,...`).

R1: a file the merge resolved by hand counts as changed on both sides.
With `--merge MERGE` (the merge commit of MAIN into HEAD), every file in
which MERGE differs from git's own merge of HEAD and MAIN
(`git merge-tree --write-tree`, conflicted files included) is added to
both sides. Without it, run plan only on a merge git made by itself.
The other content checks (audit, spec-imports, the pipefail lint, the
tracker test as a check) are not re-run on a merge (R6): the gate at BASE
ran them on the pull request's content, and main's ran them on its own.

Why skipping is sound. Each check's result is a function of its inputs.
If dM changes none of a check's inputs, its inputs in the merge are
HEAD's, and the gate at BASE checked them; if dH changes none, they are
MAIN's, and main is green. So only a check whose inputs both sides changed
can change its verdict. That holds as far as tests/area-inputs.toml
over-approximates what each check reads, which is the point to trust and
to review; every log of the gate that uses a skip names this script's
output.

What counts as a changed input:
  - a path matching the entry's `paths` and none of its `exclude`, or
    one of its `include`;
  - for an entry with a closure, a .lean file counts only if its module
    is in the import closure of a root (the import lines at BASE, HEAD
    and MAIN together, modules mapped to files as lakefile.toml's srcDirs
    say; a module of a dependency package is not followed), or it
    matches `lean_paths`;
  - a .lean file whose change is only in comments does not count, unless
    the entry says `raw_lean`. "Only in comments": both versions exist
    and are equal once line comments (`--`) and block comments (`/- -/`,
    `/-! -/`, and docstrings `/-- -/` except one that `#guard_msgs`
    follows) are removed (string and character literals and «names» kept
    as they are; a block comment's line breaks kept), trailing blanks
    dropped and blank lines dropped. A file that cannot be scanned (an
    unterminated comment or string) counts as changed;
  - tests/run.sh counts for an area only if a changed line is in one of
    that area's `if area NAME; then ... fi # NAME` blocks, or in no block
    (the shared setup), at the old or the new version. For a check it is
    an ordinary path.
"""

import os
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST = os.path.join(ROOT, "tests", "area-inputs.toml")
CHECKS = ("build", "ax", "deps", "mct", "docs")
RUNSH = "tests/run.sh"
PIN_FILES = ("lake-manifest.json", "lean-toolchain")


class PlanError(Exception):
    pass


# --- The manifest ------------------------------------------------------------

def load_toml(path):
    try:
        with open(path, encoding="utf-8") as f:
            text = f.read()
    except OSError as e:
        raise PlanError(f"cannot read {path}: {e}")
    try:
        import tomllib  # Python 3.11
    except ImportError:
        tomllib = None
    if tomllib is not None:
        try:
            return tomllib.loads(text)
        except tomllib.TOMLDecodeError as e:
            raise PlanError(f"{path}: {e}")
    sys.path.insert(0, os.path.join(ROOT, "scripts", "tracker"))
    try:
        import tomlsubset
    finally:
        sys.path.pop(0)
    try:
        return tomlsubset.loads(text)
    except tomlsubset.TomlError as e:
        raise PlanError(f"{path}: {e}")


KEYS = {"name": str, "paths": list, "exclude": list, "include": list, "closure": list, "closure_lists": list,
        "lean_paths": list, "raw_lean": bool}


def load_manifest(path):
    """The entries of the manifest at PATH: {"check": {name: entry}, "area": {name: entry}},
    each entry's globs compiled."""
    t = load_toml(path)
    extra = set(t) - {"check", "area"}
    if extra:
        raise PlanError(f"{path}: unknown tables {sorted(extra)}")
    out = {"check": {}, "area": {}}
    names = set()
    for kind in ("check", "area"):
        for e in t.get(kind, []):
            if not isinstance(e, dict):
                raise PlanError(f"{path}: a [[{kind}]] entry is not a table")
            for k, v in e.items():
                if k not in KEYS:
                    raise PlanError(f"{path}: [[{kind}]] {e.get('name')!r}: unknown key {k!r}")
                if not isinstance(v, KEYS[k]) or (KEYS[k] is list and not all(isinstance(x, str) for x in v)):
                    raise PlanError(f"{path}: [[{kind}]] {e.get('name')!r}: {k} has the wrong type")
            n = e.get("name")
            if not n:
                raise PlanError(f"{path}: a [[{kind}]] entry has no name")
            if n in names:
                raise PlanError(f"{path}: the name {n!r} is given twice")
            if not e.get("paths"):
                raise PlanError(f"{path}: {kind} {n!r} has no paths")
            names.add(n)
            out[kind][n] = dict(e, rx_paths=[glob_re(g) for g in e["paths"]],
                                rx_exclude=[glob_re(g) for g in e.get("exclude", [])],
                                rx_include=[glob_re(g) for g in e.get("include", [])],
                                rx_lean=[glob_re(g) for g in e.get("lean_paths", [])])
    missing = [c for c in CHECKS if c not in out["check"]]
    if missing:
        raise PlanError(f"{path}: no entry for the checks {missing}")
    return out


def glob_re(g):
    """A glob as a regular expression over a path: `**/` any directories
    (none included), `**` anything, `*` and `?` within one name."""
    i, r = 0, ""
    while i < len(g):
        if g.startswith("**/", i):
            r += "(?:.*/)?"; i += 3
        elif g.startswith("**", i):
            r += ".*"; i += 2
        elif g[i] == "*":
            r += "[^/]*"; i += 1
        elif g[i] == "?":
            r += "[^/]"; i += 1
        else:
            r += re.escape(g[i]); i += 1
    return re.compile(r + r"\Z")


def area_list(text):
    """The area names of run.sh's area_list, in order."""
    m = re.search(r"^area_list=\(\n(.*?)^\)", text, re.M | re.S)
    if not m:
        raise PlanError("tests/run.sh: no area_list")
    return [re.match(r'\s*"([a-z-]+):', l).group(1) for l in m.group(1).splitlines() if re.match(r'\s*"([a-z-]+):', l)]


def manifest_errors(man, runsh_text):
    """The areas of run.sh's area_list without an entry, and entries of no area."""
    want = area_list(runsh_text)
    have = list(man["area"])
    errs = [f"area {a} has no [[area]] entry in the manifest" for a in want if a not in have]
    errs += [f"[[area]] {a} is not an area of tests/run.sh" for a in have if a not in want]
    return errs


# --- Git ---------------------------------------------------------------------

def git(repo, *args, ok=(0,)):
    try:
        r = subprocess.run(["git", "-C", repo, *args], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    except OSError as e:
        raise PlanError(f"git: {e}")
    if r.returncode not in ok:
        raise PlanError(f"git {' '.join(args)}: {r.stderr.decode('utf-8', 'replace').strip()}")
    return r


def rev(repo, r):
    out = git(repo, "rev-parse", "--verify", "-q", r + "^{commit}", ok=(0, 1))
    if out.returncode:
        raise PlanError(f"unknown revision {r!r}")
    return out.stdout.decode().strip()


def changed(repo, a, b):
    out = git(repo, "diff", "--no-renames", "--name-only", "-z", a, b).stdout.decode("utf-8", "surrogateescape")
    return sorted(f for f in out.split("\0") if f)


def show(repo, r, path):
    """The file PATH at revision R, as text, or None if it is not there."""
    out = git(repo, "cat-file", "-e", f"{r}:{path}", ok=(0, 1, 128))
    if out.returncode:
        return None
    return git(repo, "show", f"{r}:{path}").stdout.decode("utf-8", "surrogateescape")


def tree_files(repo, r):
    out = git(repo, "ls-tree", "-r", "-z", "--name-only", r).stdout.decode("utf-8", "surrogateescape")
    return [f for f in out.split("\0") if f]


# --- Lean: comments, modules, imports ----------------------------------------

ID_CHAR = re.compile(r"[\w'!?₀-₉ₐ-ₜᵢ-ᵪ]", re.U)


class ScanError(Exception):
    pass


def strip_lean(s):
    """S without its comments (a docstring that `#guard_msgs` follows is
    kept), as (code, strings): string and character literals are moved to
    STRINGS and replaced by a marker, so that the normalisation (trailing
    blanks and blank lines dropped) cannot touch them."""
    out, strs, i, n = [], [], 0, len(s)
    while i < n:
        c = s[i]
        if s.startswith("--", i):
            j = s.find("\n", i)
            i = n if j < 0 else j
        elif s.startswith("/-", i):
            depth, j = 1, i + 2
            while depth:
                if j >= n:
                    raise ScanError("unterminated comment")
                if s.startswith("/-", j):
                    depth += 1; j += 2
                elif s.startswith("-/", j):
                    depth -= 1; j += 2
                else:
                    j += 1
            body = s[i:j]
            if s.startswith("/--", i) and re.match(r"\s*#guard_msgs\b", s[j:]):
                strs.append(body); out.append(f"\0{len(strs) - 1}\0")
            else:
                out.append("\n" * body.count("\n"))
            i = j
        elif c == '"' or (c == "r" and re.match(r'r#*"', s[i:]) and (i == 0 or not ID_CHAR.match(s[i - 1]))):
            if c == "r":
                hashes = re.match(r'r(#*)"', s[i:]).group(1)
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
            strs.append(s[i:j]); out.append(f"\0{len(strs) - 1}\0")
            i = j
        elif c == "'" and (i == 0 or not ID_CHAR.match(s[i - 1])):
            m = re.match(r"'(?:\\(?:x[0-9a-fA-F]{2}|u[0-9a-fA-F]{4}|.)|[^\\'\n])'", s[i:])
            if m:
                strs.append(m.group(0)); out.append(f"\0{len(strs) - 1}\0")
                i += len(m.group(0))
            else:
                out.append(c); i += 1
        elif c == "«":
            j = s.find("»", i)
            if j < 0:
                raise ScanError("unterminated «name»")
            out.append(s[i:j + 1]); i = j + 1
        else:
            out.append(c); i += 1
    lines = [l.rstrip() for l in "".join(out).split("\n")]
    return "\n".join(l for l in lines if l), strs


def comment_only(old, new):
    """Whether OLD and NEW (texts of one .lean file; None: absent) differ only in comments."""
    if old is None or new is None:
        return False
    try:
        return strip_lean(old) == strip_lean(new)
    except ScanError:
        return False


def src_dirs(lakefile_text):
    """The source directories of lakefile.toml's libraries and executables ("" for the root)."""
    dirs = {""}
    for m in re.finditer(r'^srcDir\s*=\s*"([^"]*)"', lakefile_text or "", re.M):
        d = m.group(1).strip("./")
        dirs.add(d)
    return sorted(dirs, key=len, reverse=True)


def module_of(path, dirs):
    if not path.endswith(".lean"):
        return None
    for d in dirs:
        if d == "" or path.startswith(d + "/"):
            rel = path[len(d) + 1:] if d else path
            return rel[:-5].replace("/", ".")
    return None


def imports_of(text):
    """The modules TEXT's header imports: its `import` lines before the
    first other command, comments skipped (`prelude` and `module` are
    header keywords too; `public`, `meta` and `all` qualify an import)."""
    out, i, n = [], 0, len(text)
    while i < n:
        m = re.compile(r"\s+").match(text, i)
        if m:
            i = m.end()
            continue
        if text.startswith("--", i):
            j = text.find("\n", i)
            i = n if j < 0 else j
            continue
        if text.startswith("/-", i):
            depth, j = 1, i + 2
            while depth and j < n:
                if text.startswith("/-", j):
                    depth += 1; j += 2
                elif text.startswith("-/", j):
                    depth -= 1; j += 2
                else:
                    j += 1
            i = j
            continue
        m = re.compile(r"(prelude|module)\b").match(text, i)
        if m:
            i = m.end()
            continue
        m = re.compile(r"(?:(?:public|meta)\s+)*import\b[ \t]*((?:all\b[ \t]*)?[^\s-][^\n]*?)[ \t]*(?=--|\n|\Z)").match(text, i)
        if not m:
            break
        out += [w for w in m.group(1).split() if w != "all"]
        i = m.end()
    return out


class Graph:
    """The import graph of the repository's own modules at a set of revisions, joined."""

    def __init__(self, repo, revs):
        self.repo, self.revs, self.edges, self.files = repo, list(revs), {}, {}
        blobs = {}
        for r in revs:
            dirs = src_dirs(show(repo, r, "lakefile.toml"))
            out = git(repo, "ls-tree", "-r", "-z", r).stdout.decode("utf-8", "surrogateescape")
            for ent in out.split("\0"):
                if not ent:
                    continue
                meta, path = ent.split("\t", 1)
                mode, typ, oid = meta.split()
                m = module_of(path, dirs) if typ == "blob" else None
                if m is None:
                    continue
                self.files.setdefault(m, set()).add(path)
                blobs.setdefault(oid, set()).add(m)
        texts = cat_blobs(repo, list(blobs))
        for oid, ms in blobs.items():
            imps = imports_of(texts[oid])
            for m in ms:
                self.edges.setdefault(m, set()).update(imps)

    def closure(self, roots):
        seen, st = set(), list(roots)
        while st:
            m = st.pop()
            if m in seen:
                continue
            seen.add(m)
            st += [x for x in self.edges.get(m, ()) if x in self.edges]
        return {f for m in seen for f in self.files.get(m, ())}


def cat_blobs(repo, oids):
    """The texts of the blobs OIDS (`git cat-file --batch`)."""
    if not oids:
        return {}
    try:
        r = subprocess.run(["git", "-C", repo, "cat-file", "--batch"], input="".join(o + "\n" for o in oids).encode(),
                           stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    except OSError as e:
        raise PlanError(f"git: {e}")
    if r.returncode:
        raise PlanError("git cat-file --batch failed: " + r.stderr.decode("utf-8", "replace").strip())
    data, i, out = r.stdout, 0, {}
    for o in oids:
        j = data.index(b"\n", i)
        head = data[i:j].split()
        if len(head) != 3 or head[1] != b"blob":
            raise PlanError(f"git cat-file: no blob {o}")
        size = int(head[2])
        out[o] = data[j + 1:j + 1 + size].decode("utf-8", "surrogateescape")
        i = j + 1 + size + 1
    return out


# --- run.sh's area blocks ----------------------------------------------------

def runsh_blocks(text):
    """Line number (1-based) to the area whose block holds it, or None outside every block."""
    owner, cur = {}, None
    for n, l in enumerate((text or "").split("\n"), 1):
        m = re.match(r"if area ([a-z-]+); then$", l)
        if m:
            cur = m.group(1); owner[n] = cur
            continue
        owner[n] = cur
        if cur and re.match(r"fi # ([a-z-]+)$", l):
            cur = None
    return owner


def runsh_areas(repo, a, b, all_areas):
    """The areas whose run.sh blocks the change A..B touches; every area
    when it touches a line outside every block."""
    old, new = show(repo, a, RUNSH), show(repo, b, RUNSH)
    if old is None or new is None:
        return set(all_areas)
    ob, nb = runsh_blocks(old), runsh_blocks(new)
    diff = git(repo, "diff", "--no-renames", "-U0", a, b, "--", RUNSH).stdout.decode("utf-8", "surrogateescape")
    hit = set()
    for m in re.finditer(r"^@@ -(\d+)(?:,(\d+))? \+(\d+)(?:,(\d+))? @@", diff, re.M):
        os_, oc = int(m.group(1)), int(m.group(2) if m.group(2) is not None else 1)
        ns, nc = int(m.group(3)), int(m.group(4) if m.group(4) is not None else 1)
        lines = [ob.get(k) for k in range(os_, os_ + oc)] + [nb.get(k) for k in range(ns, ns + nc)]
        if oc == 0:  # an insertion after old line os_: between it and the next
            lines += [ob.get(os_), ob.get(os_ + 1)] if os_ else [None]
        if nc == 0:
            lines += [nb.get(ns), nb.get(ns + 1)] if ns else [None]
        for o in lines:
            if o is None:
                return set(all_areas)
            hit.add(o)
    return hit


# --- Inputs ------------------------------------------------------------------

class Side:
    """One side's change, BASE..TIP, with what the rules need of it."""

    def __init__(self, repo, base, tip, man, graph, extra=()):
        self.repo, self.base, self.tip = repo, base, tip
        self.files = sorted(set(changed(repo, base, tip)) | set(extra))
        self.extra = set(extra)
        self.man, self.graph = man, graph
        self._comment, self._closure = {}, {}
        self._runsh = None

    def comment_only(self, f):
        if f in self.extra:
            return False
        if f not in self._comment:
            self._comment[f] = comment_only(show(self.repo, self.base, f), show(self.repo, self.tip, f))
        return self._comment[f]

    def runsh(self):
        if self._runsh is None:
            if RUNSH in self.extra:
                self._runsh = set(self.man["area"])
            else:
                self._runsh = runsh_areas(self.repo, self.base, self.tip, list(self.man["area"]))
        return self._runsh

    def inputs(self, kind, name):
        e = self.man[kind][name]
        hits = []
        for f in self.files:
            if not any(r.match(f) for r in e["rx_include"]) and (
                    not any(r.match(f) for r in e["rx_paths"]) or any(r.match(f) for r in e["rx_exclude"])):
                continue
            if f.endswith(".lean"):
                if (e.get("closure") or e.get("closure_lists")) and not any(r.match(f) for r in e["rx_lean"]):
                    if f not in self.closure(e):
                        continue
                if not e.get("raw_lean") and self.comment_only(f):
                    continue
            if kind == "area" and f == RUNSH and name not in self.runsh():
                continue
            hits.append(f)
        return hits

    def closure(self, e):
        key = (tuple(e.get("closure", [])), tuple(e.get("closure_lists", [])))
        if key not in self._closure:
            self._closure[key] = self.graph.closure(roots(self.repo, self.graph.revs, e))
        return self._closure[key]

    def pins(self):
        """The pin changes of this side (R0)."""
        out = [f for f in self.files if f in PIN_FILES]
        if "lakefile.toml" in self.files:
            if requires(show(self.repo, self.base, "lakefile.toml")) != requires(show(self.repo, self.tip, "lakefile.toml")):
                out.append("lakefile.toml ([[require]])")
        return out


def roots(repo, revs, e):
    rs = set(e.get("closure", []))
    for lst in e.get("closure_lists", []):
        for r in revs:
            for l in (show(repo, r, lst) or "").splitlines():
                l = l.strip()
                if l and not l.startswith("#"):
                    rs.add(l.split()[0])
    return rs


def requires(text):
    """lakefile.toml's [[require]] tables, as text (comments and blank lines dropped)."""
    out, cur = [], None
    for l in (text or "").splitlines():
        s = l.split("#", 1)[0].strip() if not re.search(r'"[^"]*#', l) else l.strip()
        if s.startswith("["):
            cur = s == "[[require]]"
            if cur:
                out.append("--")
            continue
        if cur and s:
            out.append(s)
    return out


# --- The commands ------------------------------------------------------------

def find(man, name):
    for kind in ("check", "area"):
        if name in man[kind]:
            return kind
    raise PlanError(f"unknown check or area {name!r}")


def cmd_changed(repo, man_path, name, base, head, out=sys.stdout):
    man = load_manifest(man_path)
    kind = find(man, name)
    b, h = rev(repo, base), rev(repo, head)
    g = Graph(repo, [b, h])
    hits = Side(repo, b, h, man, g).inputs(kind, name)
    print("\n".join(hits) if hits else "none", file=out)
    return 0 if hits else 1


def merge_resolved(repo, head, main, merge):
    """The files in which MERGE differs from git's own merge of HEAD and MAIN (R1)."""
    r = git(repo, "merge-tree", "--write-tree", "--no-messages", head, main, ok=(0, 1))
    auto = r.stdout.decode().split("\n")[0].strip()
    if not re.fullmatch(r"[0-9a-f]{40,64}", auto):
        raise PlanError("git merge-tree gave no tree")
    return changed(repo, auto, merge)


def cmd_plan(repo, man_path, base, head, main, merge=None, out=sys.stdout):
    man = load_manifest(man_path)
    runsh = os.path.join(repo, RUNSH)
    try:
        with open(runsh, encoding="utf-8") as f:
            errs = manifest_errors(man, f.read())
    except OSError as e:
        raise PlanError(f"cannot read {runsh}: {e}")
    if errs:
        raise PlanError("; ".join(errs))
    b, h, m = rev(repo, base), rev(repo, head), rev(repo, main)
    extra = merge_resolved(repo, h, m, rev(repo, merge)) if merge else []
    g = Graph(repo, [b, h, m])
    sh, sm = Side(repo, b, h, man, g, extra), Side(repo, b, m, man, g, extra)
    lines = []
    pins = sh.pins() + sm.pins()
    full = bool(pins)
    lines.append(f"full={'need' if full else 'skip'} "
                 f"({'pins changed: ' + ', '.join(sorted(set(pins))) if full else 'no pin changed'})")
    for c in ("build", "ax", "deps", "mct", "docs"):
        a, z = sh.inputs("check", c), sm.inputs("check", c)
        if full:
            lines.append(f"{c}=need (full gate)")
        elif a and z:
            lines.append(f"{c}=need (both sides: head {short(a)}; main {short(z)})")
        else:
            lines.append(f"{c}=skip ({'no input changed on either side' if not (a or z) else 'only ' + ('head' if a else 'main') + ' changed inputs'})")
    areas = [n for n in man["area"] if full or (sh.inputs("area", n) and sm.inputs("area", n))]
    lines.append(f"areas={','.join(areas) if areas else 'none'}")
    if extra:
        lines.append(f"resolved by hand (both sides): {short(extra)}")
    print("\n".join(lines), file=out)
    return 0


def short(fs, k=3):
    return ", ".join(fs[:k]) + (f" and {len(fs) - k} more" if len(fs) > k else "")


# --- Self-test ---------------------------------------------------------------

def selftest():
    fails, results = [], []

    def check(name, ok):
        results.append(name)
        print(("PASS " if ok else "FAIL ") + "regate_plan: " + name)
        if not ok:
            fails.append(name)

    # The repository's own manifest: it reads, the same with tomlsubset as
    # with tomllib, and names exactly run.sh's areas.
    try:
        man = load_manifest(MANIFEST)
        with open(os.path.join(ROOT, RUNSH), encoding="utf-8") as f:
            errs = manifest_errors(man, f.read())
        check(f"tests/area-inputs.toml has one entry per tests/run.sh area ({len(man['area'])}) and every check"
              + ("" if not errs else ": " + "; ".join(errs)), errs == [])
        sys.path.insert(0, os.path.join(ROOT, "scripts", "tracker"))
        import tomlsubset
        sys.path.pop(0)
        with open(MANIFEST, encoding="utf-8") as f:
            text = f.read()
        try:
            import tomllib
            same = tomllib.loads(text) == tomlsubset.loads(text)
        except ImportError:
            same = True
        check("tests/area-inputs.toml reads the same with tomlsubset as with tomllib (Python 3.7 to 3.10)", same)
    except PlanError as e:
        check(f"tests/area-inputs.toml loads: {e}", False)

    # Comment stripping.
    def co(a, b):
        return comment_only(a, b)
    check("strip: a changed line comment is comment-only", co("def f := 1 -- a\n", "def f := 1 -- b\n"))
    check("strip: a removed line comment is comment-only", co("def f := 1 -- a\n", "def f := 1\n"))
    check("strip: a nested block comment is comment-only", co("/- a /- b -/ c -/\ndef f := 1\n", "def f := 1\n"))
    check("strip: a module doc is comment-only", co("/-! x -/\ndef f := 1\n", "/-! y -/\ndef f := 1\n"))
    check("strip: a docstring is comment-only", co("/-- x -/\ndef f := 1\n", "/-- y -/\ndef f := 1\n"))
    check("strip: a docstring #guard_msgs reads is code",
          not co('/-- info: 1 -/\n#guard_msgs in #eval 1\n', '/-- info: 2 -/\n#guard_msgs in #eval 1\n'))
    check("strip: a changed definition is code", not co("def f := 1\n", "def f := 2\n"))
    check("strip: `--` inside a string is not a comment", not co('def s := "a -- b"\n', 'def s := "a -- c"\n'))
    check("strip: `/-` inside a string is not a comment", not co('def s := "/- x"\n', 'def s := "/- y"\n'))
    check("strip: a string's trailing blank is kept", not co('def s := "a \nb"\n', 'def s := "a\nb"\n'))
    check("strip: a character literal '\"' does not open a string",
          co("def c := '\"' -- x\ndef d := 1\n", "def c := '\"' -- y\ndef d := 1\n"))
    check("strip: a primed name is not a character literal", not co("def f' := 1\ndef g' := 2\n", "def f' := 1\ndef g' := 3\n"))
    check("strip: a raw string's `--` is kept", not co('def s := r#"a -- b"#\n', 'def s := r#"a -- c"#\n'))
    check("strip: a «name» holding -- is code", not co("def «a--b» := 1\n", "def «a--c» := 1\n"))
    check("strip: a comment joining two lines is code",
          not co("theorem t : True := by\n  skip /- c\n -/ trivial\n", "theorem t : True := by\n  skip trivial\n"))
    check("strip: a moved token (column) is code", not co("  /- c -/ x\n", "  x\n"))
    check("strip: an unterminated comment counts as changed", not co("/- x\ndef f := 1\n", "/- y\ndef f := 1\n"))
    check("strip: an added file counts as changed", not co(None, "def f := 1\n"))
    check("imports: the header's imports, not a commented one, not one after the header",
          imports_of("/-! doc\nimport X -/\nimport A.B\n-- import C\n/- import D -/\nimport E F -- c\n"
                     "public import G\nimport all H\n\ndef f := 1\nimport Z\n") == ["A.B", "E", "F", "G", "H"])

    # Planted repositories.
    scratch = tempfile.mkdtemp(prefix="regate-plan-", dir=os.environ.get("TMPDIR") or None)
    try:
        selftest_repo(scratch, check)
    except (PlanError, OSError, subprocess.SubprocessError) as e:
        check(f"the planted repositories could be set up: {e}", False)
    finally:
        shutil.rmtree(scratch, ignore_errors=True)
    print(f"regate_plan: {len(results)} tests, {len(fails)} failed")
    return 1 if fails else 0


PLANT_MANIFEST = '''
[[check]]
name = "build"
paths = ["**/*.lean", "lakefile.toml"]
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
raw_lean = true
[[check]]
name = "docs"
paths = ["**/*.md"]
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
closure = ["Drv.Main"]
'''

PLANT_RUNSH = '''#!/usr/bin/env bash
area_list=(
  "intake: intake"
  "driver: driver"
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
'''


def selftest_repo(scratch, check):
    repo = os.path.join(scratch, "r")
    os.makedirs(repo)
    env_ok = dict(os.environ, GIT_AUTHOR_NAME="t", GIT_AUTHOR_EMAIL="t@t", GIT_COMMITTER_NAME="t",
                  GIT_COMMITTER_EMAIL="t@t", GIT_CONFIG_NOSYSTEM="1", HOME=scratch)
    os.environ.update({k: env_ok[k] for k in ("GIT_AUTHOR_NAME", "GIT_AUTHOR_EMAIL", "GIT_COMMITTER_NAME",
                                              "GIT_COMMITTER_EMAIL")})
    man = os.path.join(scratch, "m.toml")
    with open(man, "w", encoding="utf-8") as f:
        f.write(PLANT_MANIFEST)

    def g(*a):
        return git(repo, *a)

    def write(files):
        for p, t in files.items():
            fp = os.path.join(repo, p)
            if t is None:
                os.remove(fp)
                continue
            os.makedirs(os.path.dirname(fp), exist_ok=True)
            with open(fp, "w", encoding="utf-8") as f:
                f.write(t)

    def commit(files, msg):
        write(files)
        g("add", "-A"); g("commit", "-q", "--allow-empty", "-m", msg)
        return g("rev-parse", "HEAD").stdout.decode().strip()

    g("init", "-q", "-b", "main")
    base = commit({
        "lakefile.toml": 'name = "p"\n\n[[require]]\nname = "Dep"\nrev = "aaa"\n\n[[lean_lib]]\nname = "Tests"\nsrcDir = "tests/lean"\nroots = ["T1"]\n',
        "lean-toolchain": "v1\n", "thms.txt": "Spec.Stmt Spec.Stmt.s\n",
        "Spec/Stmt.lean": "import Spec.Def\ndef s := Spec.Def.d\n", "Spec/Def.lean": "def d := 1 -- c\n",
        "Drv/Main.lean": "import Drv.Core\n", "Drv/Core.lean": "def core := 1\n",
        "Proof/P.lean": "import Spec.Stmt\ntheorem p : True := trivial\n",
        "tests/lean/T1.lean": "def t1 := 1\n", "golden/s.txt": "s\n", "mc.py": "x = 1\n", "README.md": "a\n",
        "tests/run.sh": PLANT_RUNSH}, "base")

    def branch(name, files):
        g("checkout", "-q", "-B", name, base)
        return commit(files, name)

    def plan(h, m, merge=None):
        buf = Buf()
        cmd_plan(repo, man, base, h, m, merge=merge, out=buf)
        return dict(l.split("=", 1) for l in buf.text.splitlines() if "=" in l.split(" ")[0])

    def chg(name, h):
        buf = Buf()
        rc = cmd_changed(repo, man, name, base, h, out=buf)
        return rc, buf.text.split()

    def step(p, k):
        return p[k].split(" ")[0]

    cwd = os.getcwd()
    os.chdir(repo)
    try:
        # changed
        h_mc = branch("h-mc", {"mc.py": "x = 2\n"})
        h_doc = branch("h-doc", {"README.md": "b\n"})
        check("changed: mct's input changed: exit 0, the file named", chg("mct", h_mc) == (0, ["mc.py"]))
        check("changed: no input of mct changed: exit 1, none", chg("mct", h_doc) == (1, ["none"]))
        for bad, args in (("an unknown check", ("nope", base, h_mc)), ("an unknown revision", ("mct", base, "nosuchrev")),
                          ("an unreadable manifest", None)):
            try:
                if args is None:
                    cmd_changed(repo, os.path.join(scratch, "missing.toml"), "mct", base, h_mc, out=Buf())
                else:
                    cmd_changed(repo, man, *args, out=Buf())
                check(f"changed: {bad} is an error", False)
            except PlanError:
                check(f"changed: {bad} is an error (exit 2)", True)
        # comment-only Lean: raw for mct, not for build
        h_cm = branch("h-cm", {"Spec/Def.lean": "def d := 1 -- other\n"})
        m_code = branch("m-code", {"Spec/Def.lean": "def d := 2 -- c\n", "Drv/Core.lean": "def core := 2\n"})
        p = plan(h_cm, m_code)
        check("plan: a comment-only Lean change on one side skips build, ax and deps",
              (step(p, "build"), step(p, "ax"), step(p, "deps")) == ("skip", "skip", "skip"))
        check("plan: mct reads raw text, so a comment-only change on one side and code on the other needs it",
              step(p, "mct") == "need")
        h_code = branch("h-code", {"Spec/Def.lean": "def d := 3 -- c\n"})
        p = plan(h_code, m_code)
        check("plan: code changed in the statements' closure on both sides: build, ax and deps",
              (step(p, "build"), step(p, "ax"), step(p, "deps")) == ("need", "need", "need"))
        # closure membership: Proof/P.lean is outside Drv.Main's closure
        h_proof = branch("h-proof", {"Proof/P.lean": "import Spec.Stmt\ntheorem p : True := by trivial\n"})
        p = plan(h_proof, m_code)
        check("plan: a proof outside lean-cc's closure on one side, lean-cc's code on the other: no area, but build",
              p["areas"].split(" ")[0] == "none" and step(p, "build") == "need" and step(p, "deps") == "skip")
        h_drv = branch("h-drv", {"Drv/Core.lean": "def core := 3\n"})
        p = plan(h_drv, m_code)
        check("plan: both sides change lean-cc's closure: its areas", p["areas"] == "intake,driver")
        h_t = branch("h-t", {"tests/lean/T1.lean": "def t1 := 2\n"})
        p = plan(h_t, m_code)
        check("plan: a lean_paths file counts outside the closure (intake), not where it is not listed (driver)",
              p["areas"] == "intake")
        # a new import brings a module into the closure (union of the revisions' graphs)
        m_imp = branch("m-imp", {"Drv/Core.lean": "import Proof.Q\ndef core := 1\n", "Proof/Q.lean": "def q := 1\n"})
        h_q = branch("h-q", {"Proof/Q.lean": "def q := 2\n"})
        p = plan(h_q, m_imp)
        check("plan: a module main's side imports into lean-cc's closure counts on the other side", p["areas"] == "intake,driver")
        # docs
        m_doc = branch("m-doc", {"README.md": "c\n"})
        p = plan(h_doc, m_doc)
        check("plan: documents on both sides: docs only",
              step(p, "docs") == "need" and p["areas"] == "none" and step(p, "build") == "skip")
        h_n = branch("h-n", {"NOTES.md": "h\n"})
        m_n = branch("m-n", {"NOTES.md": "m\n", "README.md": "m\n"})
        p = plan(h_n, m_n)
        check("plan: a document an area includes counts for it, despite its exclude", p["areas"] == "driver")
        # pins
        for label, files in (("lean-toolchain", {"lean-toolchain": "v2\n"}),
                             ("a [[require]] rev", {"lakefile.toml": 'name = "p"\n\n[[require]]\nname = "Dep"\nrev = "bbb"\n\n[[lean_lib]]\nname = "Tests"\nsrcDir = "tests/lean"\nroots = ["T1"]\n'})):
            h_pin = branch("h-pin", files)
            p = plan(h_pin, m_doc)
            check(f"plan: {label} changed on one side: the full gate", step(p, "full") == "need" and step(p, "build") == "need"
                  and p["areas"] == "intake,driver")
        h_roots = branch("h-roots", {"lakefile.toml": 'name = "p"\n\n[[require]]\nname = "Dep"\nrev = "aaa"\n\n[[lean_lib]]\nname = "Tests"\nsrcDir = "tests/lean"\nroots = ["T1", "T2"]\n'})
        p = plan(h_roots, m_code)
        check("plan: lakefile.toml's roots (not a pin): no full gate, but build", step(p, "full") == "skip" and step(p, "build") == "need")
        # run.sh blocks
        rs = PLANT_RUNSH.split("\n")
        def runsh(old, new):
            return "\n".join(new if l == old else l for l in rs)
        h_ri = branch("h-ri", {"tests/run.sh": runsh("echo intake 2", "echo intake 3")})
        m_rd = branch("m-rd", {"tests/run.sh": runsh("echo driver 2", "echo driver 3")})
        p = plan(h_ri, m_rd)
        check("plan: run.sh's intake block on one side, its driver block on the other: no area", p["areas"] == "none")
        m_ri = branch("m-ri", {"tests/run.sh": runsh("echo intake 1", "echo intake 0")})
        p = plan(h_ri, m_ri)
        check("plan: run.sh's intake block on both sides: intake", p["areas"] == "intake")
        m_rs = branch("m-rs", {"tests/run.sh": runsh("shared=1", "shared=2")})
        p = plan(h_ri, m_rs)
        check("plan: run.sh's shared setup on one side, a block on the other: that area", p["areas"] == "intake")
        h_rs = branch("h-rs", {"tests/run.sh": runsh("shared=1", "shared=3")})
        p = plan(h_rs, m_rd)
        check("plan: run.sh's shared setup on one side meets every area: the other side's block decides (driver)",
              p["areas"] == "driver")
        p = plan(h_rs, m_rs)
        check("plan: run.sh's shared setup on both sides: every area", p["areas"] == "intake,driver")
        h_rins = branch("h-rins", {"tests/run.sh": runsh("echo intake 1", "echo intake 1\necho intake 1b")})
        p = plan(h_rins, m_ri)
        check("plan: a line inserted inside the intake block counts for intake only", p["areas"] == "intake")
        # R1: a hand resolution counts on both sides
        g("checkout", "-q", "h-doc")
        r = subprocess.run(["git", "-C", repo, "merge", "-q", "--no-edit", "m-doc"], stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        write({"README.md": "resolved\n", "mc.py": "x = 9\n"})
        g("add", "-A"); g("commit", "-q", "-m", "merge")
        merge = g("rev-parse", "HEAD").stdout.decode().strip()
        p = plan(h_doc, m_doc, merge=merge)
        check("plan: a file edited in the merge (R1) counts on both sides (mct)", r.returncode != 0 and step(p, "mct") == "need")
        # the manifest names exactly run.sh's areas
        m = load_manifest(man)
        check("manifest: an area of run.sh without an entry is reported",
              manifest_errors(m, PLANT_RUNSH.replace('  "driver: driver"\n', '  "driver: driver"\n  "lake: lake"\n'))
              == ["area lake has no [[area]] entry in the manifest"])
        check("manifest: an entry of no area is reported",
              manifest_errors(m, PLANT_RUNSH.replace('  "driver: driver"\n', ""))
              == ["[[area]] driver is not an area of tests/run.sh"])
        with open(os.path.join(scratch, "bad.toml"), "w", encoding="utf-8") as f:
            f.write(PLANT_MANIFEST.replace('name = "docs"\npaths = ["**/*.md"]\n', ""))
        try:
            load_manifest(os.path.join(scratch, "bad.toml"))
            check("manifest: a missing check is an error", False)
        except PlanError:
            check("manifest: a missing check is an error", True)
        check("glob: **/*.md matches a top-level file and a nested one, not a .mdx",
              all(glob_re("**/*.md").match(x) for x in ("a.md", "d/e/a.md")) and not glob_re("**/*.md").match("a.mdx"))
        check("glob: * stays within a directory", glob_re("scripts/*.lean").match("scripts/A.lean")
              and not glob_re("scripts/*.lean").match("scripts/x/A.lean"))
    finally:
        os.chdir(cwd)


class Buf:
    def __init__(self):
        self.text = ""

    def write(self, s):
        self.text += s


def main(argv):
    man = MANIFEST
    if "--manifest" in argv:
        i = argv.index("--manifest")
        if i + 1 >= len(argv):
            print("regate_plan: --manifest needs a file", file=sys.stderr)
            return 2
        man = argv[i + 1]
        argv = argv[:i] + argv[i + 2:]
    merge = None
    if "--merge" in argv:
        i = argv.index("--merge")
        if i + 1 >= len(argv):
            print("regate_plan: --merge needs a revision", file=sys.stderr)
            return 2
        merge = argv[i + 1]
        argv = argv[:i] + argv[i + 2:]
    try:
        if argv == ["--selftest"]:
            return selftest()
        repo = os.getcwd()
        if len(argv) == 4 and argv[0] == "changed" and merge is None:
            return cmd_changed(repo, man, argv[1], argv[2], argv[3])
        if len(argv) == 4 and argv[0] == "plan":
            return cmd_plan(repo, man, argv[1], argv[2], argv[3], merge=merge)
        print(__doc__.split("\n\n")[1], file=sys.stderr)
        return 2
    except PlanError as e:
        print(f"regate_plan: {e}", file=sys.stderr)
        return 2


if __name__ == "__main__":
    sys.exit(main(sys.argv[1:]))
