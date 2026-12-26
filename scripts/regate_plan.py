#!/usr/bin/env python3
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""regate_plan.py: which merge-gate checks and test areas a merge must re-run.

Usage: python3 -I scripts/regate_plan.py changed CHECK BASE HEAD [--gate-env] [--repo DIR] [--manifest FILE]
       python3 -I scripts/regate_plan.py plan BASE HEAD MAIN [--merge MERGE] [--gate-env] [--repo DIR] [--manifest FILE]
       python3 -I scripts/regate_plan.py refresh-lines FILE... [--repo DIR]
       python3 -I scripts/regate_plan.py --selftest
(Python 3.8 or later; Git 2.43 or later, for `git merge-tree --write-tree`
and `--attr-source`; plan checks the version.)
DIR is the repository, a checkout or a bare one; by default the one
holding the current directory. Files are read at the revisions named,
never from a working tree (but by refresh-lines, below). `plan` has git merge HEAD and MAIN itself,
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
The one exception is `lakefile_parsed`, which `plan` reads from the
merge's version alone (below).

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

  full=need|skip (...)    R0, the full gate, when any of these holds at
                          HEAD, MAIN or the merge against BASE: a pin
                          differs (lake-manifest.json's, lean-toolchain's
                          or lakefile.lean's tree entry, lakefile.lean
                          being the configuration Lake prefers, which this
                          does not read; or lakefile.toml's [[require]]
                          entries, compared parsed and typed); or
                          lakefile.toml changed and its [[require]]
                          cannot be compared (no TOML reader, not TOML,
                          not UTF-8, not a regular file, or past what
                          the parser or the comparison takes), which the
                          evidence says as such, not as a changed pin; or
                          a pin file is a symbolic link at BASE, HEAD,
                          MAIN or the merge (its target cannot be
                          compared; the evidence says so apart from the
                          other reasons). For lakefile.toml's
                          [[require]], a comparison with a link at either
                          end gives only the link reason; the other
                          revisions are still compared. Every check line then says need,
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
MERGE differs from that merge is a candidate (a changed path, before
each entry's rules) on both sides. When git's merge has a conflict
(some conflicts name no file), every path either side changed since
BASE, or in which the merge differs from either tip, is a candidate on
both sides instead (a line "conflicted merge: ..." says so). A path in which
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
merge equal HEAD's as the check observes them (byte for byte, but for an
opted-in lakefile.toml, which is equal as lake_canon reads it: see
`lakefile_parsed` below), which the gate at BASE checked. If HEAD's side
changes none of them, they equal MAIN's, and main is green. So only a
check whose inputs both sides changed can change its verdict. This holds
as far as tests/area-inputs.toml over-approximates what each check
reads, the parts its rules ignore included: modules outside a closure
must not affect the check in the merge either (so the closures read the
merge as well as the tips). That
is the point to trust and to review. A gate that skips a
step should keep this script's output as its evidence.

The environment contract. An area's verdict is also a function of the
environment it runs in, which no manifest lists. So a skip is sound only
for an area run as the gate runs it:
  env -i PATH=... HOME=... TMPDIR=... LANG=... LEAN_NUM_THREADS=...
         LAKE_ARTIFACT_CACHE=... LAKE_CACHE_DIR=...
         PYTHONDONTWRITEBYTECODE=1
         VCC_GATE_ENV=1 tests/run.sh --gate --only AREAS
(each allowlisted variable passed only if set). tests/run.sh --gate
checks that: without VCC_GATE_ENV=1, or with any other exported
variable, or with a newline in PATH or an entry that is not an absolute
directory outside the checkout (no . or .. component, compared after
normalising it) or that holds a symbolic link into the checkout, or when
elan is on PATH and would not run the checkout's lean-toolchain in it (a
directory override), or when the checkout holds a file its commit does not (an
untracked or a modified file), it ignores --only and runs every area.
Since a skip can be taken with no run at all (plan names no area, or
`changed AREA` exits 1), the gate honours one only when `tests/run.sh
--gate --check-env` (the check alone: exit 0 in that environment, 1
outside it), run in the environment the areas run in, exits 0. On exit
0 it prints `state=DIGEST`, a digest of the allowlisted variables as
inherited, the Lean the checkout selects (`lean --print-prefix` run in
it, and the lake on PATH by its physical path and `lake --version` run
in it), and the checkout's
ignored local inputs (the bench cache, .cache/bench, which build-systems
and difftest use when present), and the gate reuses an earlier run's results only
from a run whose check exited 0 with the same state line. `plan` and `changed`
take --gate-env to say the areas will run so; without it, plan names
every area and `changed AREA` exits 0. Under the contract, a variable a
script reads that is not on the allowlist is unset, and edges are
reviewed for that. What still enters is the allowlist's values and the
files read under HOME: elan's toolchains and settings (~/.elan), git's
configuration (~/.gitconfig, ~/.config/git/), Lake's artifact cache
(~/.cache/lake, or LAKE_CACHE_DIR), the C frontend's header cache
(~/.cache, LeanCFrontend.Headers.directory), and, for a python3 run
without -I, the user site directory (~/.local/lib/python*/). These are
the gate host's, the same on both sides of a merge.

The fresh worktree (coordinator ruling, round-21 checkpoint). A gate
reuses an earlier run's results (a skip, or a check's or area's earlier
verdict) only from a run in a fresh worktree: one vcc-newwt made for that
head, never used for an earlier gate, its dependency checkouts the pinned
ones (scripts/dep_pins.py), the areas run in the environment above.
Anything else takes a full run. The gate (gate.sh) checks freshness
itself, before the build: vcc-newwt writes the full HEAD sha to
`$(git rev-parse --absolute-git-dir)/vcc-fresh-head` (the worktree's
private git directory, outside the checkout); the gate renames it to
`vcc-fresh-head.used` (so a worktree is fresh for one gate), and
requires HEAD to equal it, `git status --porcelain --ignored
--untracked-files=normal` to print nothing or exactly `!! .lake/`, `git
ls-files -v` to show only `H ` entries, no sparse checkout, no empty
directory outside .git and .lake, and .lake to hold only packages/ with
no .lake/packages/*/.lake (vcc-newwt seeds the dependency checkouts
alone, without their .lake: no build outputs, which the build takes from
the artifact cache, and no package overrides file; it seeds each
checkout's tracked files only, with replacement objects off, and the
packages directory and each checkout must be real directories); failing
any, genv=1 (`fresh=no: REASON`). Before anything runs, the gate also:
unsets CDPATH and every inherited GIT_* variable (read from its environment as the
kernel holds it) and verifies none remains, so every git command reads
the worktree it is run in; requires `git rev-parse --show-toplevel` to
equal the worktree's `pwd -P` (else exit 2); and refuses (exit 2) a
FIFO, socket or device anywhere outside .git, .lake included (the build
reads fixture directories before the first sample). It reads HEAD once
(head=); base= and the merge base use head=, not HEAD,
and whether the planner's contract applies at all is decided from head=
itself (`git cat-file -e <head>:scripts/regate_plan.py`), never from the
files on disk later. In every tree, with the planner or not, HEAD is
compared with head= before the checks start and again before any
verdict is printed, and each sample compares it before and after; a
mismatch gives genv=1 (`head-moved: HEAD is not <sha> before the
checks|after the checks`). The empty-plan skip and the --only subset
both require an unmoved HEAD; mct always runs (gate.sh does not call
`changed mct`). A caller reads genv:
anything but 0 or n/a means every check and area is re-run, even when
areas=skip. One gate runs per worktree at a time (a lock in the
worktree's private git directory) and per log directory (a lock there);
a second exits 2. An empty plan (no area to run) is a skip only with
genv=0, and then reads `areas=skip (plan: none)`; otherwise (genv=n/a
too) every area runs. Nothing but the gate writes the worktree during
the run; a change made and undone between the samples is outside the
contract (coordinator ruling, round-26 checkpoint: the threat model is
accidental staleness from normal workflows, not deliberate local
tampering). tests/run.sh --gate --check-env adds its own
conditions: PYTHONDONTWRITEBYTECODE=1 exactly; a checkout path of
letters, digits and . _ / + - only (the harnesses split tool paths on
blanks); no replacement refs (git runs without replacement objects, as
here); no FIFO, socket or device in the checkout outside .git, .lake
and tests/out, every directory there readable, writable and searchable, and no
default ACL on one; a umask leaving the owner every bit; HOME, TMPDIR
and LAKE_CACHE_DIR, when set, absolute; and scripts/dep_pins.py
--strict (the packages directory relative, inside the workspace, with
no .. component; no ignored file in a dependency checkout but its .lake/, real
directories, no FIFO, socket or device, no directory it cannot list,
executable bits compared, and, only with --strict, a partial clone only
with git 2.45 or later (which honours GIT_NO_LAZY_FETCH; checked before
any of its objects is read) and each checkout's HEAD commit, its trees
and its blobs read whole from the local object store and hashed; the
planner hashes every commit, tree and blob it reads the same way).
The environment it reads NUL-delimited, a record per variable. So
no __pycache__ exists before the run, and an
interpreter has no earlier bytecode to read; the areas run with
PYTHONDONTWRITEBYTECODE=1 and no bytecode prefix. The build, the
planner and every check run in the fixed environment too (only git
keeps the caller's); when the first sample below fails, every area
runs. tests/run.sh --gate --check-env is sampled after the build,
before any check (the build moves the dependency checkouts to their
pins), and once more after all the checks have finished, and both must exit 0 with the same
state line; after the run the checkout holds the run's
own tests/out/ and __pycache__/, which that check allows: status allows
them as ignored entries, and its special-file, permission and ACL scans
skip tests/out/ (the run's probes leave default ACLs there, and one
stopped part way could leave its FIFO; before the run, the gate's own
scan covers it).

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
    `lean_paths`, or (`closure_auto`) a reviewed line names it. A
    closure list's word that names a Lake target adds that target's roots
    (every module, for globs or an unreadable lakefile.toml). The import
    lines are read at every revision named, joined. An import of another
    package's module is not followed. A header this script cannot read
    makes the closure every module;
  - a .lean file's change counts even if it only touches comments: Lean
    can observe comments (custom tokens containing `--`, source
    positions, `Syntax.reprint`, reading the file), so that cannot be
    decided soundly here;
  - lakefile.toml, for an entry with `lakefile_parsed` (one whose result
    depends on the file only through its parse, and not on the order of
    a library's roots), in `plan` only: not on a side whose file reads
    as BASE's (lake_canon: in order and typed, but each library's roots
    sorted) when the merge's file reads as the other tip's and is, mode
    and bytes, one tip's (so Lake has already read those bytes in a gate
    or on main); the four revisions all have it as a regular file, with
    the same mode, and its UTF-8 text parses at each (a TOML reader is
    needed); none has a lakefile.lean; and no .gitattributes changed. Then the merge's configuration is the other tip's, which is
    what skipping on this side needs. The flag is the merge's manifest's
    (or the --manifest override's), not joined with the other versions:
    it is a claim about the scripts the merge runs, which are the
    relied-on tip's whenever the other side changed none of the entry's
    inputs. In `changed`, and otherwise, its bytes and mode count when the
    entry's globs take it. (The paths R1
    names are candidates on the sides R1 gives them to, subject to this
    rule.);
  - a .gitattributes file, anywhere, for every entry (it decides the
    bytes a checkout holds: working-tree-encoding, eol, filters);
  - when the tree has a symbolic link at any revision: every path, for
    every entry (a link can lead anywhere), and every closure is every
    module. So is every closure when lakefile.toml cannot be read (no
    TOML reader: Python before 3.11), when any revision has a
    lakefile.lean, and when lakefile.toml names targets Lake builds
    whatever the imports say (needs, extraDepTargets, moreLinkObjs,
    moreLinkLibs, plugins, dynlibs).

closure_auto (an area's closure from what its scripts run). Soundness
rests on string equality, not on reading shell or Python. From
tests/run.sh, with every other area's `if area ...; then ... fi` blocks
blanked, each file reached is cut into units (a Python logical line or
comment line; elsewhere a line with its backslash continuations). A unit
holding a trigger word (lake, LAKE, lean, lakefile, a .lean, .olean or
.ilean name, import, LEAN_PATH, a script name built by an expansion or a
glob, or the basename of a tracked file that holds one, to a fixed point)
must appear verbatim in tests/area-lines.json, at the same revision, with
its edges, and the file's SHA-256 must be the digest listed for it there
(any edit to a reviewed file, a line without a trigger word included,
widens until the digest is refreshed); it then adds them (none, all, default, target:T, module:M,
lean:P, script:P, the last followed in turn). Any other such unit, an
`all` edge, or an edge naming what the revision lacks makes the area's
closure every module, and so does a missing tests/area-lines.json. The
roots also take every executable's root and the imports of the .lean
files under tests/ and scripts/. A listed line's edges are stated for
the values its file gives its variables and the directory it runs in; a
listed line whose edges are wrong or incomplete is a defect of the list.

`refresh-lines FILE...` is the one command that writes: after a reviewer
has checked a file's listed lines against its new text, it sets the
file's digest in the working tree's tests/area-lines.json and prints the
file's trigger lines that are not listed and its listed lines that are
gone (exit 1 if any). The change it makes is part of the pull request's
diff. No gate runs it.
"""

import functools
import hashlib
import json
import os
import posixpath
import re
import shutil
import signal
import stat
import struct
import subprocess
import sys
import tempfile
import time
import types
import zlib

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
MANIFEST = "tests/area-inputs.toml"
CHECKS = ("build", "ax", "deps", "mct", "docs")
RUNSH = "tests/run.sh"
# lakefile.lean, when present, is the configuration Lake reads (it wins
# over lakefile.toml), and this cannot read it: a change to it is a pin's
# (R0), and while any revision has it every module counts (Graph.wide).
PIN_FILES = ("lake-manifest.json", "lean-toolchain", "lakefile.lean")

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
        # PATH as given, git resolving it (in filesystem order: a .. after a
        # link is the link target's parent); then the absolute top level git
        # prints, only its record terminator removed (a name may end in a
        # blank).
        line = lambda r: text(r.stdout)[:-1] if text(r.stdout).endswith("\n") else text(r.stdout)
        bare = line(git(path, "rev-parse", "--is-bare-repository"))
        self.path = line(git(path, "rev-parse", "--absolute-git-dir" if bare == "true" else "--show-toplevel"))
        fmt = line(git(self.path, "rev-parse", "--show-object-format"))
        if fmt not in ("sha1", "sha256"):
            raise PlanError(f"git: an unknown object format {fmt!r}")
        self.fmt = fmt
        self._trees, self._blobs, self._seen = {}, {}, set()

    def objects(self, oids, kinds):
        """The bytes of each object OID, read whole and hashed (git does not
        check a loose object's bytes against its name: a damaged one could
        read as other contents), each of a type in KINDS."""
        need = list(dict.fromkeys(oids))
        if not need:
            return {}
        data = git(self.path, "cat-file", "--batch", stdin="".join(o + "\n" for o in need).encode()).stdout
        got, i = {}, 0
        for o in need:
            j = data.find(b"\n", i)
            head = data[i:j].split() if j >= 0 else []
            if len(head) != 3 or head[0] != o.encode() or head[1].decode() not in kinds or not head[2].isdigit():
                raise PlanError(f"git cat-file: no {'/'.join(kinds)} {o}")
            size = int(head[2])
            body = data[j + 1:j + 1 + size]
            if len(body) != size or data[j + 1 + size:j + 2 + size] != b"\n" \
                    or hashlib.new(self.fmt, head[1] + b" %d\0" % size + body).hexdigest() != o:
                raise PlanError(f"git cat-file: object {o} is damaged (its bytes are not its name's)")
            got[o] = body
            i = j + 2 + size
        if i != len(data):
            raise PlanError("git cat-file: unexpected output")
        return got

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
            # The commit, its tree and every tree below it, hashed first: git
            # lists what those objects' bytes say.
            # (R may also name a tree, such as merge-tree's.)
            out = git(self.path, "rev-parse", "--verify", "-q", "--end-of-options", r + "^{tree}", ok=(0, 1, 128))
            if out.returncode:
                raise PlanError(f"unknown revision {r!r}")
            root = text(out.stdout).strip()
            c = text(git(self.path, "rev-parse", "--verify", "-q", "--end-of-options", r + "^{commit}", ok=(0, 1, 128)).stdout).strip()
            if c:
                commit = self.objects([c], ("commit",))[c]
                if not commit.startswith(b"tree " + root.encode() + b"\n"):
                    raise PlanError(f"git: commit {c} does not name the tree {root}")
            out = text(git(self.path, "ls-tree", "-r", "-t", "-z", "--full-tree", root).stdout)
            t, trees = {}, [root]
            for ent in out.split("\0"):
                if ent:
                    meta, p = ent.split("\t", 1)
                    mode, typ, oid = meta.split()
                    if typ == "tree":
                        trees.append(oid)
                        continue
                    t[p] = (mode, oid if typ == "blob" else typ + ":" + oid)
            self.objects([o for o in trees if o not in self._seen], ("tree",))
            self._seen.update(trees)
            self._trees[r] = t
        return self._trees[r]

    def blobs(self, oids):
        need = [o for o in dict.fromkeys(oids) if o not in self._blobs and ":" not in o]
        for o, b in self.objects(need, ("blob",)).items():
            self._blobs[o] = text(b)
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

def load_tomlsubset():
    """scripts/tracker/tomlsubset.py, compiled from its source as it is
    now: never from a __pycache__ file, which an earlier checkout's
    source of the same size and second could have left, and nothing
    written. Its module object (cached; raises OSError or SyntaxError)."""
    mod = sys.modules.get("_regate_tomlsubset")
    if mod is None:
        path = os.path.join(ROOT, "scripts", "tracker", "tomlsubset.py")
        with open(path, "rb") as f:
            code = compile(f.read(), path, "exec", dont_inherit=True)
        mod = types.ModuleType("_regate_tomlsubset")
        mod.__file__ = path
        sys.modules["_regate_tomlsubset"] = mod
        try:
            exec(code, mod.__dict__)
        except BaseException:
            del sys.modules["_regate_tomlsubset"]
            raise
    return mod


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
    try:
        tomlsubset = load_tomlsubset()
    except (OSError, SyntaxError, ImportError) as e:
        raise PlanError(f"no TOML reader: {e}")
    try:
        return tomlsubset.loads(s)
    except tomlsubset.TomlError as e:
        raise PlanError(f"{label}: {e}")


KEYS = {"name": str, "paths": list, "exclude": list, "include": list, "closure": list, "closure_lists": list,
        "closure_files": list, "closure_auto": bool, "lean_paths": list, "lakefile_parsed": bool}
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
    """lakefile.toml parsed, or None (absent, or not readable here: no
    TOML reader, not UTF-8, which tomllib.load refuses, or not TOML,
    nested or sized past what the parser takes included)."""
    if s is None or has_bad_utf8(s):
        return None
    try:
        import tomllib
    except ImportError:
        return None
    try:
        t = tomllib.loads(s)
    except (tomllib.TOMLDecodeError, RecursionError, ValueError):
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


# Keys naming targets Lake builds whatever the imports say: prerequisites,
# link inputs (moreLinkObjs, moreLinkLibs) and elaboration inputs
# (plugins, dynlibs), at the package, library or executable level.
# precompileModules and precompileLibrary too: a precompiled library's
# shared facet builds all its roots, whatever the importer reaches.
PREREQ_KEYS = ("needs", "extraDepTargets", "moreLinkObjs", "moreLinkLibs", "plugins", "dynlibs",
               "precompileModules", "precompileLibrary")


class Graph:
    """The import graph of the repository's own modules at a set of revisions, joined."""

    def __init__(self, repo, revs):
        self.repo, self.revs, self.edges, self.files = repo, list(revs), {}, {}
        self.unknown = set()  # modules whose header could not be read
        self.closures = {}  # Side.closure's, shared by the sides
        self.reviewed = {}  # auto_roots': per revision, tests/area-lines.json, the inventory, run.sh's area blocks
        self.imports = {}  # blob to imports_of
        self.lake = []
        self.mods_at = []  # per revision, the modules it has
        self.wide = False  # a link Lean or Lake may follow: every module counts
        for r in revs:
            s = repo.show(r, "lakefile.toml")
            lf = lakefile(s)
            self.lake.append(lf)
            dirs = src_dirs(lf, s)
            tree = repo.tree(r)
            if "lakefile.lean" in tree:
                self.wide = True  # the configuration Lake reads, which this cannot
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
            self.mods_at.append({m for p, _ in ent for m in modules_of(p, dirs)})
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


# --- closure_auto: reviewed lines ---------------------------------------------
#
# Soundness rests on string equality, not on reading shell or Python. A
# line of a script that can touch Lean or Lake, or name another script,
# carries a trigger word (TRIGGER, or the name of a file of the
# inventory). Each such line an area can reach must appear verbatim in
# tests/area-lines.json with its edges (what it builds, runs, imports or
# names), reviewed by hand; any other one widens the area to every
# module. The edges of a listed line are stated as reviewed: for the
# values its own file gives the variables it uses and the directory that
# file runs it in (a loop over a literal list, `cc=...` bound above). A
# line whose meaning a caller's environment can change says `all`. So that
# a change to a line without a trigger word (rebinding such a variable)
# cannot keep a stale edge, each reviewed file's digest is listed too: a
# file that differs from it widens every area that reaches it.

LINES = "tests/area-lines.json"
# lake, lean, LAKE and lakefile as words (an underscore joins: lake_run,
# LAKE_BIN, lean_prefix count; a hyphen does not: lean-cc is the
# compiler, whose root every closure_auto area takes), a .lean, .olean or
# .ilean name, import, LEAN_PATH, and a script name built by an expansion
# or a glob ("$t.sh", bench/*-helper.py). Environment variables are not
# triggers: an area's run has the gate's fixed environment (the contract
# in the docstring), so a variable outside it reads as unset.
TRIGGER = re.compile(r"(?<![A-Za-z0-9-])(?:lake|LAKE|lean|lakefile)(?![A-Za-z0-9-])|\.[io]?lean\b|\bimport\b|LEAN_PATH"
                     r"|(?:[*?\]}]|\$\{?\w+\}?)[\w.-]*\.(?:sh|py)\b")
EDGE = re.compile(r"(none|all|default)|(target|module|lean|script):(\S+)")
AREA_IF = re.compile(r"^[ \t]*if (area [a-z-]+(?: \|\| area [a-z-]+)*); then[ \t]*(?:#[^\n]*)?$", re.M)


def load_lines(s, label):
    """tests/area-lines.json: {script: {"digest": SHA, edges: [line, ...]}},
    as ({script: {line: [edge, ...]}}, {script: SHA}). SHA is the SHA-256
    of the script's bytes as reviewed (refresh-lines writes it). EDGES is a
    space-separated list: none, all,
    default (a bare `lake build`), target:T (a Lake target's roots),
    module:M (M's closure, and the roots of a target named M, as Lake reads
    a bare operand), lean:P (a tracked .lean file: it counts, and its imports),
    script:P (a tracked file it runs, sources or reads as code: followed).
    A line is its text with each physical line stripped of the blanks
    around it (units)."""
    def pairs(kv):
        keys = [k for k, _ in kv]
        if len(set(keys)) != len(keys):
            raise ValueError("a key given twice: " + ", ".join(sorted({k for k in keys if keys.count(k) > 1})))
        return dict(kv)
    try:
        d = json.loads(s, object_pairs_hook=pairs)
    except ValueError as e:
        raise PlanError(f"{label}: {e}")
    out, digests = {}, {}
    if not isinstance(d, dict):
        raise PlanError(f"{label}: not an object")
    for p, groups in d.items():
        if not isinstance(groups, dict):
            raise PlanError(f"{label}: {p}: not an object")
        out.setdefault(p, {})
        for edges, lines in groups.items():
            if edges == "digest":
                if not (isinstance(lines, str) and re.fullmatch(r"[0-9a-f]{64}", lines)):
                    raise PlanError(f"{label}: {p}: bad digest {lines!r}")
                digests[p] = lines
                continue
            es = edges.split()
            if not es or not all(EDGE.fullmatch(e) for e in es) or len(set(es)) != len(es) \
                    or (len(es) > 1 and ({"none", "all"} & set(es))) or not isinstance(lines, list) \
                    or not all(isinstance(x, str) for x in lines):
                raise PlanError(f"{label}: {p}: bad entry {edges!r}")
            for x in lines:
                if x in out.setdefault(p, {}):
                    raise PlanError(f"{label}: {p}: listed twice: {x!r}")
                out[p][x] = es
    return out, digests


def digest(t):
    """The SHA-256 of a file's text T (read with surrogateescape: its bytes)."""
    return hashlib.sha256(t.encode("utf-8", "surrogateescape")).hexdigest()


def is_python(p, t):
    return p.endswith(".py") or bool(re.match(r"#![^\n]*\bpython", t))


def units(p, t):
    """(first line, key) of each unit of the file P (text T): in Python,
    a logical line (a statement with its continuation lines, or a comment
    line); elsewhere a line with its backslash continuations. The key is
    the unit's text, each physical line stripped of the blanks around it."""
    lines = t.split("\n")
    spans = []
    if is_python(p, t):
        import io
        import tokenize
        try:
            start = None
            done = set()
            for tok in tokenize.generate_tokens(io.StringIO(t).readline):
                if tok.type in (tokenize.ENCODING, tokenize.INDENT, tokenize.DEDENT, tokenize.ENDMARKER):
                    continue
                if tok.type in (tokenize.NL, tokenize.COMMENT) and start is None:
                    if tok.type == tokenize.COMMENT:
                        spans.append((tok.start[0], tok.start[0]))
                    continue
                if start is None:
                    start = tok.start[0]
                if tok.type == tokenize.NEWLINE:
                    spans.append((start, tok.end[0]))
                    start = None
            if start is not None:
                spans.append((start, len(lines)))
            # Lines no token covers (a string's inner lines are covered by the
            # string's statement): kept alone, so nothing is missed.
            for a, b in spans:
                done.update(range(a, b + 1))
            spans += [(i, i) for i in range(1, len(lines) + 1) if i not in done and lines[i - 1].strip()]
        except (tokenize.TokenError, IndentationError, SyntaxError):
            spans = []
    if not spans:
        i = 0
        while i < len(lines):
            j = i
            while lines[j].endswith("\\") and j + 1 < len(lines):
                j += 1
            spans.append((i + 1, j + 1))
            i = j + 1
    return [(a, "\n".join(l.strip() for l in lines[a - 1:b])) for a, b in sorted(set(spans))]


def name_tokens(names):
    """A pattern for the file names NAMES (basenames), as words."""
    if not names:
        return None
    return re.compile(r"(?<![\w.-])(?:" + "|".join(re.escape(n) for n in sorted(names, key=len, reverse=True)) + r")(?![\w-])")


def inventory(repo, r):
    """The tracked files at R (but .lean files) that can lead to Lean: each
    holding a trigger word, or the name of one that does (to a fixed
    point), whatever its suffix. Returns their basenames' pattern."""
    tree = repo.tree(r)
    ent = [(p, o) for p, (mode, o) in tree.items() if not p.endswith(".lean") and mode != "160000"]
    return inventory_of(dict(zip([p for p, _ in ent], repo.blobs([o for _, o in ent]))))


def inventory_of(texts):
    """inventory's pattern for TEXTS ({path: text})."""
    inv = {p for p, t in texts.items() if TRIGGER.search(t)}
    while True:
        rx = name_tokens({posixpath.basename(p) for p in inv})
        more = {p for p, t in texts.items() if p not in inv and rx is not None and rx.search(t)}
        if not more:
            return rx
        inv |= more


def area_bodies(t, check_body=None):
    """[(areas, first line, last line)] of each `if area A [|| area B]; then`
    block of tests/run.sh's text T (1-based, the if and fi lines
    included). The text before the if line must be a complete command
    list for bash (so the if starts a command: not a here-document's or a
    string's text). Its end is the first line starting `fi` after which
    the body alone is a complete command list (bash -n, with no warning):
    where bash closes that if, whatever the indentation. A block that
    fails either test is not found (its lines then count for every
    area)."""
    check_body = check_body or bash_complete
    lines = t.split("\n")
    out = []
    for m in AREA_IF.finditer(t):
        a = t.count("\n", 0, m.start())
        names = set(re.findall(r"area ([a-z-]+)", m.group(1)))
        if not check_body("\n".join(lines[:a])):
            continue  # the if is not where a command starts (a here-document's text, say): not a block
        for b in range(a + 1, len(lines)):
            if re.match(r"[ \t]*fi(?:[ \t]*(?:#.*)?)?\Z", lines[b]) and check_body("\n".join(lines[a + 1:b])):
                out.append((names, a + 1, b + 1))
                break
    return out


def bash_complete(body):
    """Whether BODY is a complete command list for bash: bash -n accepts it
    with no diagnostic (an unterminated here-document is only a warning)."""
    r = subprocess.run(["bash", "-n"], input=("{\n:\n" + body + "\n}\n").encode(), stdout=subprocess.DEVNULL,
                       stderr=subprocess.PIPE)
    return r.returncode == 0 and not r.stderr


def runsh_for(t, area, bodies):
    """tests/run.sh's text as AREA reaches it: every other area's blocks
    blank (line numbers kept). A block runs only when one of its areas is
    selected."""
    lines = t.split("\n")
    for names, a, b in bodies:
        if area not in names:
            for i in range(a - 1, b):
                lines[i] = ""
    return "\n".join(lines)


def auto_roots(repo, graph, area, trace=None):
    """For AREA's `closure_auto`: (roots, files). The roots are every
    executable's root, and the imports of the .lean files under tests/ and
    scripts/; then, from tests/run.sh as AREA reaches it (runsh_for), every
    trigger line (TRIGGER or an inventory name) of every file reached is
    looked up in tests/area-lines.json (at the same revision) and its edges
    applied, script: edges followed. An unlisted trigger line, an `all`
    edge, or an edge naming what the revision lacks: every module. The
    files are the lean: edges' files. TRACE, a dict, gets the unlisted
    lines ("unlisted": [(rev, path, line, text)])."""
    roots, named = set(), set()
    mods = set(graph.files)
    unlisted = [] if trace is None else trace.setdefault("unlisted", [])
    for r, lf, here in zip(graph.revs, graph.lake, graph.mods_at):
        tree = repo.tree(r)
        targets = target_roots(lf)
        globbed = {target_name(t.get("name")) for t in targets_of(lf, "lean_lib") if "globs" in t}
        defaults = lf.get("defaultTargets") if lf is not None else None
        if isinstance(defaults, list) and all(isinstance(d, str) for d in defaults):
            bare = set()
            for d in map(target_name, defaults):
                if d in globbed or (d not in targets and d not in here):
                    bare = set(mods)
                    break
                bare.update(targets.get(d, [d]))
        else:
            bare = set(mods)  # Lake's defaults when the list is absent: not followed here
        for t in targets_of(lf, "lean_exe"):
            roots.update(targets.get(target_name(t.get("name")), mods))
        if lf is None:
            roots |= mods
        lean = [(p, o) for p, (mode, o) in tree.items() if p.endswith(".lean") and p.startswith(("tests/", "scripts/"))]
        for t in repo.blobs([o for _, o in lean]):
            imps = imports_of(t)
            roots |= mods if imps is None else set(imps)
        if r not in graph.reviewed:
            ls = repo.show(r, LINES)
            rt = repo.show(r, RUNSH)
            graph.reviewed[r] = None if ls is None or tree.get(LINES, ("",))[0] == "120000" else (
                load_lines(ls, f"{LINES} at {r[:12]}"), inventory(repo, r), area_bodies(rt or ""))
        if graph.reviewed[r] is None:
            roots |= mods
            continue
        (listed, digests), names, bodies = graph.reviewed[r]
        queue, seen = [RUNSH], {RUNSH}
        while queue:
            p = queue.pop()
            if p not in tree or tree[p][0] in ("120000", "160000"):
                roots |= mods
                continue
            t = repo.show(r, p) or ""
            if digests.get(p) != digest(t):
                unlisted.append((r, p, 0, "(the file is not the one reviewed: its digest differs)"))
                roots |= mods
            if p == RUNSH:
                t = runsh_for(t, area, bodies)
            mine = listed.get(p, {})
            for n, key in units(p, t):
                es = mine.get(key)  # a listed unit's edges apply whether or not it holds a trigger word now
                if es is None:
                    if TRIGGER.search(key) or (names is not None and names.search(key)):
                        unlisted.append((r, p, n, key))
                        roots |= mods
                    continue
                for e in es:
                    m = EDGE.fullmatch(e)
                    kind, x = m.group(2), m.group(3)
                    if m.group(1) == "all":
                        roots |= mods
                    elif m.group(1) == "default":
                        roots |= bare
                    elif kind == "target":
                        x = target_name(x)
                        roots |= mods if x in globbed or x not in targets else set(targets[x])
                    elif kind == "module":
                        # A bare `lake build M` is M's target first, if one has that name (Lake's
                        # resolution): its roots count too. A module only another revision has: all.
                        x = target_name(x)
                        roots |= {x} if x in here else mods
                        if x in globbed:
                            roots |= mods
                        elif x in targets:
                            roots |= set(targets[x])
                    elif kind == "lean":
                        if x in tree:
                            named.add(x)
                        else:
                            roots |= mods
                    elif kind == "script":
                        if x not in tree:
                            roots |= mods
                        elif x not in seen:
                            seen.add(x)
                            queue.append(x)
    files = set(named)
    if files:
        for r in graph.revs:
            tree = repo.tree(r)
            ent = [tree[f][1] for f in files if f in tree]
            for t in repo.blobs(ent):
                imps = imports_of(t)
                roots |= mods if imps is None else set(imps)
    return roots, files


# --- Inputs ------------------------------------------------------------------

class Side:
    """One side's change, BASE..TIP, with what the rules need of it. EXTRA
    are paths counted as changed by hand (R1) or carried by a rename."""

    def __init__(self, repo, base, tip, graph, areas, extra=()):
        self.repo, self.base, self.tip, self.graph, self.areas = repo, base, tip, graph, list(areas)
        self.extra = set(extra)
        self.files = sorted(set(repo.changed(base, tip)) | self.extra)
        self._links = None
        self.lake_drop = False  # lake_null: lakefile.toml not counted for lakefile_parsed entries (plan only)
        self.parsed = set()  # (kind, name) of the entries the merge's manifest marks lakefile_parsed

    def inputs(self, mans, kind, name):
        """The files of this side that are inputs of NAME under any manifest version of MANS."""
        ents = [m[kind][name] for m in mans if name in m[kind]]
        return [f for f in self.files if any(self.counts(e, kind, name, f) for e in ents)]

    def counts(self, e, kind, name, f):
        rx = e["rx"]
        if self.symlinked(f) or posixpath.basename(f) == ".gitattributes":
            return True  # a link can lead anywhere; attributes change the bytes a checkout holds
        if f == "lakefile.toml" and self.lake_drop and (kind, name) in self.parsed:
            return False  # this side's change reads as BASE's, the merge's as the other tip's (lake_null)
        if kind == "area" and f == RUNSH:
            return True
        ok = any(r.match(f) for r in rx["include"]) or (
            any(r.match(f) for r in rx["paths"]) and not any(r.match(f) for r in rx["exclude"]))
        if not ok:
            return False
        if f.endswith(".lean"):
            if any(e.get(k) for k in CLOSURE_KEYS) and not any(r.match(f) for r in rx["lean_paths"]) \
                    and f not in self.closure(e, name):
                return False
        return True

    def counts_bytes(self, mans, kind, name, f):
        """Whether F would be an input of NAME were lakefile.toml compared by
        its bytes (the exemption aside)."""
        saved, self.lake_drop = self.lake_drop, False
        try:
            return any(self.counts(m[kind][name], kind, name, f) for m in mans if name in m[kind])
        finally:
            self.lake_drop = saved

    def symlinked(self, f):
        """Every path, if the tree has a symbolic link at any
        revision (a link can lead anywhere; the repository has none)."""
        if self._links is None:
            self._links = any(mode == "120000" for r in self.graph.revs for mode, o in self.repo.tree(r).values())
        return self._links

    def closure(self, e, name):
        key = json.dumps([e.get(k) for k in CLOSURE_KEYS] + [name if e.get("closure_auto") else None])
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
                ar, af = auto_roots(self.repo, self.graph, name)
                roots |= ar
                files |= af
            if None in roots:  # a root this cannot read as a name: every module
                roots = set(self.graph.files)
            self.graph.closures[key] = self.graph.closure(roots) | files
        return self.graph.closures[key]


def lake_entry(repo, r):
    """lakefile.toml's tree entry at R: (mode, object); ("dir", its files'
    paths and entries) when a directory has that name (Repo.tree lists
    only files), so that a changed directory compares unequal; or None."""
    t = repo.tree(r)
    if "lakefile.toml" in t:
        return t["lakefile.toml"]
    under = tuple(sorted((p, e) for p, e in t.items() if p.startswith("lakefile.toml/")))
    return ("dir", under) if under else None


def requires(repo, r):
    """(status, value): ("absent", None); ("ok", the [[require]] entries at
    R, lake_canon'd with keys in any order and typed: "2026-12-22" is not
    a date); or ("unreadable", None) when they cannot be compared (no TOML
    reader, not TOML, not UTF-8, a directory, gitlink or link, past the
    parser's or lake_canon's limits)."""
    ent = lake_entry(repo, r)
    if ent is None:
        return ("absent", None)
    if ent[0] not in ("100644", "100755"):
        return ("unreadable", None)  # a directory, gitlink or link: no configuration text
    s = repo.show(r, "lakefile.toml")
    lf = lakefile(s)
    c = None if lf is None else lake_canon(lf.get("require", []), ordered=False)
    return ("unreadable", None) if c is None else ("ok", c)


def requires_differ(rb, rr):
    """Whether two requires() results differ; None when they cannot be
    compared (either unreadable, or comparing nests past the limit)."""
    if "unreadable" in (rb[0], rr[0]):
        return None
    try:
        return rb != rr
    except RecursionError:
        return None


def pins(repo, base, revs):
    """(the pins that differ from BASE at some revision of REVS, whether
    lakefile.toml differs at one and its [[require]] entries cannot be
    compared there, the pin files that are a symbolic link at BASE or one
    of REVS): each takes the full gate (R0; a link's target cannot be
    compared)."""
    out, uncompared = set(), False
    tb = repo.tree(base)
    links = sorted({f for r in [base] + list(revs) for f in PIN_FILES + ("lakefile.toml",)
                    if repo.tree(r).get(f, ("",))[0] == "120000"})
    for r in revs:
        t = repo.tree(r)
        out.update(f for f in PIN_FILES if t.get(f) != tb.get(f))
        le, lb = lake_entry(repo, r), lake_entry(repo, base)
        if le != lb and "120000" not in ((le or ("",))[0], (lb or ("",))[0]):
            # (a link at BASE or R: its pathname is no configuration, and the
            # link reason says so; other revisions are still compared. A
            # requirement past the parser's or the comparison's limits is
            # not comparable: requires_differ)
            d = requires_differ(requires(repo, base), requires(repo, r))
            if d is None:
                # Changed, its requirements not comparable (settled 6: a full
                # gate all the same, said as such, not as a changed pin).
                uncompared = True
            elif d:
                out.add("lakefile.toml ([[require]])")
    return sorted(out), uncompared, links


def lake_canon(lf, ordered=True):
    """lakefile.toml's parse LF in a form whose equality is sufficient for
    "the audited readers see the same configuration" (not necessary: keys
    reordered within a table compare unequal): tables' keys and arrays'
    items in their order, each scalar with its type (TOML's true is not 1,
    nor 1 1.0), and a library's `roots`, when they are all strings, sorted
    (duplicates kept). That is the one order this normalises (readers
    may ignore others, which still compare in order), and the audited
    readers ignore it: Lake's build (LeanLibConfig.isLocalModule is an
    `any` over them, and the build collects the modules through
    getModuleArray, which sorts them by name; one root is the same
    sorted; Lake's builtin `lint` and `shake`, deriving their modules from
    the default targets, do take the order, and no check or area runs
    them),
    scripts/mutation_check.py's lib_roots (prefixes) and the closures here
    (which take target_roots' lists as sets). A float is compared by its
    bits (-0.0 is not 0.0, nor -nan nan, and a nan is itself) and a date
    or time by its ISO text (an offset kept). ORDERED false: a table's
    keys in any order (for the [[require]] entries, as R0 has compared
    them). None when the parse nests past Python's recursion limit."""
    def c(x, path):
        if isinstance(x, dict):
            items = []
            for k, v in x.items():
                if path == ("lean_lib", "[]") and k == "roots" and isinstance(v, list) \
                        and all(isinstance(r, str) for r in v):
                    v = sorted(v)
                items.append((k, c(v, path + (k,))))
            return ("table", items if ordered else sorted(items, key=lambda kv: kv[0]))
        if isinstance(x, list):
            return ("array", [c(v, path + ("[]",)) for v in x])
        if isinstance(x, float):
            return ("float", struct.pack(">d", x).hex())  # the bits: -0.0 is not 0.0, -nan not nan
        if hasattr(x, "isoformat"):
            return (type(x).__name__, x.isoformat())  # an offset is kept, not converted away
        return (type(x).__name__, x)
    try:
        return c(lf, ())
    except RecursionError:  # nested past Python's limit: not comparable here
        return None


def lake_null(repo, lake, b, s, o, e, attrs):
    """Whether side S's change to lakefile.toml (BASE B, the other tip O,
    the merge E; LAKE their parses) is not an input of an entry that reads
    the file only parsed (lakefile_parsed): S's file reads as B's
    (lake_canon), the merge's as O's, and the merge's tree entry (mode and
    bytes) is S's or O's, so a gate or main has run Lake on those very
    bytes. Never when no TOML reader can read the file at one of the four
    (or it is absent there, or not UTF-8), when its mode differs between
    them or is not a regular file's, when one has a lakefile.lean (which
    Lake reads instead), when lake_canon cannot compare it, or
    when a .gitattributes changed anywhere (ATTRS: it decides the bytes a
    checkout holds). This is eligibility only: Side.counts' own rules (a
    symbolic link anywhere: every path counts) come first."""
    if attrs or any(lake.get(r) is None for r in (b, s, o, e)):
        return False
    ents = [repo.tree(r).get("lakefile.toml") for r in (b, s, o, e)]
    if None in ents or len({mode for mode, _ in ents}) != 1 or ents[0][0] not in ("100644", "100755") \
            or ents[3] not in ents[1:3]:
        return False  # absent somewhere, not one regular file's mode, or merge bytes neither tip has
    if any(has_bad_utf8(repo.show(r, "lakefile.toml") or "") for r in (b, s, o, e)):
        return False  # not UTF-8: tomllib.load (the repository's readers) refuses it
    if any(p == "lakefile.lean" or p.startswith("lakefile.lean/") for r in (b, s, o, e) for p in repo.tree(r)):
        return False  # at any of the four, Lake may read that one instead: the TOML is not known to be what it read
    cs, cb, ce, co = (lake_canon(lake[r]) for r in (s, b, e, o))
    try:
        return None not in (cs, cb, ce, co) and cs == cb and ce == co
    except RecursionError:  # comparing nests past the limit too: not comparable
        return False


# --- The commands ------------------------------------------------------------

def kind_of(mans, name):
    for kind in ("check", "area"):
        if any(name in m[kind] for m in mans):
            return kind
    raise PlanError(f"unknown check or area {name!r}")


def all_areas(mans):
    return list(dict.fromkeys(a for man in mans for a in man["area"]))


def cmd_changed(repo, man_path, name, base, head, out=sys.stdout, gate_env=False):
    b, h = repo.rev(base), repo.rev(head)
    mans = manifests(repo, [b, h], man_path)
    kind = kind_of(mans, name)
    if kind == "area" and not gate_env:
        print(f"every input: {name} is an area, and --gate-env is absent, so its inputs are counted as all "
              "(its run's environment, an input this cannot see, is not known to be the gate's)", file=out)
        return 0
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


def cmd_plan(repo, man_path, base, head, main, merge=None, out=sys.stdout, gate_env=False):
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
    es = None if man_path else repo.show(e, MANIFEST)
    pm = mans[0] if man_path else (load_manifest(es, f"{MANIFEST} at {e[:12]}") if es is not None else None)
    if not man_path:  # an area counts as listed only if the merge's own manifest has its entry
        known &= set(pm["area"]) if pm is not None else set()
    sh.areas = sm.areas = list(dict.fromkeys(runner + sorted(known)))
    pin, uncompared, links = pins(repo, b, revs[1:])
    full = bool(pin or uncompared or links)
    why = ["pins changed: " + ", ".join(pin)] if pin else []
    why += ["lakefile.toml changed and its [[require]] could not be compared"] if uncompared else []
    why += ["a pin file is a symbolic link: " + ", ".join(links)] if links else []
    lake = dict(zip(revs, g.lake))
    attrs = any(posixpath.basename(f) == ".gitattributes" for f in sh.files + sm.files)
    sh.lake_drop, sm.lake_drop = lake_null(repo, lake, b, h, m, e, attrs), lake_null(repo, lake, b, m, h, e, attrs)
    # lakefile_parsed as the merge's manifest (or the override) says: it is
    # a claim about the scripts the merge runs, which are the relied-on
    # tip's whenever the other side changed none of the entry's inputs.
    sh.parsed = sm.parsed = {(k, n) for k in ("check", "area") for n, ent in (pm or {}).get(k, {}).items()
                             if ent.get("lakefile_parsed")}
    lines = [f"full={'need' if full else 'skip'} ({'; '.join(why) if full else 'no pin changed'})"]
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
            if not gate_env or full or a in unlisted or (sh.inputs(mans, "area", a) and sm.inputs(mans, "area", a))]
    lines.append(f"areas={','.join(need) if need else 'none'}")
    if not gate_env:
        lines.append("every area: --gate-env is absent, so the areas' environment is not known to be the gate's "
                     "(the contract in this script's docstring), and no area is skipped")
    if unlisted:
        lines.append(f"areas without a manifest entry (run): {short(unlisted)}")
    if conflicted is None:
        lines.append("conflicted merge: git's own merge of HEAD and MAIN conflicts, so every path either side "
                     "or the merge changed is a candidate on both sides")
    made = sorted((set() if conflicted is None else conflicted) | (set(repo.changed(m, e)) - dh)
                  | (set(repo.changed(h, e)) - dm))
    if made:
        lines.append(f"made by the merge (candidates on both sides or on the other): {short(made)}")
    for side, other, sd, tip in (("head", "main", sh, h), ("main", "head", sm, m)):
        # Only the comparisons this plan made: the gate's checks and, with
        # --gate-env, the merge's areas; none under R0's full gate.
        applied = [] if full else sorted(
            n for k, n in sd.parsed if (n in CHECKS if k == "check" else gate_env and n in runner)
            and sd.counts_bytes(mans, k, n, "lakefile.toml"))
        if sd.lake_drop and applied and "lakefile.toml" in sd.files and not sd.symlinked("lakefile.toml"):
            what = (f"{side}'s change reads as BASE's" if "lakefile.toml" in repo.changed(b, tip) else
                    f"made a candidate on {side}'s side by R1, {side}'s file is BASE's")
            lines.append(f"lakefile.toml: {what} (a library's roots in any order) and the merge's reads as {other}'s, "
                         f"with bytes a tip has: not counted on {side}'s side for {short(applied)} "
                         "(lakefile_parsed)")
    print("\n".join(lines), file=out)
    return 0


def cmd_refresh(repo, files, out=sys.stdout):
    """refresh-lines FILE...: set each FILE's digest in the working tree's
    tests/area-lines.json to the working-tree file's, after the reviewer has
    checked its listed lines. Prints, per file, its trigger lines that are
    not listed and its listed lines it no longer has (names from the
    working tree's inventory: its tracked and untracked files, as they are
    on disk); exits 1 if there are any, 0 if none. Never run by a gate.

    Concurrency, as guaranteed: runs of refresh-lines are serialised (a
    lock in the git directory), so none loses another's update. A writer
    that does not take that lock (an editor) is not serialised: its save
    is detected and kept, with nothing written and exit 2, if it lands
    before refresh-lines' final check: that the file's bytes, and its
    device, inode, size and modification and change times (observed
    before its first read, after each read, and last through the path,
    which an editor's save renames a new file over), are as first read.
    A save after that check, before the rename, is replaced; so is an
    in-place write of the same size within one tick of the file
    system's timestamps. So edit the file while no refresh-lines runs."""
    top = repo.path
    lp = os.path.join(top, LINES)
    if os.path.islink(lp):
        raise PlanError(f"{LINES} is a symbolic link")
    import fcntl
    lock = os.path.join(top, text(git(top, "rev-parse", "--git-path", "regate-refresh.lock").stdout).strip())
    with open(lock, "a") as lk:
        fcntl.flock(lk, fcntl.LOCK_EX)  # one refresh at a time; released when lk closes
        return refresh_locked(top, lp, files, out)


def refresh_locked(top, lp, files, out):
    with open(lp, "rb") as f:
        before = file_id(os.fstat(f.fileno()))
        raw_bytes = f.read()
        ident = file_id(os.fstat(f.fileno()))
    if before != ident:
        raise PlanError(f"{LINES} changed while refresh-lines read it; nothing written, run it again")
    raw = raw_bytes.decode("utf-8")
    listed, _ = load_lines(raw, LINES)
    d = json.loads(raw)
    names = inventory_of(worktree_texts(top))
    bad = 0
    for f_ in files:
        # The operand's directory resolved in filesystem order (a .. after a
        # link is the link target's parent), its last component kept (a link
        # there is refused), and contained in the physical top level.
        # The operand as given must exist (an intermediate component that is
        # missing or not a directory is refused, not resolved away by ..).
        try:
            os.lstat(f_)
        except OSError:
            raise PlanError(f"{f_}: not a regular file of the working tree")
        fd, fb = os.path.split(f_)
        fp = os.path.join(os.path.realpath(fd or "."), fb)
        rel = os.path.relpath(fp, os.path.realpath(top)).replace(os.sep, "/")
        if fb in ("", ".", "..") or rel == ".." or rel.startswith("../") or os.path.islink(fp) or not os.path.isfile(fp):
            raise PlanError(f"{f_}: not a regular file of the working tree")
        if rel == LINES:  # its digest would be stale once the refresh writes it
            raise PlanError(f"{f_}: the catalog itself ({LINES}) is not a reviewed file; nothing written")
        with open(fp, "rb") as fh:
            t = text(fh.read())
        tt = t
        if rel == RUNSH:  # only the setup and the blocks of closure_auto areas are read
            with open(os.path.join(top, MANIFEST), encoding="utf-8") as fh:
                auto = {a for a, e in load_manifest(fh.read(), MANIFEST)["area"].items() if e.get("closure_auto")}
            lines = t.split("\n")
            for nm, a, b in area_bodies(t):
                if not nm & auto:
                    lines[a - 1:b] = [""] * (b - a + 1)
            tt = "\n".join(lines)
        every = {k for _, k in units(rel, t)}  # what the file has (gone is against this)
        reach = {k for _, k in units(rel, tt)}  # what closure_auto reads of it
        have = {k for k in reach if TRIGGER.search(k) or (names is not None and names.search(k))}
        mine = listed.get(rel, {})
        new = [k for k in sorted(have) if k not in mine]
        gone = [k for k in mine if k not in every]
        quiet = [k for k in mine if k in reach and k not in have]
        bad += len(new) + len(gone)
        grp = {k: v for k, v in d.get(rel, {}).items() if k != "digest"}
        d[rel] = dict({"digest": digest(t)}, **grp)
        print(f"{rel}: digest {d[rel]['digest']}; {len(new)} trigger lines not listed, {len(gone)} listed lines gone",
              file=out)
        for k in new:
            print(f"  not listed: {k!r}", file=out)
        for k in gone:
            print(f"  gone: {k!r}", file=out)
        for k in quiet:
            print(f"  listed, no trigger word now (its edges still apply; review them): {k!r}", file=out)
    fd, tmp = tempfile.mkstemp(prefix=".area-lines-", dir=os.path.dirname(lp))
    try:
        with os.fdopen(fd, "w", encoding="utf-8") as f:
            f.write(json.dumps(d, indent=1) + "\n")
        os.chmod(tmp, os.stat(lp).st_mode & 0o7777)
        with open(lp, "rb") as f:
            same = file_id(os.fstat(f.fileno())) == ident
            same = f.read() == raw_bytes and same and file_id(os.fstat(f.fileno())) == ident
        # The last observation: the file's bytes, and its identity and change times (from before
        # its first read to after this one, then the path's) are as first read. An edit made
        # before it (in place, or an editor's save renaming a new file over it) is kept, and
        # nothing written; one between it and the replace below is not.
        if not same or file_id(os.stat(lp)) != ident:
            raise PlanError(f"{LINES} changed while refresh-lines ran; nothing written, run it again")
        os.replace(tmp, lp)  # the old file stays whole until the new one is complete
    except BaseException as e:
        if os.path.exists(tmp):
            os.unlink(tmp)
        if isinstance(e, OSError):
            raise PlanError(f"{LINES}: not written: {e}")
        raise
    return 1 if bad else 0


def file_id(st):
    """What changes when a file is replaced or written: its device and inode, size, and
    modification and change times (to the file system's timestamp granularity)."""
    return (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns)


def worktree_texts(top):
    """{path: text} of the working tree's files (tracked and untracked, not
    ignored, but .lean files, links and submodules), as they are on disk."""
    # Cached stage records and untracked pathnames read separately: an
    # untracked name may itself hold a tab.
    staged = text(git(top, "ls-files", "-z", "--cached", "-s").stdout)
    others = text(git(top, "ls-files", "-z", "--others", "--exclude-standard").stdout)
    ents = []
    for ent in staged.split("\0"):
        if ent:
            meta, sep, p = ent.partition("\t")
            if not sep or len(meta.split()) != 3:
                raise PlanError(f"git ls-files -s printed a record that is not a stage entry: {ent!r}")
            ents.append((meta.split()[0], p))
    ents += [(None, p) for p in others.split("\0") if p]
    texts = {}
    for mode, p in ents:
        if mode in ("160000", "120000"):
            continue
        fp = os.path.join(top, p)
        if p.endswith(".lean") or p in texts:
            continue
        try:
            st = os.lstat(fp)
        except (FileNotFoundError, NotADirectoryError):
            continue  # deleted in the working tree (or its directory replaced by a file)
        except OSError as e:
            raise PlanError(f"{p}: {e}")
        if not stat.S_ISREG(st.st_mode):
            continue  # a link, a directory (a submodule) or another kind: not a script's text
        try:
            with open(fp, "rb") as f:
                texts[p] = text(f.read())
        except OSError as e:
            raise PlanError(f"{p}: {e}")
    return texts


def short(fs, k=3):
    return ", ".join(fs[:k]) + (f" and {len(fs) - k} more" if len(fs) > k else "")


# --- Self-test ---------------------------------------------------------------

def raises(f):
    try:
        f()
    except PlanError:
        return True
    return False



def reviewed_problems(repo, r):
    """(stale, unnamed) for tests/area-lines.json at R: the files whose
    digest is not their text's, the listed lines that are not a unit of
    their file there, and the Python
    imports listed with no edge that name a module beside their file."""
    tree = repo.tree(r)
    listed, digests = load_lines(repo.show(r, LINES) or "{}", LINES)
    stale, unnamed = [], []
    for p, ls in sorted(listed.items()):
        t = repo.show(r, p) if p in tree else None
        if t is None or digests.get(p) != digest(t):
            stale.append(f"{p}: its digest (run refresh-lines {p} after reviewing its lines)")
        have = set() if t is None else {k for _, k in units(p, t)}
        imps = py_unit_imports(p, t) if t is not None and is_python(p, t) else {}
        for x, es in ls.items():
            if x not in have:
                stale.append(f"{p}: {x!r}")
            if es == ["none"] and x in imps:
                d = posixpath.dirname(p)
                for top in imps[x]:
                    if posixpath.join(d, top + ".py") in tree or posixpath.join(d, top, "__init__.py") in tree:
                        unnamed.append(f"{p}: {x!r} ({posixpath.join(d, top)})")
    return stale, unnamed


def py_unit_imports(p, t):
    """{unit key: the first components of what it imports} for the Python
    file P (text T), from a parse of the whole file (so an import in an
    inline suite, `try: import a`, is its unit's); a file that does not
    parse is read unit by unit (py_imports)."""
    import ast
    us = units(p, t)
    try:
        tree = ast.parse(t)
    except (SyntaxError, ValueError):
        return {k: py_imports(k) for _, k in us}
    spans = [(a, a + k.count("\n"), k) for a, k in us]
    out = {}
    for n in ast.walk(tree):
        if isinstance(n, (ast.Import, ast.ImportFrom)):
            names = ([a.name.split(".")[0] for a in n.names] if isinstance(n, ast.Import)
                     else [n.module.split(".")[0]] if n.module else [a.name for a in n.names])
            for a, b, k in spans:
                if a <= n.lineno <= b:
                    out.setdefault(k, []).extend(names)
    return out


def py_imports(x):
    """The first components of the modules a Python import statement X
    imports, relative ones (`from . import a`, `from .b import c`) by the
    name they take beside the file; [] if X is not an import statement."""
    import ast
    try:
        nodes = ast.parse(x).body
    except (SyntaxError, ValueError):
        return []
    out = []
    for n in (x for nd in nodes for x in ast.walk(nd)):
        if isinstance(n, ast.Import):
            out += [a.name.split(".")[0] for a in n.names]
        elif isinstance(n, ast.ImportFrom):
            out += [n.module.split(".")[0]] if n.module else [a.name for a in n.names]
    return out


def check_reviewed(repo, r, check, label):
    check(f"{LINES} ({label}): present, a regular file", repo.tree(r).get(LINES, ("",))[0] in ("100644", "100755"))
    stale, unnamed = reviewed_problems(repo, r)
    check(f"{LINES} ({label}): every listed line is a unit of its file, and every listed file's digest is its text's" + (": stale " + "; ".join(stale[:8]) if stale else ""),
          not stale)
    check(f"{LINES} ({label}): a Python import listed with no edge names no module beside its file"
          + (": " + "; ".join(unnamed[:8]) if unnamed else ""), not unnamed)
    man = load_manifest(repo.show(r, MANIFEST) or "", MANIFEST)
    gr = Graph(repo, [r])
    counts, narrow = [], []
    for a in sorted(a for a, e in man["area"].items() if e.get("closure_auto")):
        tr = {}
        roots, _ = auto_roots(repo, gr, a, tr)
        n = len(tr.get("unlisted", []))
        counts.append(f"{a} {n}")
        if n and not roots >= set(gr.files):
            narrow.append(a)
    check(f"{LINES} ({label}): unlisted trigger lines (or files whose digest differs) per closure_auto area, and each "
          "area with one takes every module: " + ", ".join(counts) + (f"; not widened: {narrow}" if narrow else ""), not narrow)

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
        tomlsubset = load_tomlsubset()
        sub = tomlsubset.loads(mtext)
        # A stale __pycache__ file (compiled from other source of the same
        # size and modification second) is not what load_tomlsubset runs;
        # the control, a plain import, runs it.
        import importlib
        import py_compile
        with tempfile.TemporaryDirectory() as td:
            tdir = os.path.join(td, "scripts", "tracker")
            os.makedirs(tdir)
            src = os.path.join(tdir, "tomlsubset.py")
            with open(src, "w") as f:
                f.write("X = 2\n")
            py_compile.compile(src, cfile=importlib.util.cache_from_source(src), doraise=True)
            st = os.stat(src)
            with open(src, "w") as f:
                f.write("X = 1\n")
            os.utime(src, ns=(st.st_atime_ns, st.st_mtime_ns))
            saved_root, saved_mods = ROOT, {k: sys.modules.pop(k) for k in ("_regate_tomlsubset", "tomlsubset") if k in sys.modules}
            globals()["ROOT"] = td
            sys.path.insert(0, tdir)
            try:
                fresh = load_tomlsubset().X
                importlib.invalidate_caches()
                stale = importlib.import_module("tomlsubset").X
            finally:
                sys.path.pop(0)
                globals()["ROOT"] = saved_root
                for k in ("_regate_tomlsubset", "tomlsubset"):
                    sys.modules.pop(k, None)
                sys.modules.update(saved_mods)
        check("the fallback TOML reader runs its source, not a stale __pycache__ file a plain import runs", (fresh, stale) == (1, 2))
        try:
            import tomllib
        except ImportError:
            tomllib = None
        if tomllib is not None:
            check(f"{MANIFEST} reads the same with tomlsubset as with tomllib (Python 3.8 to 3.10)", tomllib.loads(mtext) == sub)
        else:
            check(f"{MANIFEST} reads with tomlsubset, every check and area there (no tomllib here)",
                  isinstance(sub, dict) and not manifest_errors(load_manifest(mtext, MANIFEST),
                                                                open(os.path.join(ROOT, RUNSH), encoding="utf-8").read()))
    except (PlanError, OSError, ValueError, ImportError) as e:
        check(f"{MANIFEST} loads: {e}", False)
    # tests/area-lines.json against this repository's HEAD: every listed
    # line is a trigger unit of its file there (no stale entry), a Python
    # import listed with no edge names no sibling module, and the count of
    # trigger lines each closure_auto area reaches unlisted (each widens
    # that area to every module).
    try:
        rp = Repo(ROOT)
        hd = rp.rev("HEAD")
        check_reviewed(rp, hd, check, "this repository's HEAD")
        man_now = load_manifest(rp.show(hd, MANIFEST) or "", MANIFEST)
        bench_lp = man_now["area"].get("bench", {}).get("lean_paths", [])
        check("manifest: the scripts area reads the tree raw (its planner self-test), so it has no lakefile_parsed; "
              "every check and every other area has it",
              "scripts" in man_now["area"] and not man_now["area"]["scripts"].get("lakefile_parsed")
              and all(e.get("lakefile_parsed") for k in ("check", "area") for n, e in man_now[k].items() if n != "scripts")
              and set(man_now["check"]) == set(CHECKS))
        srx = man_now["area"].get("scripts", {}).get("rx")
        check("manifest: the scripts area's globs take lakefile.toml (its bytes count there)",
              srx is not None and (any(r.match("lakefile.toml") for r in srx["include"])
              or (any(r.match("lakefile.toml") for r in srx["paths"]) and not any(r.match("lakefile.toml") for r in srx["exclude"]))))
        check("manifest: bench's lean_paths take bench/embench's Lean entries (bench/run.py checks them)",
              any(glob_re(g).match("bench/embench/Probe.lean") for g in bench_lp))
    except (PlanError, OSError) as e:
        check(f"{LINES}: this repository: {e}", False)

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
        gv = re.search(r"(\d+)\.(\d+)", text(git(scratch, "version").stdout))
        gv = (int(gv.group(1)), int(gv.group(2))) if gv else (0, 0)
        if gv < GIT_MIN:  # plan refuses such a git (exit 2); the checks above still ran
            name = (f"the planted repositories (git {gv[0]}.{gv[1]}: their plan cases need "
                    f"{'.'.join(map(str, GIT_MIN))} or later)")
            results.append(name)  # counted in the trailer, as the harness counts the line
            print("SKIP regate_plan: " + name)
        else:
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
bash "$root/tests/tool.sh"
:
:
:
echo driver 2
fi # driver

if area lint; then
echo lint
fi # lint
'''

RUN_LINE = 'bash "$root/tests/tool.sh"'


def reviewed(entries, run=True, files=None):
    """The planted tests/area-lines.json: ENTRIES, and run.sh's RUN_LINE
    unless not RUN, each file with the digest of its text in FILES (or in
    the planted base)."""
    d = {RUNSH: {"script:tests/tool.sh": [RUN_LINE]}, "tests/tool.sh": {}} if run else {}
    for p, grp in entries.items():
        d.setdefault(p, {}).update(grp)
    have = dict({RUNSH: PLANT_RUNSH, "tests/tool.sh": "echo\n"}, **(files or {}))
    for p in d:
        if isinstance(have.get(p), str):
            d[p] = dict({"digest": digest(have[p])}, **d[p])
    return json.dumps(d, indent=1, ensure_ascii=False) + "\n"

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
        "tests/run.sh": PLANT_RUNSH, LINES: reviewed({}), "draft.txt": "def dr := 1\n"}, "base")
    repo = Repo(repo_dir)

    # Round 25: a damaged object (same size, well formed, other bytes) is
    # refused, a blob or a tree; and --repo is resolved by git.
    def damaged(oid, what):
        obj = os.path.join(repo_dir, ".git", "objects", oid[:2], oid[2:])
        os.rename(obj, obj + ".away")
        try:
            with open(obj + ".away", "rb") as fh:
                hdr, _, body = zlib.decompress(fh.read()).partition(b"\0")
            with open(obj, "wb") as fh:
                # a tree's last entry naming another object; a blob's digits changed
                fh.write(zlib.compress(hdr + b"\0" + (body[:-1] + bytes([body[-1] ^ 1]) if what == "tree" else body.replace(b"1", b"2"))))
            try:
                r = Repo(repo_dir)
                r.show(base, "Drv/Core.lean")
                return False
            except PlanError as e:
                return "damaged" in str(e)
        finally:
            if os.path.exists(obj):
                os.remove(obj)
            os.rename(obj + ".away", obj)
    blob = text(g("rev-parse", base + ":Drv/Core.lean").stdout).strip()
    sub = text(g("rev-parse", base + ":Drv").stdout).strip()
    check("objects: a damaged blob (its size, other bytes) is refused", damaged(blob, "blob"))
    check("objects: a damaged tree is refused", damaged(sub, "tree"))
    check("objects: restored, read again", Repo(repo_dir).show(base, "Drv/Core.lean") == "def core := 1\n")
    other = os.path.join(scratch, "other")
    os.makedirs(os.path.join(other, "child"))
    subprocess.run(["git", "init", "-q", other], check=True, env=git_env())
    os.symlink(os.path.join(other, "child"), os.path.join(repo_dir, "lnk"))
    try:
        check("--repo: a .. after a link is the link target's parent (as the filesystem resolves it)",
              Repo(os.path.join(repo_dir, "lnk", "..")).path == os.path.realpath(other))
    finally:
        os.remove(os.path.join(repo_dir, "lnk"))
    blank = repo_dir + " "
    subprocess.run(["git", "init", "-q", blank], check=True, env=git_env())
    check("--repo: a name ending in a blank keeps it", Repo(blank).path == os.path.realpath(blank))

    def branch(name, files, frm=None):
        g("checkout", "-q", "-B", name, frm or base)
        return commit(files, name)

    def plan(h, m, merge=None, manifest=man, b=None):
        buf = Buf()
        cmd_plan(repo, manifest, b or base, h, m, merge=merge, out=buf, gate_env=True)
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
    # closure_auto: run.sh's driver block runs tests/tool.sh (RUN_LINE);
    # each trigger line an area reaches must be listed, with its edges, in
    # tests/area-lines.json.
    h_w = branch("h-w", {"Tool/W.lean": "def w := 2\n"})
    h_tx = branch("h-tx", {"Tool/X.lean": "def x := 2\n"})
    h_solo = branch("h-solo", {"Solo.lean": "def solo := 2\n"})
    h_u = branch("h-u", {"Tool/U.lean": "def u := 2\n"})

    def auto(name, files, entries, run=True):
        """A branch with FILES and tests/area-lines.json listing ENTRIES
        ({path: {edges: [line]}}), with run.sh's RUN_LINE unless not RUN."""
        return branch(name, dict(files, **{LINES: reviewed(entries, run, files)}))

    def at(rv, area="driver"):
        """(every module?, roots, files, the unlisted lines, the files whose digest differs) of AREA's
        closure_auto at RV alone."""
        gr, tr = Graph(repo, [rv]), {}
        roots, files = auto_roots(repo, gr, area, tr)
        un = tr.get("unlisted", [])
        return roots >= set(gr.files), roots, files, [u[3] for u in un if u[2]], [u[1] for u in un if not u[2]]

    def tool(body, edges=None, path="tests/tool.sh"):
        """tests/tool.sh (or PATH) holding BODY, its one line listed with EDGES (None: unlisted)."""
        files = {path: body}
        if path != "tests/tool.sh":
            files["tests/tool.sh"] = f'python3 "$root/{path}"\n'
        ent = {"tests/tool.sh": {f"script:{path}": [f'python3 "$root/{path}"']}} if path != "tests/tool.sh" else {}
        if edges is not None:
            ent.setdefault(path, {})[edges] = [body.rstrip("\n")]
        return files, ent

    m_x = auto("m-x", *tool("lake build Xtra\n", "target:Xtra"))
    pcheck("plan: closure_auto: a listed `lake build Xtra` with edge target:Xtra counts Xtra's roots and nothing more",
           plan(h_tx, m_x)["areas"] == "driver" and plan(h_solo, m_x)["areas"] == "none" and not at(m_x)[0])
    m_xu = auto("m-xu", *tool("lake build Xtra\n"))
    check("plan: closure_auto: the same line unlisted widens the area to every module",
          plan(h_solo, m_xu)["areas"] == wide("driver", "intake,driver") and at(m_xu)[0] and at(m_xu)[3] == ["lake build Xtra"])
    m_xr = auto("m-xr", *tool("lake build Xtra\n", "target:Xtra"), run=False)
    check("plan: closure_auto: run.sh's line naming a script that holds a trigger word, unlisted, widens",
          at(m_xr)[0] and at(m_xr)[3] == [RUN_LINE])
    m_xo = auto("m-xo", {"tests/tool.sh": "lake build Xtra\n"}, {"tests/other.sh": {"target:Xtra": ["lake build Xtra"]}})
    check("plan: closure_auto: a line is listed per file (the same text under another file widens)",
          at(m_xo)[0] and at(m_xo)[3] == ["lake build Xtra"])
    m_x2 = auto("m-x2", {"tests/tool.sh": "lake build  Xtra\n"}, tool("lake build Xtra\n", "target:Xtra")[1])
    check("plan: closure_auto: a listed line is its exact text (an extra blank inside widens)", at(m_x2)[0])
    m_x3 = auto("m-x3", {"tests/tool.sh": "   lake build Xtra   \n"}, tool("lake build Xtra\n", "target:Xtra")[1])
    pcheck("plan: closure_auto: the blanks around a line are not part of it", not at(m_x3)[0])
    m_bare = auto("m-bare", *tool("lake build\n", "default"))
    pcheck("plan: closure_auto: edge default takes the default targets (drv, Alias), not Xtra",
           plan(h_w, m_bare)["areas"] == "driver" and plan(h_tx, m_bare)["areas"] == "none")
    m_mod = auto("m-mod", *tool("lake build +Solo\n", "module:Solo"))
    pcheck("plan: closure_auto: edge module:M counts M's closure",
           plan(h_solo, m_mod)["areas"] == "driver" and plan(h_w, m_mod)["areas"] == "none")
    m_lean = auto("m-lean", *tool("lake env lean --run Tool/U.lean\n", "lean:Tool/U.lean"))
    pcheck("plan: closure_auto: edge lean:P counts the file P and its imports",
           plan(h_u, m_lean)["areas"] == "driver" and plan(h_solo, m_lean)["areas"] == "none"
           and at(m_lean)[2] == {"Tool/U.lean"})
    m_g = auto("m-g", *tool("lake build \u00abAlias\u00bb\n", "target:\u00abAlias\u00bb"))
    pcheck("plan: closure_auto: a guillemet target name in an edge is the name Lake decodes (`\u00abAlias\u00bb` is Alias)",
           plan(h_w, m_g)["areas"] == "driver" and plan(h_tx, m_g)["areas"] == "none")
    m_exe = auto("m-exe", {"lakefile.toml": PLANT_LAKE + '\n[[lean_exe]]\nname = "\u00abRunner\u00bb"\nroot = "Tool.U"\n'}, {})
    pcheck("plan: closure_auto takes the root of an executable whose name is in guillemets (F04)",
           not at(m_exe)[0] and "Tool.U" in at(m_exe)[1])
    m_help = auto("m-help", {"tests/tool.sh": 'bash "$root/bench/helper.sh"\n', "bench/helper.sh": "lake build Xtra\n"},
                  {"tests/tool.sh": {"script:bench/helper.sh": ['bash "$root/bench/helper.sh"']},
                   "bench/helper.sh": {"target:Xtra": ["lake build Xtra"]}})
    pcheck("plan: closure_auto follows an edge script:P into a helper outside tests/, and reads its lines",
           plan(h_tx, m_help)["areas"] == "driver" and plan(h_solo, m_help)["areas"] == "none")
    sib = {"tests/tool.sh": 'python3 "$root/tests/tool.py"\n', "tests/tool.py": "import sib\nsib.go()\n",
           "tests/sib.py": 'import subprocess\nsubprocess.run(["lake", "build", "Xtra"])\n'}
    sib_ent = {"tests/tool.sh": {"script:tests/tool.py": ['python3 "$root/tests/tool.py"']},
               "tests/sib.py": {"none": ["import subprocess"], "target:Xtra": ['subprocess.run(["lake", "build", "Xtra"])']}}
    m_sib = auto("m-sib", sib, dict(sib_ent, **{"tests/tool.py": {"script:tests/sib.py": ["import sib"]}}))
    pcheck("plan: closure_auto follows a sibling Python import only by its listed edge (F11)",
           plan(h_tx, m_sib)["areas"] == "driver" and plan(h_solo, m_sib)["areas"] == "none")
    m_sibn = auto("m-sibn", sib, dict(sib_ent, **{"tests/tool.py": {"none": ["import sib"]}}))
    check("reviewed lines: a Python import listed with no edge that names a module beside its file is reported (F11)",
          reviewed_problems(repo, m_sibn)[1] == ["tests/tool.py: 'import sib' (tests/sib)"]
          and reviewed_problems(repo, m_sib) == ([], []))
    rel = {"tests/tool.sh": 'python3 "$root/tests/pkg/tool.py"\n', "tests/pkg/tool.py": "from . import sib\nfrom .sib import go\n",
           "tests/pkg/sib.py": 'import subprocess\nsubprocess.run(["lake", "build", "Xtra"])\n'}
    m_rel = auto("m-rel", rel, {"tests/tool.sh": {"script:tests/pkg/tool.py": ['python3 "$root/tests/pkg/tool.py"']},
                                "tests/pkg/tool.py": {"none": ["from . import sib", "from .sib import go"]}})
    check("reviewed lines: a relative Python import of a sibling listed with no edge is reported (round 10 F09)",
          reviewed_problems(repo, m_rel)[1] == ["tests/pkg/tool.py: 'from . import sib' (tests/pkg/sib)",
                                                "tests/pkg/tool.py: 'from .sib import go' (tests/pkg/sib)"])
    m_nm = branch("m-nm", {"Tool/New.lean": "def n := 1\n"})
    h_nm = auto("h-nm", *tool("lake build +Tool.New\n", "module:Tool.New"))
    g2 = Graph(repo, [h_nm, m_nm])
    check("plan: closure_auto: a module edge naming a module only another revision has widens (round 10 F03)",
          auto_roots(repo, g2, "driver")[0] >= set(g2.files))
    hd_rs = PLANT_RUNSH.replace("shared=1", "cat <<EOF\nif area lint; then\n$(lake build Xtra)\nfi\nEOF")
    m_hd = auto("m-hd", {RUNSH: hd_rs}, {RUNSH: {"script:tests/tool.sh": [RUN_LINE]}})
    check("area blocks: `if area` inside a here-document is not a block, so its text is not blanked (round 10 F04)",
          not any(n == {"lint"} and a < 12 for n, a, _ in area_bodies(hd_rs)) and at(m_hd, "driver")[3] == ["$(lake build Xtra)"])
    m_sh = auto("m-sh", dict(tool("lake build Solo\n", "module:Solo")[0],
                             **{"lakefile.toml": PLANT_LAKE + '\n[[lean_lib]]\nname = "Solo"\nroots = ["Solo", "Tool.U"]\n'}),
                tool("lake build Solo\n", "module:Solo")[1])
    pcheck("plan: closure_auto: a module edge also counts the roots of a target of that name (a bare `lake build M` "
           "is the target first) (round 13 F01-F03)", not at(m_sh)[0] and {"Solo", "Tool.U"} <= at(m_sh)[1])
    # A listed unit's edges apply even when it no longer holds a trigger word (round 11 F01).
    cal = {"tests/tool.sh": 'bash "$root/tests/help.sh"\n', "tests/help.sh": "lake build Xtra\n"}
    cal_ent = {"tests/tool.sh": {"script:tests/help.sh": ['bash "$root/tests/help.sh"']},
               "tests/help.sh": {"target:Xtra": ["lake build Xtra"]}}
    m_cal = auto("m-cal", cal, cal_ent)
    g("checkout", "-q", "-B", "m-cal2", m_cal)
    m_cal2 = commit({"tests/help.sh": "gcc --version\n"}, "no trigger")
    g("checkout", "-q", "-B", "m-cal3", m_cal)
    m_cal3 = commit({"tests/help.sh": None}, "gone")
    pcheck("plan: closure_auto: a caller whose only trigger is its callee's name keeps the callee's edges", not at(m_cal)[0])
    g("checkout", "-q", "-B", "m-cal4", m_cal)
    write({"tests/help.sh": "gcc --version\n"})
    rrc6, rout6 = cli("refresh-lines", os.path.join(repo_dir, "tests/tool.sh"))
    g("checkout", "-q", "--", ".")
    check("refresh-lines: a listed unit that lost its trigger word is reported as such, not as gone (round 12 F05)",
          rrc6 == 0 and "trigger word now" in " ".join(rout6) and "gone:" not in " ".join(rout6))
    check("plan: closure_auto: the callee losing its last trigger word still widens (its digest), and so does its deletion "
          "(a script edge to a missing file) (round 11 F01)",
          at(m_cal2)[0] and at(m_cal2)[4] == ["tests/help.sh"] and at(m_cal3)[0])
    m_ifi = auto("m-ifi", {"tests/tool.sh": 'python3 "$root/tests/tool.py"\n', "tests/tool.py": "if on: import sib\n",
                           "tests/sib.py": "x = 1\n"},
                 {"tests/tool.sh": {"script:tests/tool.py": ['python3 "$root/tests/tool.py"']},
                  "tests/tool.py": {"none": ["if on: import sib"]}})
    check("reviewed lines: an import inside an inline conditional, listed with no edge, is reported (round 11 F07)",
          reviewed_problems(repo, m_ifi)[1] == ["tests/tool.py: 'if on: import sib' (tests/sib)"])
    m_try = auto("m-try", {"tests/tool.sh": 'python3 "$root/tests/tool.py"\n',
                           "tests/tool.py": "try: import sib\nexcept ImportError: pass\n", "tests/sib.py": "x = 1\n"},
                 {"tests/tool.sh": {"script:tests/tool.py": ['python3 "$root/tests/tool.py"']},
                  "tests/tool.py": {"none": ["try: import sib"]}})
    check("reviewed lines: an import in an inline suite (`try: import sib`), listed with no edge, is reported (round 12 F07)",
          reviewed_problems(repo, m_try)[1] == ["tests/tool.py: 'try: import sib' (tests/sib)"])
    check("trigger words: an environment variable is not one (the gate's fixed environment; settled 20)",
          not TRIGGER.search('al = os.environ.get("ACTIONLINT")') and not TRIGGER.search('spec = os.environ.get("CC_UNDER_TEST")'))
    m_st = auto("m-st", *tool("lake build Xtra\n", "target:Xtra"))
    g("checkout", "-q", "-B", "m-st2", m_st)
    m_st2 = commit({LINES: reviewed(dict(tool("lake build Xtra\n", "target:Xtra")[1],
                                         **{"tests/tool.sh": {"target:Xtra": ["lake build Xtra"], "none": ["lake --version"]}}),
                                    files={"tests/tool.sh": "lake build Xtra\n"})}, "stale")
    check("reviewed lines: a listed line its file no longer has is reported (a stale entry)",
          reviewed_problems(repo, m_st) == ([], []) and reviewed_problems(repo, m_st2)[0] == ["tests/tool.sh: 'lake --version'"])
    # Digests: an edit to a line with no trigger word widens until refresh-lines (ruling (i)).
    wk = 'work=$(mktemp -d)\nlean --run "$work/Xtra.lean"\n'
    m_dg = auto("m-dg", *tool(wk, "none")[:1], {"tests/tool.sh": {"none": ['lean --run "$work/Xtra.lean"']}})
    g("checkout", "-q", "-B", "m-dg2", m_dg)
    m_dg2 = commit({"tests/tool.sh": wk.replace("work=$(mktemp -d)", "work=$(mktemp -d); work=$root/Tool")}, "rebind")
    rrc, rout = cli("refresh-lines", os.path.join(repo_dir, "tests/tool.sh"))
    lj = json.loads(open(os.path.join(repo_dir, LINES), encoding="utf-8").read())
    m_dg3 = commit({}, "refreshed")
    pcheck("plan: closure_auto: a reviewed file as reviewed keeps its closure", not at(m_dg)[0])
    check("plan: closure_auto: an edit to a line without a trigger word (`work=$root/Tool`) widens; the stale digest is "
          "reported", at(m_dg2)[0] and at(m_dg2)[3] == [] and at(m_dg2)[4] == ["tests/tool.sh"]
          and reviewed_problems(repo, m_dg2)[0] == ["tests/tool.sh: its digest (run refresh-lines tests/tool.sh after reviewing its lines)"])
    pcheck("refresh-lines: sets the file's digest in the working tree (exit 0, nothing unlisted); then the area is precise again",
           rrc == 0 and lj["tests/tool.sh"]["digest"] == digest(wk.replace("work=$(mktemp -d)", "work=$(mktemp -d); work=$root/Tool"))
           and not at(m_dg3)[0] and reviewed_problems(repo, m_dg3) == ([], []))
    g("checkout", "-q", "-B", "m-dg4", m_dg3)
    write({"tests/tool.sh": "lake build Xtra\n"})
    rrc4, rout4 = cli("refresh-lines", os.path.join(repo_dir, "tests/tool.sh"))
    g("checkout", "-q", "--", ".")
    check("refresh-lines: a trigger line not listed and a listed line gone are printed, exit 1",
          rrc4 == 1 and "listed:" in " ".join(rout4) and "gone:" in " ".join(rout4))
    # Round 27: an operand spelled through a link to the checkout is its
    # file; a .. after a link is the link target's parent (as the
    # filesystem resolves it), so it names that file, not the top level's.
    os.symlink(repo_dir, os.path.join(scratch, "alias"))
    os.makedirs(os.path.join(repo_dir, "tests", "deep", "inner"))
    os.symlink(os.path.join(repo_dir, "tests", "deep", "inner"), os.path.join(repo_dir, "jump"))
    try:
        # Edited first, so that the refresh must publish a new digest, under
        # the physical repository-relative name (round 32 P3 5).
        tool_al = open(os.path.join(repo_dir, "tests", "tool.sh"), encoding="utf-8").read() + "echo aliased\n"
        with open(os.path.join(repo_dir, "tests", "tool.sh"), "w", encoding="utf-8") as fh:
            fh.write(tool_al)
        ok_alias = not raises(lambda: cmd_refresh(repo, [os.path.join(scratch, "alias", "tests", "tool.sh")], out=Buf()))
        lja = json.loads(open(os.path.join(repo_dir, LINES), encoding="utf-8").read())
        ok_alias = ok_alias and lja["tests/tool.sh"]["digest"] == digest(tool_al) and not any("alias" in k for k in lja)
        g("checkout", "-q", "--", ".")
        # jump/../tool.sh is tests/deep/tool.sh, which does not exist: refused
        # (a lexical reading would take the top level's, also absent; so
        # plant one there to tell the two apart).
        with open(os.path.join(repo_dir, "tool.sh"), "w") as fh:
            fh.write("echo\n")
        bad_jump = raises(lambda: cmd_refresh(repo, [os.path.join(repo_dir, "jump", "..", "tool.sh")], out=Buf()))
    finally:
        os.remove(os.path.join(scratch, "alias"))
        os.remove(os.path.join(repo_dir, "jump"))
        if os.path.exists(os.path.join(repo_dir, "tool.sh")):
            os.remove(os.path.join(repo_dir, "tool.sh"))
        shutil.rmtree(os.path.join(repo_dir, "tests", "deep"))
        g("checkout", "-q", "--", ".")
    check("refresh-lines: an operand through a link to the checkout is its file (its new digest published under its own name)", ok_alias)
    lj_cat = open(os.path.join(repo_dir, LINES), "rb").read()
    check("refresh-lines: the catalog itself as an operand (also after a reviewed file) is refused, and nothing written",
          raises(lambda: cmd_refresh(repo, [os.path.join(repo_dir, "tests", "tool.sh"), os.path.join(repo_dir, LINES)], out=Buf()))
          and open(os.path.join(repo_dir, LINES), "rb").read() == lj_cat)
    check("refresh-lines: a .. after a link is resolved in filesystem order (not the top level's file)", bad_jump)
    # Its positive case (round 28 P3 1): a link to tests/inner, so that
    # jump/../tool.sh is tests/tool.sh, edited; a different tool.sh at the
    # top level. The refresh succeeds and sets tests/tool.sh's digest only.
    os.makedirs(os.path.join(repo_dir, "tests", "inner"))
    os.symlink(os.path.join(repo_dir, "tests", "inner"), os.path.join(repo_dir, "jump"))
    try:
        with open(os.path.join(repo_dir, "tool.sh"), "w") as fh:
            fh.write("echo top\n")
        tool_now = open(os.path.join(repo_dir, "tests", "tool.sh"), encoding="utf-8").read() + "echo edited\n"
        with open(os.path.join(repo_dir, "tests", "tool.sh"), "w", encoding="utf-8") as fh:
            fh.write(tool_now)
        jrc, _ = cli("refresh-lines", os.path.join(repo_dir, "jump", "..", "tool.sh"))
        ljj = json.loads(open(os.path.join(repo_dir, LINES), encoding="utf-8").read())
        good_jump = jrc == 0 and ljj["tests/tool.sh"]["digest"] == digest(tool_now) and "tool.sh" not in ljj and "jump/../tool.sh" not in ljj
    finally:
        os.remove(os.path.join(repo_dir, "jump"))
        os.remove(os.path.join(repo_dir, "tool.sh"))
        shutil.rmtree(os.path.join(repo_dir, "tests", "inner"))
        g("checkout", "-q", "--", ".")
    check("refresh-lines: a .. after a link to a directory in the checkout names the file there, and refreshes that file's digest only",
          good_jump)
    # Round 28: an operand whose intermediate component is a regular file,
    # or a directory that does not exist, is refused (not taken as the file
    # its .. would lexically name).
    check("refresh-lines: an intermediate component that is a file, or is missing, is refused",
          raises(lambda: cmd_refresh(repo, [os.path.join(repo_dir, "tests", "tool.sh", "..", "tool.sh")], out=Buf()))
          and raises(lambda: cmd_refresh(repo, [os.path.join(repo_dir, "tests", "gone", "..", "tool.sh")], out=Buf())))
    g("checkout", "-q", "--", ".")
    # The inventory is the working tree's: a new untracked helper's name makes its caller's line a trigger line (F02).
    g("checkout", "-q", "-B", "m-dg5", m_dg3)
    write({"tests/tool.sh": wk.replace("work=$(mktemp -d)", "work=$(mktemp -d); work=$root/Tool") + "./plain-tool\n",
           "tests/plain-tool": "lake build Xtra\n"})
    rrc5, rout5 = cli("refresh-lines", os.path.join(repo_dir, "tests/tool.sh"))
    lj_before = open(os.path.join(repo_dir, LINES), "rb").read()
    saved_replace = os.replace

    def failing_replace(a, b):
        raise OSError("injected")
    os.replace = failing_replace
    try:
        failed = raises(lambda: cmd_refresh(repo, [os.path.join(repo_dir, "tests/tool.sh")], out=Buf()))
    finally:
        os.replace = saved_replace
    survived = open(os.path.join(repo_dir, LINES), "rb").read() == lj_before
    leftovers = [f for f in os.listdir(os.path.join(repo_dir, "tests")) if f.startswith(".area-lines-")]
    g("checkout", "-q", "--", ".")
    g("clean", "-q", "-f", "--", "tests")
    # Round 12: a read error in the inventory stops the refresh (F04); a unit that lost its trigger word is
    # reported apart, not as gone (F05); a hand edit made while it ran is kept, and nothing written (F06).
    # An untracked name holding a tab (one leading too) is read whole, not
    # split as a stage record (round 31 P3 3).
    for tn in ("tests/new\thelper.sh", "\tlead.sh"):
        with open(os.path.join(repo_dir, tn), "w") as f:
            f.write("lake build\n")
    try:
        wt = worktree_texts(repo_dir)
        check("refresh: an untracked name holding a tab is read as itself", "tests/new\thelper.sh" in wt and "\tlead.sh" in wt
              and "helper.sh" not in wt)
    finally:
        os.remove(os.path.join(repo_dir, "tests/new\thelper.sh"))
        os.remove(os.path.join(repo_dir, "\tlead.sh"))
    saved_lstat = os.lstat

    def denied(fp, *a, **k):
        if fp.endswith("tool.sh"):
            raise PermissionError(13, "denied", fp)
        return saved_lstat(fp, *a, **k)
    os.lstat = denied
    try:
        f04 = raises(lambda: worktree_texts(repo_dir))
    finally:
        os.lstat = saved_lstat
    lp_ = os.path.join(repo_dir, LINES)
    saved_inv = globals()["inventory_of"]

    def editing(texts):
        with open(lp_, "a", encoding="utf-8") as f:
            f.write(" ")
        return saved_inv(texts)
    globals()["inventory_of"] = editing
    try:
        f06 = raises(lambda: cmd_refresh(repo, [os.path.join(repo_dir, "tests/tool.sh")], out=Buf()))
    finally:
        globals()["inventory_of"] = saved_inv
    f06 = f06 and open(lp_, encoding="utf-8").read().endswith(" ")
    g("checkout", "-q", "--", LINES)
    # Round 14 F03: an editor's save (a new file renamed over it) during the last read is kept too.
    saved_fstat = os.fstat
    calls = []

    def saving(how):
        calls.clear()
        saved_stat = os.stat
        orig = open(lp_, "rb").read()

        def edit():
            if how == "rename":  # a new file renamed over it
                with open(lp_ + ".ed", "w", encoding="utf-8") as f:
                    f.write(open(lp_, encoding="utf-8").read() + " ")
                os.rename(lp_ + ".ed", lp_)
            else:  # in place, the same inode and size, its mtime put back: only its ctime shows it
                time.sleep(0.05)  # past the file system's coarse timestamp tick since its last change
                st = saved_stat(lp_)
                with open(lp_, "r+b") as f:
                    b = f.read()
                    f.seek(0)
                    f.write(b[:-1] + (b"\t" if b[-1:] != b"\t" else b" "))
                os.utime(lp_, ns=(st.st_atime_ns, st.st_mtime_ns))

        def hook(fd):
            calls.append(fd)
            if len(calls) == 4 and how != "rename":  # after the last read, before its descriptor's snapshot
                edit()
            return saved_fstat(fd)

        def path_hook(fp, *a, **k):
            if (len(calls) == 4 and how == "rename" and "renamed" not in calls
                    and os.path.realpath(fp) == os.path.realpath(lp_)):
                calls.append("renamed")  # after the descriptor's last snapshot, before the path's
                edit()
            return saved_stat(fp, *a, **k)
        os.fstat, os.stat = hook, path_hook
        try:
            ok = raises(lambda: cmd_refresh(repo, [os.path.join(repo_dir, "tests/tool.sh")], out=Buf()))
        finally:
            os.fstat, os.stat = saved_fstat, saved_stat
        kept = open(lp_, "rb").read()
        ok = ok and len([c for c in calls if c != "renamed"]) == 4 and kept != orig and (
            "renamed" in calls if how == "rename" else len(kept) == len(orig))
        g("checkout", "-q", "--", LINES)
        return ok
    f03 = saving("rename")
    f03b = saving("in place")
    check("refresh-lines: an editor's save after its last read, a new file renamed over it (round 14 F03), is "
          "kept and nothing is written", f03)
    check("refresh-lines: an editor's save after its last read, written in place (round 15 F01; same size and "
          "mtime, so only its ctime shows it), is kept and nothing is written", f03b)
    check("refresh-lines: a working-tree file it cannot read stops it (round 12 F04); an edit made while it ran is "
          "kept and nothing is written (round 12 F06)", f04 and f06)
    check("refresh-lines: an untracked helper in the working tree counts in the inventory (round 11 F02)",
          rrc5 == 1 and "'./plain-tool'" in " ".join(rout5))
    check("refresh-lines: a failed write leaves tests/area-lines.json as it was, and no scratch file (round 11 F04)",
          failed and survived and not leftovers)
    for k, (label, ed) in enumerate((("all", "all"), ("a target the revision lacks", "target:Nope"),
                                     ("a module the revision lacks", "module:No.Such"),
                                     ("a .lean file the revision lacks", "lean:No/Such.lean"),
                                     ("a script the revision lacks", "script:tests/nope.sh"))):
        check(f"plan: closure_auto: an edge {label} widens", at(auto(f"m-edge{k}", *tool("lake build Xtra\n", ed)))[0])
    m_nol = branch("m-nol", {"tests/tool.sh": "lake build Xtra\n", LINES: None})
    check(f"plan: closure_auto: no {LINES} at the revision widens", at(m_nol)[0] and plan(h_solo, m_nol)["areas"] == wide("driver", "intake,driver"))
    # tests/run.sh's blocks: another area's block is blank for this one.
    m_ib = auto("m-ib", {RUNSH: PLANT_RUNSH.replace("echo intake 1", "lake build Xtra")}, {})
    pcheck("plan: closure_auto: an unlisted line in another area's block does not widen this one",
           not at(m_ib)[0] and at(m_ib, "intake")[0])
    m_sb = auto("m-sb", {RUNSH: PLANT_RUNSH.replace("if area lint; then\necho lint\n", "if area lint || area driver; then\nlake build Xtra\n")}, {})
    m_su = auto("m-su", {RUNSH: PLANT_RUNSH.replace("shared=1", "lake build Xtra")}, {})
    check("plan: closure_auto: an unlisted line in a block shared with the area, or in the setup, widens",
          at(m_sb)[0] and at(m_su)[0])
    m_uc = auto("m-uc", {RUNSH: PLANT_RUNSH.replace("if area intake; then\necho intake 1", "if area intake; then\nlake build Xtra\nif true; then")}, {})
    check("plan: closure_auto: a block bash does not close is not a block (its lines count for every area)",
          at(m_uc)[0] and at(m_uc)[3] == ["lake build Xtra"])
    check("area blocks: an inner if's fi does not end the block; an indented fi does; names joined by ||; an unclosed block is none",
          area_bodies("if area a; then\nif x; then\n:\nfi\nlake build\nfi # a\n") == [({"a"}, 1, 6)]
          and area_bodies("if area a || area b; then\n  :\n  fi\n") == [({"a", "b"}, 1, 3)]
          and area_bodies("if area a; then\n:\n") == [])
    # Each form below widens while unlisted: the forms the scanner this
    # replaced read wrongly (round 9: F02, F03, F05-F10, F12-F14, F17, F18).
    forms = {
        "F02 a descriptor redirection before the target": ("lake build 2>&1 Xtra\n", "lake build 2>&1 Xtra"),
        "F03 a non-ASCII string before a Python vector": ('label = "\u00e9\u00e9"; subprocess.run(["lake", "build", "Xtra"])\n', None),
        "F05 a Python `lake env lean` of a source": ('subprocess.run(["lake", "env", "lean", "source"])\n', None),
        "F06 LEAN_PATH assigned before lake": ('LEAN_PATH="$root/foo" lake env lean Tool/X.lean\n', None),
        "F07 lean as a variable's value": ('runner=lean\n"$runner" "$file"\n', "runner=lean"),
        "F08 lean as a Python executable": ('lean = shutil.which("lean"); subprocess.run([lean, source])\n', None),
        "F09 a Python argv completed later": ('cmd = ["lake", "build"]\ncmd.append("Xtra")\nsubprocess.run(cmd)\n', 'cmd = ["lake", "build"]'),
        "F10 a formatted import": ('printf "import Foo%s\\n" "$suffix" > main.lean\n', None),
        "F13 a glob before the suffix": ('for f in bench/*-helper.sh; do bash "$f"; done\n', None),
        "F13 an expansion before the suffix": ('bash "$root/bench/${tool}-helper.sh"\n', None),
        "F14 a variable script name": ('bash "$root/tests/$tool.py"\n', None),
        "F17 a scratch variable reassigned": ('work=$(mktemp -d); work=$root/Tool\nlean --run "$work/Xtra.lean"\n', 'lean --run "$work/Xtra.lean"'),
        "F18 a path with an expansion inside": ('lean --run "$root/Tool/${sub}/Xtra.lean"\n', None),
    }
    missed = []
    for k, (label, (body, line)) in enumerate(forms.items()):
        py = "Python" in label
        files, ent = tool(body, path="tests/tool.py" if py else "tests/tool.sh")
        w, _, _, un, _ = at(auto(f"m-form{k}", files, ent))
        if not w or (line or body.rstrip("\n")) not in un:
            missed.append(label)
    m_pre = auto("m-pre", {"tests/tool.sh": 'bash "$root/bench/prepare"\n', "bench/prepare": "#!/bin/sh\nlake build Xtra\n"}, {})
    if not (at(m_pre)[0] and 'bash "$root/bench/prepare"' in at(m_pre)[3]):
        missed.append("F12 a helper without a suffix")
    check("plan: closure_auto: each form the old scanner misread widens while unlisted (" + "; ".join(forms) +
          "; F12 a helper without a suffix)" + (f": not {missed}" if missed else ""), not missed)
    # F15, F16: a scripts/ tool reached from a block is followed like any other.
    tl = {RUNSH: PLANT_RUNSH.replace("echo driver 2", 'python3 "$root/scripts/t.py"'),
          "scripts/t.py": 'import subprocess\nsubprocess.run(["lake", "build", "Xtra"])\n'}
    m_tl = auto("m-tl", tl, {})
    m_tl2 = auto("m-tl2", tl, {RUNSH: {"script:scripts/t.py": ['python3 "$root/scripts/t.py"']},
                               "scripts/t.py": {"none": ["import subprocess"],
                                                "target:Xtra": ['subprocess.run(["lake", "build", "Xtra"])']}})
    check("plan: closure_auto: a scripts/ tool a block runs widens unless listed (F15, F16)", at(m_tl)[0])
    pcheck("plan: closure_auto: listed, its lines count (F15, F16)", plan(h_tx, m_tl2)["areas"] == "driver"
           and plan(h_solo, m_tl2)["areas"] == "none")
    trig = ["lake_run lake --version", "LAKE_BIN=x", "x.olean", "lean_prefix=1", "import x", "LEAN_PATH=y", 'bash "$d/$t.sh"']
    notrig = ["lean-cc --help", "echo cleanup", "leaner", "my-lake", "bash tests/x.sh"]
    check("trigger words: lake, LAKE, lean, lakefile joined by an underscore count, by a hyphen do not; .olean, import, "
          "LEAN_PATH and an expansion-built script name count",
          all(TRIGGER.search(x) for x in trig) and not any(TRIGGER.search(x) for x in notrig))
    check("units: a shell line with its backslash continuations, stripped; a Python logical line and a comment line",
          units("x.sh", "  a \\\n   b\nc") == [(1, "a \\\nb"), (3, "c")]
          and units("x.py", "f(1,\n   2)\n# c\nx = '''\nlake\n'''") == [(1, "f(1,\n2)"), (3, "# c"), (4, "x = '''\nlake\n'''")])
    check(f"{LINES}: a bad edge, a line listed twice, or a group that is not a list is an error",
          raises(lambda: load_lines('{"a": {"bogus": ["x"]}}', "t")) and raises(lambda: load_lines('{"a": {"none": ["x"], "all": ["x"]}}', "t"))
          and raises(lambda: load_lines('{"a": {"none": "x"}}', "t")) and raises(lambda: load_lines("[]", "t"))
          and raises(lambda: load_lines('{"a": {"digest": "x"}}', "t"))
          and all(raises(lambda e=e: load_lines('{"a": {"%s": ["x"]}}' % e, "t"))
                  for e in ("nonee", "alll", "defaulted", "none none", "none target:T", "all module:M", "target:T target:T"))
          and raises(lambda: load_lines('{"a": {"all": ["x"]}, "a": {"none": ["x"]}}', "t"))
          and raises(lambda: load_lines('{"a": {"all": ["x"], "all": ["y"]}}', "t"))
          and load_lines('{"a": {"digest": "' + "0" * 64 + '", "target:T module:M": ["x"]}}', "t")
          == ({"a": {"x": ["target:T", "module:M"]}}, {"a": "0" * 64}))
    m_thm = branch("m-thm", {"thms.txt": "Spec.Stmt Spec.Stmt.s\nAlias\n", "golden/s.txt": "t\n"})
    m_gold = branch("m-gold", {"golden/s.txt": "t\n"})
    check("plan: a closure list's word naming a target counts that target's roots (deps)",
          step(plan(h_w, m_thm), "deps") == "need" and step(plan(h_w, m_gold), "deps") == wide("skip", "need"))
    m_needs = branch("m-needs", {"lakefile.toml": PLANT_LAKE.replace('root = "Drv.Main"\n', 'root = "Drv.Main"\nneeds = ["+Solo"]\n'),
                                 "tests/x.txt": "1\n"})
    check("plan: a target's `needs` makes every module count", plan(h_solo, m_needs)["areas"] == wide("intake,driver", "intake,driver,lint"))
    m_mlo = branch("m-mlo", {"lakefile.toml": PLANT_LAKE.replace('root = "Drv.Main"\n', 'root = "Drv.Main"\nmoreLinkObjs = ["+Solo:o"]\n'),
                             "tests/x.txt": "1\n"})
    m_plg = branch("m-plg", {"lakefile.toml": PLANT_LAKE.replace('name = "p"\n', 'name = "p"\nplugins = ["+Solo"]\n', 1),
                             "tests/x.txt": "1\n"})
    m_pcl = branch("m-pcl", {"lakefile.toml": PLANT_LAKE.replace('root = "Drv.Main"\n', 'root = "Drv.Main"\nprecompileModules = true\n'),
                             "tests/x.txt": "1\n"})
    check("plan: a target's moreLinkObjs or precompileModules, and the package's plugins, make every module count",
          plan(h_solo, m_mlo)["areas"] == plan(h_solo, m_plg)["areas"] == plan(h_solo, m_pcl)["areas"]
          == wide("intake,driver", "intake,driver,lint"))
    c_ll = branch("c-ll", {"lakefile.lean": "import Lake\n"})
    check("plan: a lakefile.lean throughout (Lake's configuration, unread here) makes every module count",
          plan(branch("h-ll", {"Solo.lean": "def solo := 2\n"}, c_ll), branch("m-ll", {"tests/x.txt": "1\n"}, c_ll),
               b=c_ll)["areas"] == "intake,driver"
          and plan(h_solo, branch("m-ll0", {"tests/x.txt": "1\n"}))["areas"] == wide("none", "intake,driver"))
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
    cmd_plan(repo, None, base, h_mi, m_mi, out=p0, gate_env=True)
    cmd_plan(repo, None, base, h_mi, m_mi, merge=mg, out=p1, gate_env=True)
    check("plan: an area whose entry the merge's manifest drops runs, whatever the tips' manifests say",
          "intake" not in re.search(r"^areas=(.*)$", p0.text, re.M).group(1).split(",")
          and "intake" in re.search(r"^areas=(.*)$", p1.text, re.M).group(1).split(","))
    # pins (R0)
    pin_cases = [("lean-toolchain", {"lean-toolchain": "v2\n"}), ("lake-manifest.json", {"lake-manifest.json": "{ }\n"}),
                 ("a [[require]] rev", {"lakefile.toml": PLANT_LAKE.replace('"aaa" # pin', '"bbb"')}),
                 ("a [[ require ]] header spelt with blanks and a # in a string", {"lakefile.toml": PLANT_LAKE.replace(
                     '[[require]]\nname = "Dep"\nrev = "aaa" # pin', '[[ require ]]\nname = "Dep"\nrev = \'a#b\'')}),
                 ("a [[require]] added", {"lakefile.toml": PLANT_LAKE + '\n[[require]]\nname = "Two"\n'}),
                 ("a lakefile.lean added", {"lakefile.lean": "import Lake\n"})]
    for label, files in pin_cases:
        p = plan(branch("h-pin", files), m_doc)
        check(f"plan: {label} changed on one side: the full gate", steps(p) == ("need",) * 6 + ("intake,driver,lint",))
    c_pl = branch("c-pl", {"tc-real": "v1\n", "lean-toolchain": ("link", "tc-real")})
    p = plan(branch("h-pl", {"README.md": "b\n"}, c_pl), branch("m-pl", {"CHANGES.md": "c\n"}, c_pl), b=c_pl)
    check("plan: a pin file that is the same link throughout: the full gate, said as a link, not as a changed pin (F19)",
          step(p, "full") == "need" and "a pin file is a symbolic link: lean-toolchain" in p["full"]
          and "pins changed" not in p["full"])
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
    # A lakefile.toml that is not TOML (or no TOML reader): the full gate,
    # its reason not a [[require]] change.
    p = plan(branch("h-nt", {"lakefile.toml": PLANT_LAKE + "\n[[[ not toml\n"}), m_code)
    check("plan: an unreadable lakefile.toml change: the full gate, its requirements reported not compared, "
          "not as a changed pin", step(p, "full") == "need" and "its [[require]] could not be compared" in p["full"]
          and "([[require]])" not in p["full"] and "pins changed" not in p["full"])
    # lakefile.toml read parsed (lakefile_parsed, lake_null): a change that
    # reads as BASE's is no input of such an entry when the merge holds a
    # tip's bytes reading as the other tip's.
    check("lake_canon: a library's roots in any order (duplicates kept), other arrays and keys in order, scalars "
          "with their type",
          lake_canon({"lean_lib": [{"name": "L", "roots": ["B", "A"]}]}) == lake_canon({"lean_lib": [{"name": "L", "roots": ["A", "B"]}]})
          and lake_canon({"defaultTargets": ["B", "A"]}) != lake_canon({"defaultTargets": ["A", "B"]})
          and lake_canon({"lean_exe": [{"name": "e", "roots": ["B", "A"]}]}) != lake_canon({"lean_exe": [{"name": "e", "roots": ["A", "B"]}]})
          and lake_canon({"a": 1, "b": 2}) != lake_canon({"b": 2, "a": 1})
          and lake_canon({"x": True}) != lake_canon({"x": 1}) and lake_canon({"x": 1}) != lake_canon({"x": 1.0})
          and lake_canon({"lean_lib": [{"name": "L", "roots": ["A", "A", "B"]}]})
          != lake_canon({"lean_lib": [{"name": "L", "roots": ["A", "B"]}]}))
    import datetime
    tz = datetime.timezone
    check("lake_canon: -0.0 is not 0.0, -nan not nan, a nan is itself, a time's offset is kept, a nesting past "
          "the limit is None; unordered, a table's keys in any order",
          lake_canon({"x": -0.0}) != lake_canon({"x": 0.0}) and lake_canon({"x": float("nan")}) == lake_canon({"x": float("nan")})
          and lake_canon({"x": float("nan")}) != lake_canon({"x": -float("nan")})
          and lake_canon({"a": 1, "b": 2}, ordered=False) == lake_canon({"b": 2, "a": 1}, ordered=False)
          and lake_canon({"t": datetime.datetime(2000, 1, 1, tzinfo=tz.utc)})
          != lake_canon({"t": datetime.datetime(1999, 12, 31, 19, tzinfo=tz(datetime.timedelta(hours=-5)))})
          and lake_canon({"t": datetime.datetime(2000, 1, 1, tzinfo=tz.utc)})
          != lake_canon({"t": datetime.datetime(2000, 1, 1, tzinfo=tz(datetime.timedelta(hours=-5)))})
          and lake_canon(functools.reduce(lambda a, _: {"k": a}, range(5000), {})) is None)

    class StubRepo:  # lake_null's view of four revisions: tree entries and texts
        def __init__(self, ents, texts, lean=()):
            self.ents, self.texts, self.lean = ents, texts, lean

        def tree(self, r):
            return dict({"lakefile.toml": self.ents[r]} if self.ents[r] else {},
                        **({"lakefile.lean": ("100644", "l")} if r in self.lean else {}))

        def show(self, r, p):
            return self.texts[r]
    lk = {r: {"a": 1} for r in "bsoe"}
    reg = {r: ("100644", "o1") for r in "bsoe"}
    txt = {r: "a = 1\n" for r in "bsoe"}
    check("lake_null: the control (one regular file throughout) is eligible; a gitlink, a non-UTF-8 text, or no "
          "parse at one revision is not",
          lake_null(StubRepo(reg, txt), lk, "b", "s", "o", "e", False)
          and not lake_null(StubRepo({r: ("160000", "o1") for r in "bsoe"}, txt), lk, "b", "s", "o", "e", False)
          and not lake_null(StubRepo(reg, dict(txt, e="a = 1 # \udcff\n")), lk, "b", "s", "o", "e", False)
          and not any(lake_null(StubRepo(reg, txt), dict(lk, **{r: None}), "b", "s", "o", "e", False) for r in "bsoe")
          and not any(lake_null(StubRepo(reg, txt, lean=r), lk, "b", "s", "o", "e", False) for r in "bsoe")
          and not lake_null(StubRepo(reg, txt), lk, "b", "s", "o", "e", True)
          and not lake_null(type("DirLean", (StubRepo,), {"tree": lambda self, r: dict(StubRepo.tree(self, r), **{
              "lakefile.lean/README.md": ("100644", "x")})})(reg, txt), lk, "b", "s", "o", "e", False)
          and lake_null(StubRepo({r: ("100755", "o1") for r in "bsoe"}, txt), lk, "b", "s", "o", "e", False))
    def rq(t, ent=None):
        return requires(StubRepo({"r": ent or reg["b"]}, {"r": t}), "r")
    check("requires: a gitlink is not compared (unreadable)", rq("", ("160000", "x"))[0] == "unreadable")

    class Deep:  # an operand whose comparison nests past the limit
        def __eq__(self, other):
            raise RecursionError
        __ne__ = __eq__
    check("requires_differ: a comparison past the recursion limit is not comparable (None), not an error",
          requires_differ(("ok", Deep()), ("ok", Deep())) is None)
    check("lake_null: a comparison of the canonical forms past the recursion limit: not eligible, not an error",
          not lake_null(StubRepo(reg, txt), {r: {"a": Deep()} for r in "bsoe"}, "b", "s", "o", "e", False))
    deep4 = functools.reduce(lambda a, _: {"k": a}, range(5000), {})
    check("lake_null: four parses too deep for lake_canon: not eligible",
          not lake_null(StubRepo(reg, txt), {r: deep4 for r in "bsoe"}, "b", "s", "o", "e", False))
    try:
        import tomllib  # noqa: F401
        have_tl = True
    except ImportError:
        have_tl = False
    if have_tl:  # the parsed comparisons need a TOML reader
        d_str, d_date = rq('[[require]]\nname = "D"\nrev = "2026-12-22"\n'), rq('[[require]]\nname = "D"\nrev = 2026-12-22\n')
        check("requires: a date where the string was is a change (both comparable); the keys of an entry in any "
              "order are not", d_str[0] == d_date[0] == "ok" and requires_differ(d_str, d_date) is True
              and requires_differ(rq('[[require]]\nname = "D"\nrev = "a"\n'), rq('[[require]]\nrev = "a"\nname = "D"\n')) is False)
        deep = "[[require]]\nname = \"D\"\n" + ".".join(["k"] * 997) + " = 1\n"
        big = '[[require]]\nname = "D"\nrev = 0x' + "f" * 5000 + "\n"
        check("requires: a valid requirement too deep to compare, or an integer too long to print, is not comparable "
              "or the same, never an error", requires_differ(rq(deep), rq(deep.replace("= 1", "= 2"))) in (None, True)
              and requires_differ(rq(big), rq(big)) is False)
        saved_digits = sys.get_int_max_str_digits() if hasattr(sys, "get_int_max_str_digits") else None
        if saved_digits is not None:
            sys.set_int_max_str_digits(4300)  # the default, whatever -X int_max_str_digits said
        try:
            check("lakefile: not UTF-8, nested or sized past the parser's limits: unreadable (None), not an error",
                  lakefile("a = 1 # \udcff\n") is None and lakefile("x = " + "[" * 5000 + "]" * 5000) is None
                  and lakefile("x = " + "9" * 5000) is None)
        finally:
            if saved_digits is not None:
                sys.set_int_max_str_digits(saved_digits)
    if have_toml:
        lp = os.path.join(scratch, "m-lp.toml")
        with open(lp, "w", encoding="utf-8") as f:
            f.write(PLANT_MANIFEST.replace('name = "build"\n', 'name = "build"\nlakefile_parsed = true\n')
                    .replace('name = "intake"\n', 'name = "intake"\nlakefile_parsed = true\n'))
        # An earlier library first, as in the repository (Tests is not the first [[lean_lib]] there).
        two = PLANT_LAKE.replace('[[lean_lib]]\nname = "Tests"', '[[lean_lib]]\nname = "Early"\nroots = ["Tool.E"]\n\n'
                                 '[[lean_lib]]\nname = "Tests"').replace('roots = ["T1"]', 'roots = ["T1", "T2"]')
        c_two = branch("c-two", {"lakefile.toml": two})
        h_tl = branch("h-tl", {"Drv/Core.lean": "def core := 3\n"}, c_two)
        spread = two.replace('roots = ["T1", "T2"]', 'roots = [\n  "T1",\n  "T2",\n]')
        m_sp = branch("m-sp", {"lakefile.toml": spread}, c_two)
        m_so = branch("m-so", {"lakefile.toml": two.replace('roots = ["T1", "T2"]', 'roots = [\n  "T2",\n  "T1",\n]')}, c_two)

        def lplan(h, m, merge=None, manifest=lp):
            buf = Buf()
            cmd_plan(repo, manifest, c_two, h, m, merge=merge, out=buf, gate_env=True)
            return buf.text
        pl = lplan(h_tl, m_sp)
        check("plan: main spreads a library's roots one per line, head changes Lean: build and the area skip where "
              "the entry reads lakefile.toml parsed, and the evidence says why",
              "build=skip" in pl and "areas=driver\n" in pl and "lakefile.toml: main's change reads as BASE's" in pl)
        check("plan: the same without lakefile_parsed: build and the area need (the bytes changed)",
              "build=need (both sides" in lplan(h_tl, m_sp, manifest=man) and "areas=intake,driver\n" in lplan(h_tl, m_sp, manifest=man))
        check("plan: main reorders a library's roots: no input of a lakefile_parsed entry", "build=skip" in lplan(h_tl, m_so))
        check("plan: head spreads the roots, main changes Lean: the same the other way round",
              "build=skip" in lplan(m_sp, h_tl) and "lakefile.toml: head's change reads as BASE's" in lplan(m_sp, h_tl))
        for label, txt in (("adds a root", two.replace('["T1", "T2"]', '["T1", "T2", "T3"]')),
                           ("reorders defaultTargets", two.replace('["drv", "Alias"]', '["Alias", "drv"]')),
                           ("adds a key", two.replace('name = "Xtra"\n', 'name = "Xtra"\nx = 1\n')),
                           ("reorders a table's keys", two.replace('name = "drv"\nroot = "Drv.Main"', 'root = "Drv.Main"\nname = "drv"'))):
            check(f"plan: main {label} (not as BASE's reads): build needs, lakefile_parsed and all",
                  "build=need (both sides" in lplan(h_tl, branch("m-lx", {"lakefile.toml": txt}, c_two)))
        c_tb = branch("c-tb", {"lakefile.toml": two.replace('name = "Xtra"\n', 'name = "Xtra"\nx = true\n')}, c_two)
        m_tb = branch("m-tb", {"lakefile.toml": two.replace('name = "Xtra"\n', 'name = "Xtra"\nx = 1\n')}, c_tb)
        h_tb = branch("h-tb", {"Spec/Def.lean": "def d := 3\n"}, c_tb)
        buf = Buf()
        cmd_plan(repo, lp, c_tb, h_tb, m_tb, out=buf, gate_env=True)
        check("plan: main writes a key's true as 1: build needs", "build=need" in buf.text)
        rc, mg = merged(h_tl, m_sp, {"lakefile.toml": spread.replace("  ", "    ")})
        check("plan: a merge whose lakefile.toml reads as both tips' but holds bytes neither has: build needs",
              rc == 0 and "build=need (both sides" in lplan(h_tl, m_sp, merge=mg))
        rc, mg = merged(h_tl, m_sp, {})
        check("plan: the same merge with main's bytes (the control): build skips", rc == 0 and "build=skip" in lplan(h_tl, m_sp, merge=mg))
        h_sp = branch("h-sp", {"lakefile.toml": spread}, c_two)
        m_t3 = branch("m-t3", {"lakefile.toml": two.replace('["T1", "T2"]', '["T1", "T2", "T3"]')}, c_two)
        rc, mg = merged(h_sp, m_t3, {"lakefile.toml": spread})
        check("plan: head spreads the roots, main adds one, the merge keeps head's bytes (main's root lost): "
              "head's side still counts lakefile.toml, so build needs", "build=need (both sides" in lplan(h_sp, m_t3, merge=mg))
        # The flag is the merge's manifest's: the base's without it does not stop it, nor make it.
        # The planted build here does not read the manifest, so that the flag alone decides.
        nm = PLANT_MANIFEST.replace('name = "build"\npaths = ["**"]\nexclude = ["**/*.md", "golden/**"]',
                                    'name = "build"\npaths = ["**"]\nexclude = ["**/*.md", "golden/**", "' + MANIFEST + '"]')
        flag = nm.replace('name = "build"\n', 'name = "build"\nlakefile_parsed = true\n')
        c_tm, c_tf = branch("c-tm", {MANIFEST: nm}, c_two), branch("c-tf", {MANIFEST: flag}, c_two)
        core = {"Drv/Core.lean": "def core := 3\n"}
        fm = [step(plan(branch("h-fm", dict(core, **{MANIFEST: mf}), c), branch("m-fm", {"lakefile.toml": spread}, c),
                        manifest=None, b=c), "build")
              for c, mf in ((c_tm, flag), (c_tm, nm + "# x\n"), (c_tf, nm), (c_tf, flag + "# x\n"),
                            (c_tm, flag.replace("lakefile_parsed = true", "lakefile_parsed = false")))]
        check("plan: lakefile_parsed is read from the merge's manifest, not joined with the base's or a tip's",
              fm == ["skip", "need", "need", "skip", "need"])
        check("manifest: a lakefile_parsed that is not a boolean (a string, an integer) is refused",
              raises(lambda: load_manifest(flag.replace("lakefile_parsed = true", 'lakefile_parsed = "true"'), "t"))
              and raises(lambda: load_manifest(flag.replace("lakefile_parsed = true", "lakefile_parsed = 1"), "t")))
        h_fl = branch("h-fl", dict(core, **{MANIFEST: flag}), c_tm)
        m_fl = branch("m-fl", {"lakefile.toml": spread}, c_tm)
        rc, mg = merged(h_fl, m_fl, {MANIFEST: nm})
        po = Buf()
        cmd_plan(repo, lp, c_tm, branch("h-ov", core, c_tm), m_fl, out=po, gate_env=True)
        pn = Buf()
        cmd_plan(repo, man, c_tf, branch("h-ov2", core, c_tf), branch("m-ov2", {"lakefile.toml": spread}, c_tf), out=pn, gate_env=True)
        check("plan: a --manifest override decides over the merge's tracked manifest, both ways",
              "build=skip" in po.text and "build=need" in pn.text)
        check("plan: a merge whose manifest drops head's flag: build needs (the merge's flag, not head's)",
              step(plan(h_fl, m_fl, merge=mg, manifest=None, b=c_tm), "build") == "need")
        h_ln = branch("h-ln", dict(core, **{"zz-real": "x\n", "zz-link": ("link", "zz-real")}), c_two)
        pl = lplan(h_ln, m_sp)
        ov = os.path.join(scratch, "m-ov.toml")
        with open(lp, encoding="utf-8") as f:
            lp_text = f.read()
        with open(ov, "w", encoding="utf-8") as f:
            f.write(lp_text.replace('name = "docs"\n', 'name = "docs"\nlakefile_parsed = true\n'))
        buf = Buf()
        cmd_plan(repo, ov, c_two, h_tl, m_sp, out=buf, gate_env=True)
        names = re.search(r"not counted on main's side for (.*) \(lakefile_parsed\)", buf.text)
        check("plan: the exemption evidence names only the entries it applied to (build and intake, not docs, "
              "flagged but whose globs never take lakefile.toml)", names is not None and names.group(1) == "build, intake")
        with open(ov, "w", encoding="utf-8") as f:
            f.write(lp_text + '[[check]]\nname = "extra-check"\nlakefile_parsed = true\npaths = ["**"]\n')
        b1, b2, b3 = Buf(), Buf(), Buf()
        cmd_plan(repo, ov, c_two, h_tl, m_sp, out=b1, gate_env=True)
        cmd_plan(repo, lp, c_two, h_tl, m_sp, out=b2, gate_env=False)
        cmd_plan(repo, lp, c_two, branch("h-tlp", dict(core, **{"lean-toolchain": "v7\n"}), c_two), m_sp, out=b3, gate_env=True)
        n1 = re.search(r"not counted on main's side for (.*) \(lakefile_parsed\)", b1.text)
        n2 = re.search(r"not counted on main's side for (.*) \(lakefile_parsed\)", b2.text)
        check("plan: the evidence names no check the plan does not evaluate, no area without --gate-env, and "
              "nothing under R0's full gate", n1 is not None and n1.group(1) == "build, intake"
              and n2 is not None and n2.group(1) == "build" and "full=need" in b3.text and "lakefile.toml:" not in b3.text)
        check("plan: with a symbolic link in the tree lakefile.toml counts, and no evidence line says otherwise",
              "build=need" in pl and "lakefile.toml:" not in pl)
        check("plan: a .gitattributes change on the other side: lakefile.toml counts again",
              "build=need (both sides" in lplan(branch("h-tga", {"Spec/Def.lean": "def d := 3\n", ".gitattributes": "*.toml text\n"}, c_two), m_sp))
        branch("m-lmode", {}, c_two)
        os.chmod(os.path.join(repo_dir, "lakefile.toml"), 0o755)
        m_lmode = commit({}, "lakefile mode")
        check("plan: a mode change of lakefile.toml counts", "build=need (both sides" in lplan(h_tl, m_lmode))
        g("checkout", "-q", "--detach", h_tl)
        g("merge", "-q", "--no-edit", "--no-ff", "--no-commit", m_sp, ok=(0, 1))
        os.chmod(os.path.join(repo_dir, "lakefile.toml"), 0o755)
        g("add", "-A")
        g("commit", "-q", "-m", "merge, mode")
        check("plan: a merge that keeps main's bytes but changes lakefile.toml's mode: not exempt, build needs",
              "build=need (both sides" in lplan(h_tl, m_sp, merge=head()))
        pl = lplan(h_tl, branch("m-lnt", {"lakefile.toml": spread + "\n[[[ not toml\n"}, c_two))
        check("plan: an unreadable lakefile.toml on a side: the full gate, said as not compared, and no exemption",
              "full=need" in pl and "its [[require]] could not be compared" in pl and "lakefile.toml:" not in pl)
        comment = two.replace('name = "Tests"\n', '# the tests\nname = "Tests"\n')
        m_cm = branch("m-cm", {"lakefile.toml": comment}, c_two)
        check("plan: main only edits a comment in lakefile.toml: build skips (lakefile_parsed)", "build=skip" in lplan(h_tl, m_cm))
        rc, mg = merged(h_tl, m_cm, {"lakefile.toml": two})
        pl = lplan(h_tl, m_cm, merge=mg)
        check("plan: the merge keeps head's (BASE's) bytes after main's comment edit: build skips, and the evidence "
              "says head's file is BASE's, counted by the merge (R1), not that head changed it",
              rc == 0 and "build=skip" in pl and "made a candidate on head's side by R1" in pl
              and "head's change reads" not in pl)
        rc, mg = merged(h_tl, m_cm, {"tests/.gitattributes": "*.toml text\n"})
        pl = lplan(h_tl, m_cm, merge=mg)
        check("plan: a .gitattributes the merge alone adds, in a subdirectory: lakefile.toml counts again on main's side",
              re.search(r"^build=need \(both sides: head .*; main .*lakefile\.toml", pl, re.M) is not None
              and "lakefile.toml:" not in pl)
        check("plan: main alone adds a .gitattributes (and changes Lean), head only spreads the roots: head's side "
              "still counts lakefile.toml", "build=need (both sides: head lakefile.toml" in lplan(
                  h_sp, branch("m-mga", dict(core, **{".gitattributes": "*.toml text\n"}), c_two)))
        check("plan: a .gitattributes in a subdirectory, on the other side only: lakefile.toml counts again",
              "build=need (both sides" in lplan(branch("h-nga", dict(core, **{"tests/.gitattributes": "*.toml text\n"}), c_two), m_sp))
        p = plan(h_doc, branch("m-llk", {"x = 1": PLANT_LAKE, "lakefile.toml": ("link", "x = 1")}))
        check("plan: lakefile.toml made a symbolic link (its target's name valid TOML): the full gate, said as a link "
              "alone, its pathname not parsed as TOML",
              p["full"] == "need (a pin file is a symbolic link: lakefile.toml)")
        h_lo = branch("h-lo", {"lakefile.toml": spread}, c_two)
        m_lo = branch("m-lo", dict(core, **{"lakefile.toml": "# top\n" + two}), c_two)
        rc, mg = merged(h_lo, m_lo, {"lakefile.toml": spread})
        check("plan: head only spreads the roots, main adds a comment and changes Lean, the merge keeps head's "
              "lakefile: build skips, which needs head's side exempt", rc == 0 and "build=skip (only main changed inputs)"
              in lplan(h_lo, m_lo, merge=mg))
        rc, mg = merged(h_sp, m_t3, {"lakefile.toml": two.replace('["T1", "T2"]', '["T1", "T2", "T3"]')})
        pl = lplan(h_sp, m_t3, merge=mg)
        check("plan: head spreads the roots, main adds one, the merge keeps main's bytes: head's side is exempt, "
              "main's counts", rc != 0 and "lakefile.toml: head's change reads as BASE's" in pl
              and "lakefile.toml: main's" not in pl and "build=skip (only main changed inputs)" in pl)
        branch("c-x", {}, c_two)
        os.chmod(os.path.join(repo_dir, "lakefile.toml"), 0o755)
        c_x = commit({}, "executable lakefile")
        buf = Buf()
        cmd_plan(repo, lp, c_x, branch("h-x", core, c_x), branch("m-x", {"lakefile.toml": spread}, c_x), out=buf, gate_env=True)
        check("plan: an executable lakefile.toml throughout (one mode): exempt all the same", "build=skip" in buf.text)
        h_rq = branch("h-rq", {"lakefile.toml": PLANT_LAKE.replace('"aaa" # pin', '"bbb"')})
        m_llk2 = branch("m-llk2", {"lake-real.toml": PLANT_LAKE, "lakefile.toml": ("link", "lake-real.toml")})
        rc, mg = merged(h_rq, m_llk2, {"lakefile.toml": ("link", "lake-real.toml")})
        p = plan(h_rq, m_llk2, merge=mg)
        check("plan: one side's [[require]] change is reported even when the other makes lakefile.toml a link",
              "lakefile.toml ([[require]])" in p["full"] and "a pin file is a symbolic link: lakefile.toml" in p["full"])
        saved_toml = sys.modules.get("tomllib")
        sys.modules["tomllib"] = None  # as on Python before 3.11
        try:
            pl = lplan(h_tl, m_sp)
        finally:
            sys.modules["tomllib"] = saved_toml
        check("plan: no TOML reader, a valid layout edit: the full gate, said as not compared, and no exemption",
              "full=need" in pl and "its [[require]] could not be compared" in pl and "lakefile.toml:" not in pl)
        rc, mg = merged(h_doc, m_doc, {"lakefile.toml": None, "lakefile.toml/README.md": "x\n"})
        p = plan(h_doc, m_doc, merge=mg)
        check("plan: the merge makes lakefile.toml a directory: the full gate, as not compared, not as a [[require]] change",
              step(p, "full") == "need" and "could not be compared" in p["full"] and "([[require]])" not in p["full"])
        c_lean = branch("c-lean", {"lakefile.lean": "import Lake\n", "lakefile.toml": None})
        c_ldir = branch("c-ldir", {"lakefile.toml/README.md": "x\n"}, c_lean)
        p = plan(branch("h-ldd", {"README.md": "d\n"}, c_ldir), branch("m-ldd", {"lakefile.toml/README.md": "y\n"}, c_ldir), b=c_ldir)
        check("plan: a directory named lakefile.toml whose files change: the full gate, as not compared",
              step(p, "full") == "need" and "could not be compared" in p["full"])
        p = plan(branch("h-ld", {"README.md": "d\n"}, c_lean), branch("m-ld", {"lakefile.toml/README.md": "x\n"}, c_lean), b=c_lean)
        check("plan: a directory named lakefile.toml appears beside a lakefile.lean: the full gate, as not compared",
              step(p, "full") == "need" and "could not be compared" in p["full"])
        p0 = Buf()
        cmd_plan(repo, man, base, branch("h-pin2", {"lean-toolchain": "v9\n"}), branch("m-nt2", {"lakefile.toml": PLANT_LAKE + "\n[[[ x\n"}),
                 out=p0, gate_env=True)
        check("plan: a pin change and an unreadable lakefile.toml: both reasons",
              "pins changed: lean-toolchain" in p0.text and "its [[require]] could not be compared" in p0.text)
        rc_c, out_c = cli("changed", "build", c_two, m_sp, "--manifest", lp)
        check("changed: lakefile_parsed does not apply (no merge's bytes to check): the spread roots are an input",
              rc_c == 0 and out_c == ["lakefile.toml"])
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
    cmd_plan(repo, None, base, h_man, m_area, out=buf, gate_env=True)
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
    rc, mg = merged(h_mc, m_x, {})
    check("plan: a clean merge git made itself adds nothing", rc == 0 and plan(h_mc, m_x, merge=mg) == plan(h_mc, m_x))
    check("plan: --merge of a commit that is not the merge of HEAD and MAIN is an error", raises(lambda: plan(h_doc, h_d2, merge=h_mc)))
    # The environment contract: without --gate-env no area is skipped.
    def cli_areas(*a):
        rc, words = cli("plan", base, h_doc, m_doc, "--manifest", man, *a)
        return rc, [w for w in words if w.startswith("areas=")]
    check("plan: without --gate-env every area is named; with it, the plan's own (the environment contract)",
          cli_areas() == (0, ["areas=intake,driver,lint"]) and cli_areas("--gate-env") == (0, ["areas=none"])
          and cli_areas("--gate-env", "--gate-env")[0] == 2)
    check("changed: an area without --gate-env: exit 0 (every input); with it, its inputs",
          cli("changed", "driver", base, h_doc, "--manifest", man)[0] == 0
          and cli("changed", "driver", base, h_doc, "--manifest", man, "--gate-env") == (1, ["none"])
          and cli("changed", "mct", base, h_doc, "--manifest", man) == (1, ["none"]))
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
    if sys.version_info < (3, 8):
        print("regate_plan: needs Python 3.8 or later", file=sys.stderr)
        return 2
    opts, rest, i = {}, [], 0
    while i < len(argv):
        if argv[i] == "--gate-env":
            if "--gate-env" in opts:
                print("regate_plan: --gate-env given twice", file=sys.stderr)
                return 2
            opts["--gate-env"] = True
            i += 1
        elif argv[i] in ("--manifest", "--merge", "--repo"):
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
        if len(rest) >= 2 and rest[0] == "refresh-lines" and set(opts) <= {"--repo"}:
            return cmd_refresh(Repo(opts.get("--repo", os.getcwd())), rest[1:])
        if len(rest) == 4 and (rest[0] == "plan" or (rest[0] == "changed" and "--merge" not in opts)):
            repo = Repo(opts.get("--repo", os.getcwd()))
            if rest[0] == "changed":
                return cmd_changed(repo, opts.get("--manifest"), rest[1], rest[2], rest[3], gate_env="--gate-env" in opts)
            return cmd_plan(repo, opts.get("--manifest"), rest[1], rest[2], rest[3], merge=opts.get("--merge"),
                            gate_env="--gate-env" in opts)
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
