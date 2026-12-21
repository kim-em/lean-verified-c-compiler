# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/intake-lean-h.py: the lean.h unit of the kernel intake test
(tests/lean/IntakeLeanHTests.lean; issue #933), as Lean.

The unit is tests/intake/lean-h/src/fnv1a.c, which includes the Lean
toolchain's <lean/lean.h>, elaborated in the pinned environment of
tests/intake/lean-h/lean.json by vcc-frozen-fixture (the elaboration
include_c runs). The manifest's system roots are `frontend`, whose headers
the frontend itself supplies, and three machine roots, which this script
binds: `lean` to the include directory of the repository's Lean toolchain
(`lean --print-prefix`, refused unless that installation's own
`bin/lean --version` is lean-toolchain's release), `clang` to its include/clang, and `usr` to
/usr/include. The binding is a local binding file written only into a
scratch copy of the manifest and the source, in a new temporary directory
(under TMPDIR, refused inside a Lake workspace's packages; it is in the
checkout only if TMPDIR is), and it is the only binding the tool reads
(no CFRONTEND_ROOTS, and a lakefile in the copy ends the search for roots
files there). This script writes tests/lean/IntakeLeanHUnit.lean: the
program (the canonical encoding of the elaborated, pre-intake unit, as
`ast_document% "DOC"`, TrackerTheorems/Embed.lean) and its system files
(`Driver.FrozenIntake.systemFiles` of the pinned record, the
classification the frozen intake prunes by). Its header names the
repository's inputs (the source's SHA-256 as the pinned record read it,
the manifest's SHA-256, the frontend's revision, the toolchain) and, for
each system file of a machine root, the SHA-256 of the bytes the pinned
record read (a header of the frontend has none: the frontend's revision
pins it).

  python3 -I scripts/intake-lean-h.py [--check]      (Python 3.11 or later)

The fixture tool is the repository's own vcc-frozen-fixture, built and
located by `lake -f lakefile.toml query vcc-frozen-fixture`, run as the
Lake of the checked Lean installation (`lean --print-prefix`) with no
variable that selects another Lean (LAKE_OVERRIDE_LEAN, LEAN_SYSROOT and
the like), so that it is the pinned toolchain's and the pinned
frontend's (the clean checkout of the revision the lakefile requires and
lake-manifest.json locks, in .lake/packages, with no package override).
With --check, the committed module is left as it is, and the result is
one line. The check first validates the module's header and the recorded
inputs against the checkout, the toolchain and the frontend checkout,
then looks at every machine header the module lists; only when they all
match does it build the tool and elaborate (in a scratch directory). So a
SKIP, or a FAIL before that point, means nothing was built or elaborated:
  FAIL if the committed module's opening is not the one the generator
       renders for the inputs and headers it names (each input line once;
       the count of system headers, then exactly that many lines, naming
       the files of its `systemFiles` in order), if it names other
       repository inputs than the checkout's now, if the toolchain `lean`
       selects is not lean-toolchain's or the frontend checkout is not the
       clean locked one, if a listed machine header exists but is not a
       regular file or cannot be read, if any step fails, or if the module
       is not what the fixture gives now;
  SKIP otherwise, if a listed machine header is missing on this host or
       its bytes are not the recorded ones (the first such is printed):
       the comparison is skipped, whether or not those bytes would change
       the program (a comment edit, say, need not);
  PASS otherwise.
The FAIL checks of the header come before any SKIP, so a change of the
source, the manifest or a pin fails on every host. The inputs and the
module are read again before a PASS or SKIP, and a difference from the
first reading fails the check. Exit status 1 on FAIL.
"""
import argparse
import fcntl
import hashlib
import importlib.util
import json
import os
import re
import shutil
import stat
import subprocess
import sys
import tempfile

sys.dont_write_bytecode = True
REPO = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
PKG = os.path.join(REPO, "tests", "intake", "lean-h")
PKG_REL = "tests/intake/lean-h"
SRC = "fnv1a.c"
OUT = os.path.join(REPO, "tests", "lean", "IntakeLeanHUnit.lean")
OUT_REL = "tests/lean/IntakeLeanHUnit.lean"
MACHINE = ("lean", "clang", "usr")
FRONTEND_HEADER = "(a header of the frontend, pinned by its revision)"
# The directory the frontend's own headers are named in (lean-c-frontend's
# `Headers.presumedDir`, #290): `SystemFiles.systemFiles` names a header
# looked up under the root `frontend` so (`SystemFiles.presumedName`).
FRONTEND_DIR = "<cfrontend-include>"


class Failure(Exception):
    """A FAIL of --check, or an error of generation."""


def theorem_ast():
    """scripts/tracker/theorem-ast.py, for its Lean string literals."""
    spec = importlib.util.spec_from_file_location(
        "theorem_ast", os.path.join(REPO, "scripts", "tracker", "theorem-ast.py"))
    m = importlib.util.module_from_spec(spec)
    try:
        spec.loader.exec_module(m)
    except (ImportError, SyntaxError) as e:
        raise Failure(f"cannot load scripts/tracker/theorem-ast.py: {e}")
    return m


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def run(cmd, env=None):
    # No inherited GIT_* variable redirects a git command, and a Lean panic
    # aborts (a non-zero status) rather than printing and going on.
    env = {k: v for k, v in (os.environ if env is None else env).items() if not k.startswith("GIT_")}
    env["LEAN_ABORT_ON_PANIC"] = "1"
    try:
        r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env, cwd=REPO)
    except OSError as e:
        raise Failure(f"cannot run {cmd[0]}: {e}")
    if r.returncode != 0:
        raise Failure(f"{' '.join(cmd)} failed ({r.returncode}): {' / '.join(r.stderr.split(chr(10))[-3:]).strip()}")
    return r.stdout


def repo_inputs():
    """The repository's inputs the module's header names besides the
    source: (the manifest's SHA-256, the frontend's revision, the
    toolchain)."""
    with open(os.path.join(REPO, "lean-toolchain")) as f:
        toolchain = f.read().strip()
    with open(os.path.join(REPO, "lake-manifest.json")) as f:
        lock = json.load(f)
    pkgs = lock.get("packages") if isinstance(lock, dict) else None
    revs = [p.get("rev") for p in pkgs if isinstance(p, dict) and p.get("name") == "LeanCFrontend"] \
        if isinstance(pkgs, list) else []
    if len(revs) != 1 or not isinstance(revs[0], str) or not revs[0]:
        raise Failure("lake-manifest.json does not pin LeanCFrontend once")
    rev = revs[0]
    # The frontend is the lock's, in the default place, with no override.
    if lock.get("packagesDir") != ".lake/packages":
        raise Failure("lake-manifest.json puts the packages elsewhere than .lake/packages")
    if os.path.lexists(os.path.join(REPO, ".lake", "package-overrides.json")):
        raise Failure(".lake/package-overrides.json overrides the packages Lake uses")
    # The lakefile's requirement is the lock's (Lake builds the locked
    # revision, with only a warning, when they differ).
    try:
        import tomllib
    except ImportError:
        raise Failure("this script needs Python 3.11 or later (tomllib)")
    with open(os.path.join(REPO, "lakefile.toml"), "rb") as f:
        req = [r.get("rev") for r in tomllib.load(f).get("require", []) if r.get("name") == "LeanCFrontend"]
    if req != [rev]:
        raise Failure(f"lakefile.toml requires LeanCFrontend at {req or 'no revision'}, lake-manifest.json locks {rev}")
    return sha256(os.path.join(PKG, "lean.json")), rev, toolchain


def frontend_checkout(rev):
    """The frontend checkout Lake builds is the clean locked revision."""
    d = os.path.join(REPO, ".lake", "packages", "LeanCFrontend")
    head = run(["git", "-C", d, "rev-parse", "HEAD"]).strip()
    if head != rev:
        raise Failure(f"the frontend checkout {d} is at {head}, not the locked {rev}")
    # scripts/dep_pins.py's rule: no change and no untracked file but the
    # package's own build directory.
    if run(["git", "-C", d, "status", "--porcelain", "--untracked-files=all", "--", ".", ":(exclude).lake/build"]).strip():
        raise Failure(f"the frontend checkout {d} has local changes or untracked files")


def header_path_ok(p):
    """Whether the system file `p` can be a line of the module's header and
    an entry of its `systemFiles`, as `committed_header` reads them back:
    no white space, comma, bracket, quote or backslash; a root and at
    least one more component, none empty or `..`; and no Lean comment
    delimiter (`/-`, `-/`), which would end the header's comment or open
    one in it."""
    return (re.fullmatch(r"[^\s,\[\]\"\\]+", p) is not None and re.fullmatch(r"[^/]+(/[^/]+)+", p) is not None
            and ".." not in p.split("/") and "/-" not in p and "-/" not in p)


def selected_prefix(toolchain):
    """The prefix of the toolchain `lean` selects in the repository, which
    must be lean-toolchain's release by its own `bin/lean --version` (so
    that one an override such as ELAN_TOOLCHAIN selects is refused unless
    it is that release)."""
    release = toolchain.rsplit(":", 1)[-1].removeprefix("v")
    # The prefix first, then the version of that installation's own
    # `lean` (beside the `lake` build_tool runs), so that an override
    # changed in between cannot pair one release's check with another's
    # prefix.
    # Only the output's line terminator is dropped: a prefix may end in a
    # space.
    prefix = run(["lean", "--print-prefix"]).removesuffix("\n")
    version = run([os.path.join(prefix, "bin", "lean"), "--version"])
    if not re.match(r"Lean \(version " + re.escape(release) + r"[,)]", version):
        raise Failure(f"lean selects another toolchain than lean-toolchain's {toolchain}: {version.strip()}")
    return prefix


def header_text(src_sha, man_sha, rev, toolchain, heads):
    return f"""Source: {src_sha}  {PKG_REL}/src/{SRC}
Manifest: {man_sha}  {PKG_REL}/lean.json
Frontend: {rev}
Toolchain: {toolchain}
System headers: {len(heads)}
""" + "\n".join(f"    {d:64}  {p}" for p, d in heads)


# The variables that make Lake use another Lean than its own
# installation's (`lean --print-prefix`, checked by `selected_prefix`).
LAKE_TOOLCHAIN_VARS = ("LAKE_OVERRIDE_LEAN", "LEAN_SYSROOT", "LEAN", "LEAN_CC", "LAKE", "LAKE_HOME",
                       "ELAN_TOOLCHAIN", "LEAN_PATH", "LEAN_SRC_PATH")


def build_tool(rev, prefix):
    """The repository's vcc-frozen-fixture, built now from the clean
    frontend checkout at `rev`, by the Lake of the installation at
    `prefix` (the release `selected_prefix` checked), with the
    repository's lakefile.toml."""
    # Checked before Lake, which may reset a stale checkout, and after.
    frontend_checkout(rev)
    # `lake query` builds the target and prints its artifact, wherever the
    # build directory is. No variable selects another Lean, and `-f` names
    # the configuration repo_inputs read (a lakefile.lean beside it would
    # otherwise be preferred).
    env = {k: v for k, v in os.environ.items() if k not in LAKE_TOOLCHAIN_VARS}
    lake = os.path.join(prefix, "bin", "lake")
    out = run([lake, "-f", "lakefile.toml", "query", "vcc-frozen-fixture"], env=env).strip().splitlines()
    frontend_checkout(rev)
    tool = out[-1] if out else ""
    if not os.path.isabs(tool) or not os.access(tool, os.X_OK):
        raise Failure(f"lake query vcc-frozen-fixture gave no executable: {tool!r}")
    return tool


def preamble(src_sha, man_sha, rev, toolchain, heads):
    """The generated module up to its namespace: its documentation with the
    inputs and the system headers [(path, SHA-256 or FRONTEND_HEADER)]."""
    return f"""/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Embed

/-!
# The lean.h unit (generated; do not edit)

Written by `scripts/intake-lean-h.py`, for the kernel intake test
(`IntakeLeanHTests`, issue #933), and checked by the intake area of
`tests/run.sh`. `program` is the elaborated unit, before the intake, of
`{PKG_REL}/src/{SRC}` in the pinned environment of
`{PKG_REL}/lean.json` (`vcc-frozen-fixture`), and `systemFiles` its system files
(`Driver.FrozenIntake.systemFiles` of the pinned record). It depends on
these inputs, and on the bytes of these system headers (the SHA-256 of
those the pinned record read):

""" + header_text(src_sha, man_sha, rev, toolchain, heads) + "\n-/\n\n"


def system_digests(files, record):
    """The source's digest and the system files' [(path, digest)] by the
    pinned record `record` (its reads, and for a lookup with no read of
    its own, a read of the same canonical identity), or Failure: a file
    the module cannot name, one in no machine root, or one with no read."""
    # The module's header and its systemFiles list are read back by
    # committed_header, by header_path_ok's rule: another name is refused
    # here rather than published unreadable.
    for p in files:
        if not header_path_ok(p):
            raise Failure(f"the system file {p!r} is a path the module's header cannot hold")
    reads, ids = {}, {}
    for e in record.get("events", []):
        if isinstance(e, dict) and "read" in e and "sha256" in e:
            reads.setdefault(e["read"], e["sha256"])
        if isinstance(e, dict) and "identity" in e and "canonical" in e:
            ids.setdefault(e["identity"], e["canonical"])
    # A lookup the record shows with no read of its own (a second
    # spelling of a `#pragma once` header, `<lean/./lean.h>`) has the
    # digest of a read path of the same canonical identity.
    for p in files:
        if p not in reads:
            same = [reads[q] for q in reads if ids.get(q, q) == ids.get(p, p)]
            if same and all(d == same[0] for d in same):
                reads[p] = same[0]
    src_sha = reads.get(f"src/{SRC}")
    if src_sha is None:
        raise Failure(f"the pinned record has no read of src/{SRC}")
    heads = []
    for p in files:
        root = p.partition("/")[0]
        if root == FRONTEND_DIR:
            heads.append((p, FRONTEND_HEADER))
        elif root in MACHINE and p in reads:
            heads.append((p, reads[p]))
        else:
            raise Failure(f"the system file {p} is in no machine root, or the pinned record has no read of it or of its identity")
    return src_sha, heads


def generate(tool, dirs, inputs, lean_string):
    """The module's text, from a fresh elaboration."""
    man_sha, rev, toolchain = inputs
    env = {k: v for k, v in os.environ.items() if k != "CFRONTEND_ROOTS"}
    with tempfile.TemporaryDirectory() as tmp:
        if "/.lake/packages/" in os.path.realpath(tmp) + "/":
            raise Failure(f"the scratch directory {tmp} is in a Lake workspace's packages: set TMPDIR elsewhere")
        pkg = os.path.join(tmp, "pkg")
        # Only the manifest and the source: no binding file of the checkout.
        os.makedirs(os.path.join(pkg, "src"))
        shutil.copyfile(os.path.join(PKG, "lean.json"), os.path.join(pkg, "lean.json"))
        shutil.copyfile(os.path.join(PKG, "src", SRC), os.path.join(pkg, "src", SRC))
        # A lakefile bounds the search for roots files at the copy itself
        # (Pinned.bindingScope): the local binding below is the only one.
        open(os.path.join(pkg, "lakefile.toml"), "w").close()
        if sha256(os.path.join(pkg, "lean.json")) != man_sha:
            raise Failure("the manifest changed during the run")
        manifest = os.path.join(pkg, "lean.json")
        with open(os.path.join(pkg, "lean.local.json"), "w") as f:
            json.dump({"format": "cfrontend/roots", "version": 1, "roots": dirs}, f)
        out = os.path.join(tmp, "unit")
        run([tool, manifest, SRC, out], env=env)
        with open(out + ".ast.json") as f:
            doc = f.read()
        with open(out + ".record.json") as f:
            record = json.load(f)
        files = run([tool, "--system-files", manifest, out + ".record.json"], env=env).splitlines()
    if not files:
        raise Failure("the unit has no system files")
    src_sha, heads = system_digests(files, record)
    return preamble(src_sha, man_sha, rev, toolchain, heads) + """namespace IntakeLeanH

set_option maxRecDepth 100000 in
/-- The elaborated unit, before the intake. -/
def program : LeanCFrontend.Ast.Program :=
  ast_document% """ + lean_string(doc) + """

/-- The unit's system files, the files of `Slice.prune`'s `sys`. -/
def systemFiles : List String :=
  [""" + ",\n   ".join(lean_string(p) for p in files) + """]

end IntakeLeanH
""", len(files)


INPUT = {
    "Source": re.compile(r"^Source: ([0-9a-f]{64})  " + re.escape(f"{PKG_REL}/src/{SRC}") + "$"),
    "Manifest": re.compile(r"^Manifest: ([0-9a-f]{64})  " + re.escape(f"{PKG_REL}/lean.json") + "$"),
    "Frontend": re.compile(r"^Frontend: ([0-9a-f]{40})$"),
    "Toolchain": re.compile(r"^Toolchain: (\S+)$"),
}
COUNT = re.compile(r"^System headers: ([0-9]+)$")
HEAD = re.compile(r"^    (?:([0-9a-f]{64})|" + re.escape(FRONTEND_HEADER) + r" *)  (\S+)$")


def committed_header(text, ast):
    """The committed module's inputs and headers [(path, SHA-256 or None)],
    or Failure if its header is malformed."""
    opener = ("/-\nCopyright (c) 2026 Lean FRO, LLC.\nReleased under the Apache License 2.0; see LICENSE and NOTICE.\n-/\n"
              "import TrackerTheorems.Embed\n\n/-!\n# The lean.h unit (generated; do not edit)\n")
    doc_end = text.find("\n-/\n\nnamespace IntakeLeanH\n")
    if not text.startswith(opener) or doc_end < 0 or "-/" in text[len(opener):doc_end]:
        raise Failure(f"{OUT_REL}: not the generated module's layout")
    lines = text[len(opener):doc_end + 3].splitlines()
    got = {}
    for k, rx in INPUT.items():
        ms = [m for m in map(rx.match, lines) if m]
        if len(ms) != 1 or sum(l.lstrip().startswith(k + ":") for l in lines) != 1:
            raise Failure(f"{OUT_REL}: the header does not name its {k.lower()} once")
        got[k] = ms[0].group(1)
    counts = [i for i, l in enumerate(lines) if l.lstrip().startswith("System headers:")]
    if len(counts) != 1 or not COUNT.match(lines[counts[0]]):
        raise Failure(f"{OUT_REL}: the header does not give its count of system headers once")
    n = int(COUNT.match(lines[counts[0]]).group(1))
    block = lines[counts[0] + 1:counts[0] + 1 + n]
    heads = []
    for l in block:
        m = HEAD.match(l)
        if not m or not header_path_ok(m.group(2)):
            raise Failure(f"{OUT_REL}: the header has {n} system headers but a malformed line: {l!r}")
        heads.append((m.group(2), m.group(1)))
    if counts[0] + 1 + n >= len(lines) or lines[counts[0] + 1 + n] != "-/":
        raise Failure(f"{OUT_REL}: the header's list of system headers is not {n} lines")
    sf = re.search(r"\n/-- The unit's system files, the files of `Slice.prune`'s `sys`. -/\n"
                   r"def systemFiles : List String :=\n  \[([^\]]*)\]\n\nend IntakeLeanH\n\Z", text)
    if not sf:
        raise Failure(f"{OUT_REL}: no systemFiles list")
    names = [ast.lean_unstring(x.strip()) for x in sf.group(1).split(",")]
    if None in names or names != [p for p, _ in heads] or len(set(names)) != len(names):
        raise Failure(f"{OUT_REL}: the header's system headers are not its systemFiles, in order and once each")
    for p, d in heads:
        root = p.partition("/")[0]
        if (root == FRONTEND_DIR) != (d is None) or root not in MACHINE + (FRONTEND_DIR,):
            raise Failure(f"{OUT_REL}: the header's line for {p} is not of its root's kind")
    # The whole opening is the one these values render, byte for byte.
    if not text.startswith(preamble(got["Source"], got["Manifest"], got["Frontend"], got["Toolchain"],
                                    [(p, d or FRONTEND_HEADER) for p, d in heads]) + "namespace IntakeLeanH\n"):
        raise Failure(f"{OUT_REL}: its opening is not the generated one for the inputs and headers it names")
    return got, heads


def snapshot():
    """The module and the repository's inputs as they are now."""
    # Exactly its bytes: no newline translation (a CRLF copy is not the
    # generated module).
    with open(OUT, encoding="utf-8", newline="") as f:
        committed = f.read()
    man_sha, rev, toolchain = repo_inputs()
    return committed, {"Source": sha256(os.path.join(PKG, "src", SRC)), "Manifest": man_sha, "Frontend": rev,
                       "Toolchain": toolchain}


def check(ast):
    try:
        committed, now = before = snapshot()
    except OSError as e:
        raise Failure(f"cannot read {OUT_REL} or an input: {e}")
    got, heads = committed_header(committed, ast)
    inputs = (now["Manifest"], now["Frontend"], now["Toolchain"])
    toolchain = now["Toolchain"]

    def settled(verdict):
        # The frontend checkout too: still the clean locked revision.
        frontend_checkout(now["Frontend"])
        if snapshot() != before:
            raise Failure(f"{OUT_REL} or an input of it changed during the check")
        return verdict

    for k in INPUT:
        if got[k] != now[k]:
            raise Failure(f"{OUT_REL} names the {k.lower()} {got[k]}, the checkout's is {now[k]}: regenerate it")
    prefix = selected_prefix(toolchain)
    frontend_checkout(now["Frontend"])
    dirs = {"lean": os.path.join(prefix, "include"), "clang": os.path.join(prefix, "include", "clang"),
            "usr": "/usr/include"}
    # Every header is looked at, so that an error at a later one fails the
    # check rather than hiding behind an earlier one's SKIP.
    skip = None
    for p, d in heads:
        if d is None:
            continue
        root, _, rest = p.partition("/")
        disk = os.path.join(dirs[root], rest)
        try:
            st = os.stat(disk)
        except FileNotFoundError:
            skip = skip or f"SKIP intake-lean-h: {p} ({disk!r}) is not on this host"
            continue
        if not stat.S_ISREG(st.st_mode):
            raise Failure(f"{disk!r} is not a regular file")
        if sha256(disk) != d:
            skip = skip or f"SKIP intake-lean-h: {p} ({disk!r}) has other bytes than the module was generated from"
    if skip:
        return settled(skip)
    text, _ = generate(build_tool(inputs[1], prefix), dirs, inputs, ast.lean_string)
    if text != committed:
        raise Failure(f"{OUT_REL} is not what the fixture gives now: regenerate it with python3 -I scripts/intake-lean-h.py")
    return settled(f"PASS intake-lean-h: {OUT_REL} is what the fixture gives now")


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args()
    if a.check:
        try:
            print(check(theorem_ast()))
        except (Failure, OSError, ValueError, KeyError, TypeError, AttributeError) as e:
            print(f"FAIL intake-lean-h: {' '.join(str(e).split())}")
            sys.exit(1)
        return
    try:
        # One generation at a time: a lock on the fixture's directory, held
        # to the publication, so that an older run cannot replace a newer
        # module.
        lock = os.open(PKG, os.O_RDONLY)
        fcntl.flock(lock, fcntl.LOCK_EX)
        ast = theorem_ast()
        inputs = repo_inputs()
        prefix = selected_prefix(inputs[2])
        dirs = {"lean": os.path.join(prefix, "include"), "clang": os.path.join(prefix, "include", "clang"),
                "usr": "/usr/include"}
        text, n = generate(build_tool(inputs[1], prefix), dirs, inputs, ast.lean_string)
        # The module is one the check reads back: its header parses, and
        # names the inputs it was generated from.
        got, _ = committed_header(text, ast)
        if got != {"Source": got["Source"], "Manifest": inputs[0], "Frontend": inputs[1], "Toolchain": inputs[2]}:
            raise Failure("the generated module's header does not name its inputs")
        # Written to a file of its own beside the module, then moved over
        # it: an interrupted run leaves a whole module.
        fd, tmp = tempfile.mkstemp(dir=os.path.dirname(OUT), prefix=".IntakeLeanHUnit.", suffix=".tmp")
        try:
            with os.fdopen(fd, "w", encoding="utf-8", newline="\n") as f:
                f.write(text)
            os.chmod(tmp, 0o644)
            # The inputs are read again once the module is written, just
            # before it is published: a source, manifest, pin or frontend
            # checkout changed during the run fails it rather than
            # publishing a stale module.
            frontend_checkout(inputs[1])
            if repo_inputs() != inputs or f"\nSource: {sha256(os.path.join(PKG, 'src', SRC))}  " not in text:
                raise Failure(f"{PKG_REL} or a pin changed during the run: run it again")
            os.replace(tmp, OUT)
        except BaseException:
            if os.path.exists(tmp):
                os.unlink(tmp)
            raise
    except (Failure, OSError, ValueError, KeyError, TypeError, AttributeError) as e:
        sys.exit(f"intake-lean-h.py: {e}")
    print(f"wrote {OUT_REL}: {n} system files")


if __name__ == "__main__":
    main()
