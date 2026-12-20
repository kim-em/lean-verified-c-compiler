# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/intake-lean-h.py: the lean.h unit of the kernel intake test
(tests/lean/IntakeLeanHTests.lean; issue #933), as Lean.

The unit is tests/intake/lean-h/src/fnv1a.c, which includes the Lean
toolchain's <lean/lean.h>, elaborated in the pinned environment of
tests/intake/lean-h/lean.json by vcc-frozen-fixture (the elaboration
include_c runs). The manifest's system roots are machine roots, bound
here in a scratch copy of the package (never in the checkout), and only
there (no CFRONTEND_ROOTS, no roots file above the copy): `lean` to the
include directory of the repository's Lean toolchain (`lean
--print-prefix`, refused unless `lean --version` is lean-toolchain's
release), `clang` to its include/clang, and `usr` to /usr/include. This
script writes tests/lean/IntakeLeanHUnit.lean: the program (the canonical
encoding of the elaborated, pre-intake unit, as `ast_document% "DOC"`,
TrackerTheorems/Embed.lean) and its system files
(`Driver.FrozenIntake.systemFiles` of the pinned record, the
classification the frozen intake prunes by). Its header names the
repository's inputs (the source's SHA-256 as the pinned record read it,
the manifest's SHA-256, the frontend's revision, the toolchain) and, for
each system file of a machine root, the SHA-256 of the bytes the pinned
record read (a header of the frontend itself has none: the frontend's
revision pins it).

  intake-lean-h.py [--fixture-tool PATH] [--check]

The fixture tool defaults to .lake/build/bin/vcc-frozen-fixture
(`lake build vcc-frozen-fixture`). With --check, nothing is written, and
the result is one line:
  FAIL if the committed module's header is malformed (each input line
       once; the count of system headers, then exactly that many lines,
       naming the files of its `systemFiles` in order), names other
       repository inputs than the checkout's now, or the toolchain `lean`
       selects is not lean-toolchain's; if any step fails; or if the
       module is not what the fixture gives now;
  SKIP if a header of a machine root the module lists is missing on this
       host or has other bytes (the reason is printed): its program cannot
       be reproduced here. A header's bytes can differ without changing
       the program (a comment, C17 5.1.1.2p1, phase 3); the comparison is
       skipped then too;
  PASS otherwise.
The FAIL checks of the header come before any SKIP, so a change of the
source, the manifest or a pin fails on every host. Exit status 1 on FAIL.
"""
import argparse
import hashlib
import importlib.util
import json
import os
import re
import shutil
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


class Failure(Exception):
    """A FAIL of --check, or an error of generation."""


def theorem_ast():
    """scripts/tracker/theorem-ast.py, for its Lean string literals."""
    spec = importlib.util.spec_from_file_location(
        "theorem_ast", os.path.join(REPO, "scripts", "tracker", "theorem-ast.py"))
    m = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(m)
    return m


def sha256(path):
    with open(path, "rb") as f:
        return hashlib.sha256(f.read()).hexdigest()


def run(cmd, env=None):
    try:
        r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, env=env, cwd=REPO)
    except OSError as e:
        raise Failure(f"cannot run {cmd[0]}: {e}")
    if r.returncode != 0:
        raise Failure(f"{' '.join(cmd)} failed ({r.returncode}): {r.stderr.strip()}")
    return r.stdout


def repo_inputs():
    """The repository's inputs the module's header names: (source path,
    manifest SHA-256, frontend revision, toolchain)."""
    with open(os.path.join(REPO, "lean-toolchain")) as f:
        toolchain = f.read().strip()
    with open(os.path.join(REPO, "lake-manifest.json")) as f:
        revs = [p.get("rev") for p in json.load(f)["packages"] if p.get("name") == "LeanCFrontend"]
    if len(revs) != 1 or not revs[0]:
        raise Failure("lake-manifest.json does not pin LeanCFrontend once")
    return sha256(os.path.join(PKG, "lean.json")), revs[0], toolchain


def selected_prefix(toolchain):
    """The prefix of the toolchain `lean` selects in the repository, which
    must be lean-toolchain's release (an ELAN_TOOLCHAIN override is not)."""
    release = toolchain.rsplit(":", 1)[-1].removeprefix("v")
    version = run(["lean", "--version"])
    if not re.match(r"Lean \(version " + re.escape(release) + r"[,)]", version):
        raise Failure(f"lean selects another toolchain than lean-toolchain's {toolchain}: {version.strip()}")
    return run(["lean", "--print-prefix"]).strip()


def header_text(src_sha, man_sha, rev, toolchain, heads):
    return f"""Source: {src_sha}  {PKG_REL}/src/{SRC}
Manifest: {man_sha}  {PKG_REL}/lean.json
Frontend: {rev}
Toolchain: {toolchain}
System headers: {len(heads)}
""" + "\n".join(f"    {d:64}  {p}" for p, d in heads)


def generate(tool, dirs, inputs, lean_string):
    """The module's text, from a fresh elaboration."""
    man_sha, rev, toolchain = inputs
    env = {k: v for k, v in os.environ.items() if k != "CFRONTEND_ROOTS"}
    with tempfile.TemporaryDirectory() as tmp:
        pkg = os.path.join(tmp, "pkg")
        shutil.copytree(PKG, pkg)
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
        files = run([tool, "--system-files", manifest, out + ".record.json"], env=env).split()
    if not files:
        raise Failure("the unit has no system files")
    reads = {}
    for e in record.get("events", []):
        if isinstance(e, dict) and "read" in e and "sha256" in e:
            reads.setdefault(e["read"], e["sha256"])
    src_sha = reads.get(f"src/{SRC}")
    if src_sha is None:
        raise Failure(f"the pinned record has no read of src/{SRC}")
    heads = []
    for p in files:
        root = p.partition("/")[0]
        if root == "frontend":
            heads.append((p, FRONTEND_HEADER))
        elif root in MACHINE and p in reads:
            heads.append((p, reads[p]))
        else:
            raise Failure(f"the system file {p} is in no machine root, or the pinned record has no read of it")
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

""" + header_text(src_sha, man_sha, rev, toolchain, heads) + """
-/

namespace IntakeLeanH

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
    lines = text.splitlines()
    got = {}
    for k, rx in INPUT.items():
        ms = [m for m in map(rx.match, lines) if m]
        if len(ms) != 1 or sum(l.startswith(k + ":") for l in lines) != 1:
            raise Failure(f"{OUT_REL}: the header does not name its {k.lower()} once")
        got[k] = ms[0].group(1)
    counts = [i for i, l in enumerate(lines) if l.startswith("System headers:")]
    if len(counts) != 1 or not COUNT.match(lines[counts[0]]):
        raise Failure(f"{OUT_REL}: the header does not give its count of system headers once")
    n = int(COUNT.match(lines[counts[0]]).group(1))
    block = lines[counts[0] + 1:counts[0] + 1 + n]
    heads = []
    for l in block:
        m = HEAD.match(l)
        if not m:
            raise Failure(f"{OUT_REL}: the header has {n} system headers but a malformed line: {l!r}")
        heads.append((m.group(2), m.group(1)))
    if counts[0] + 1 + n >= len(lines) or lines[counts[0] + 1 + n] != "-/":
        raise Failure(f"{OUT_REL}: the header's list of system headers is not {n} lines")
    sf = re.search(r"^def systemFiles : List String :=\n  \[(.*?)\]$", text, re.M | re.S)
    if not sf:
        raise Failure(f"{OUT_REL}: no systemFiles list")
    names = [ast.lean_unstring(x.strip()) for x in sf.group(1).split(",")]
    if None in names or names != [p for p, _ in heads] or len(set(names)) != len(names):
        raise Failure(f"{OUT_REL}: the header's system headers are not its systemFiles, in order and once each")
    for p, d in heads:
        root = p.partition("/")[0]
        if (root == "frontend") != (d is None) or root not in MACHINE + ("frontend",):
            raise Failure(f"{OUT_REL}: the header's line for {p} is not of its root's kind")
    return got, heads


def check(a, ast):
    try:
        with open(OUT) as f:
            committed = f.read()
    except OSError as e:
        raise Failure(f"cannot read {OUT_REL}: {e}")
    got, heads = committed_header(committed, ast)
    man_sha, rev, toolchain = inputs = repo_inputs()
    now = {"Source": sha256(os.path.join(PKG, "src", SRC)), "Manifest": man_sha, "Frontend": rev, "Toolchain": toolchain}
    for k in INPUT:
        if got[k] != now[k]:
            raise Failure(f"{OUT_REL} names the {k.lower()} {got[k]}, the checkout's is {now[k]}: regenerate it")
    prefix = selected_prefix(toolchain)
    dirs = {"lean": os.path.join(prefix, "include"), "clang": os.path.join(prefix, "include", "clang"),
            "usr": "/usr/include"}
    for p, d in heads:
        if d is None:
            continue
        root, _, rest = p.partition("/")
        disk = os.path.join(dirs[root], rest)
        if not os.path.isfile(disk):
            return f"SKIP intake-lean-h: {p} ({disk}) is not on this host"
        if sha256(disk) != d:
            return f"SKIP intake-lean-h: {p} ({disk}) has other bytes than the module was generated from"
    text, _ = generate(a.fixture_tool, dirs, inputs, ast.lean_string)
    if text != committed:
        raise Failure(f"{OUT_REL} is not what the fixture gives now: regenerate it with scripts/intake-lean-h.py")
    return f"PASS intake-lean-h: {OUT_REL} is what the fixture gives now"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fixture-tool", default=os.path.join(REPO, ".lake", "build", "bin", "vcc-frozen-fixture"))
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args()
    if a.check:
        try:
            print(check(a, theorem_ast()))
        except (Failure, OSError, ValueError, KeyError) as e:
            print(f"FAIL intake-lean-h: {e}")
            sys.exit(1)
        return
    try:
        ast = theorem_ast()
        inputs = repo_inputs()
        prefix = selected_prefix(inputs[2])
        dirs = {"lean": os.path.join(prefix, "include"), "clang": os.path.join(prefix, "include", "clang"),
                "usr": "/usr/include"}
        text, n = generate(a.fixture_tool, dirs, inputs, ast.lean_string)
        # Written beside the module, then moved over it: an interrupted run
        # leaves the committed module whole.
        tmp = OUT + ".tmp"
        with open(tmp, "w") as f:
            f.write(text)
        os.replace(tmp, OUT)
    except (Failure, OSError, ValueError, KeyError) as e:
        sys.exit(f"intake-lean-h.py: {e}")
    print(f"wrote {OUT_REL}: {n} system files")


if __name__ == "__main__":
    main()
