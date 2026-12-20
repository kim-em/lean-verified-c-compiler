# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/intake-lean-h.py: the lean.h unit of the kernel intake test
(tests/lean/IntakeLeanHTests.lean; issue #933), as Lean.

The unit is tests/intake/lean-h/src/fnv1a.c, which includes the Lean
toolchain's <lean/lean.h>, elaborated in the pinned environment of
tests/intake/lean-h/lean.json by vcc-frozen-fixture (the elaboration
include_c runs). The manifest's system roots are machine roots, bound
here in a scratch copy of the package (never in the checkout): `lean` to
the include directory of the repository's Lean toolchain (`lean
--print-prefix`), `clang` to its include/clang, and `usr` to
/usr/include. This script writes tests/lean/IntakeLeanHUnit.lean: the
program (the canonical encoding of the elaborated, pre-intake unit, as
`ast_document% "DOC"`, TrackerTheorems/Embed.lean) and its system files
(`Driver.FrozenIntake.systemFiles` of the pinned record, the
classification the frozen intake prunes by), with the SHA-256 of each
system file, since the program depends on the host's headers and the
toolchain's.

  intake-lean-h.py [--fixture-tool PATH] [--check]

The fixture tool defaults to .lake/build/bin/vcc-frozen-fixture
(`lake build vcc-frozen-fixture`). With --check, nothing is written: the
module is regenerated and compared with the committed one, and the result
is one line, PASS, FAIL (it differs, or a step fails: regenerate it) or
SKIP (a header the committed module lists, by its SHA-256, is missing or
other on this host, so its program cannot be reproduced here; the reason
is printed). A module whose source line is not the source's SHA-256 now
fails, before any SKIP: a change of the source fails on every host. Exit
status 1 on FAIL or if a step fails.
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
SRC = "fnv1a.c"
OUT = os.path.join(REPO, "tests", "lean", "IntakeLeanHUnit.lean")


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


def run(cmd, **kw):
    r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE, text=True, **kw)
    if r.returncode != 0:
        sys.exit(f"intake-lean-h.py: {' '.join(cmd)} failed ({r.returncode}): {r.stderr.strip()}")
    return r.stdout


HEADER = re.compile(r"^    ([0-9a-f]{64})  ((?:lean|clang|usr)/\S+)$")


def host_mismatch(dirs):
    """Why the committed module's listed headers are not this host's (a
    SKIP), or None if the comparison is to run: each is here with its
    listed SHA-256, or the module is unreadable or not of the source now,
    which the comparison fails."""
    try:
        with open(OUT) as f:
            committed = f.read()
    except OSError:
        return None
    src = f"Source: {sha256(os.path.join(PKG, 'src', SRC))}  tests/intake/lean-h/src/{SRC}"
    if src not in committed.splitlines():
        return None  # a changed source fails on every host
    listed = [m.groups() for m in map(HEADER.match, committed.splitlines()) if m]
    if not listed:
        return None  # the comparison fails on the module itself
    for sha, p in listed:
        root, _, rest = p.partition("/")
        disk = os.path.join(dirs[root], rest)
        if not os.path.isfile(disk):
            return f"{p} ({disk}) is not on this host"
        if sha256(disk) != sha:
            return f"{p} ({disk}) is not the header the module was generated from"
    return None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--fixture-tool", default=os.path.join(REPO, ".lake", "build", "bin", "vcc-frozen-fixture"))
    ap.add_argument("--check", action="store_true")
    a = ap.parse_args()
    lean_string = theorem_ast().lean_string
    prefix = run(["lean", "--print-prefix"], cwd=REPO).strip()
    with open(os.path.join(REPO, "lean-toolchain")) as f:
        toolchain = f.read().strip()
    dirs = {"lean": os.path.join(prefix, "include"), "clang": os.path.join(prefix, "include", "clang"),
            "usr": "/usr/include"}
    if a.check:
        why = host_mismatch(dirs)
        if why is not None:
            print(f"SKIP intake-lean-h: {why}")
            return
    with tempfile.TemporaryDirectory() as tmp:
        pkg = os.path.join(tmp, "pkg")
        shutil.copytree(PKG, pkg)
        manifest = os.path.join(pkg, "lean.json")
        with open(os.path.join(pkg, "lean.local.json"), "w") as f:
            json.dump({"format": "cfrontend/roots", "version": 1, "roots": dirs}, f)
        out = os.path.join(tmp, "unit")
        run([a.fixture_tool, manifest, SRC, out])
        with open(out + ".ast.json") as f:
            doc = f.read()
        files = run([a.fixture_tool, "--system-files", manifest, out + ".record.json"]).split()
    if not files:
        sys.exit("intake-lean-h.py: the unit has no system files")
    heads = []
    for p in files:
        root, _, rest = p.partition("/")
        if root == "frontend":
            # The frontend's own header, pinned by its revision (lakefile.toml).
            heads.append(f"    {'(the frontend at its pinned revision)':64}  {p}")
            continue
        if root not in dirs:
            sys.exit(f"intake-lean-h.py: the system file {p} is in no machine root")
        heads.append(f"    {sha256(os.path.join(dirs[root], rest))}  {p}")
    src_sha = sha256(os.path.join(PKG, "src", SRC))
    text = f"""/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Embed

/-!
# The lean.h unit (generated; do not edit)

Written by `scripts/intake-lean-h.py`, for the kernel intake test
(`IntakeLeanHTests`, issue #933). `program` is the elaborated unit, before
the intake, of `tests/intake/lean-h/src/fnv1a.c` in the pinned environment
of `tests/intake/lean-h/lean.json` (`vcc-frozen-fixture`), and
`systemFiles` its system files (`Driver.FrozenIntake.systemFiles` of the
pinned record). It depends on the source, the toolchain's `<lean/lean.h>`
and the host's headers:

Source: {src_sha}  tests/intake/lean-h/src/{SRC}
Toolchain: {toolchain}
System headers: {len(files)}
""" + "\n".join(heads) + """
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
"""
    if a.check:
        try:
            with open(OUT) as f:
                same = f.read() == text
        except OSError:
            same = False
        if same:
            print(f"PASS intake-lean-h: {os.path.relpath(OUT, REPO)} is what the fixture gives on this host")
            return
        print(f"FAIL intake-lean-h: {os.path.relpath(OUT, REPO)} is not what the fixture gives on this host "
              "(regenerate it with scripts/intake-lean-h.py)")
        sys.exit(1)
    os.makedirs(os.path.dirname(OUT), exist_ok=True)
    with open(OUT, "w") as f:
        f.write(text)
    print(f"wrote {os.path.relpath(OUT, REPO)}: {len(files)} system files")


if __name__ == "__main__":
    main()
