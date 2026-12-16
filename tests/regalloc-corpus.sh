#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# The register allocator's corpus test (RegallocTests.checkCorpus) run
# against the C sources of tests/intake/accept and tests/regalloc as
# they are now (the
# build does not track them, so the check is not part of the build).
# The sources are preprocessed and taken in by the driver's own path
# (Driver.frontendSlice), so the check sees what lean-cc compiles. Then two programs
# compiled with the allocator are run against the host compiler's
# builds: tests/regalloc/call.c and RegallocTests.mxUnit. The build
# restores the artifacts from Lake's cache into .lake/build, where
# `lake env lean` reads them (LAKE_RESTORE_ARTIFACTS; the cache stays
# in use).
set -euo pipefail
unset CDPATH   # `cd` would print the directory it found through CDPATH
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
work=$(mktemp -d "${TMPDIR:-/tmp}/regalloc-corpus.XXXXXX")
trap 'rm -rf "$work"' EXIT
LAKE_RESTORE_ARTIFACTS=true lake build VerifiedCC.Backend.X64.RegallocTests Driver.Frontend >/dev/null
cat > "$work/Main.lean" <<'EOF'
import VerifiedCC.Backend.X64.RegallocTests
import Driver.Frontend
def loadWith (o : Driver.Options) (p : System.FilePath) : IO (Except String CFrontend.Ast.Program) :=
  match Driver.frontendOptions o with
  | .error e => return .error e
  | .ok fo => Driver.frontendSlice fo p.toString
def load := loadWith {}
def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  let checked ← VerifiedCC.Backend.X64.RegallocTests.checkCorpus load
  -- The ISO splice, in strict C17 mode too.
  let c17 := loadWith { std := some "c17" }
  let iso ← VerifiedCC.Backend.X64.RegallocTests.checkCorpus c17 ["tests/regalloc/iso", "tests/regalloc/c17"] (saves := false)
  IO.println s!"regalloc corpus: ok ({checked.length} sources checked, preprocessed by the driver; {iso.length} also with -std=c17)"
  match (← load "tests/regalloc/call.c").bind VerifiedCC.Backend.X64.RegallocTests.allocAsm with
  | .error e => throw (IO.userError s!"tests/regalloc/call.c: {e}")
  | .ok s => IO.FS.writeFile s!"{dir}/call.s" s
  match VerifiedCC.Backend.X64.RegallocTests.mxAsm with
  | .error e => throw (IO.userError s!"RegallocTests.mxUnit: {e}")
  | .ok s => IO.FS.writeFile s!"{dir}/mx.s" s
  -- The preprocessing cases, each compiled in its mode (run below).
  for (name, mode, path) in [("pp-gnu", load, "tests/regalloc/pp-gnu.c"), ("pp-gnu-c17", c17, "tests/regalloc/pp-gnu.c"),
      ("pp-iso", load, "tests/regalloc/iso/pp-iso.c"), ("pp-iso-c17", c17, "tests/regalloc/iso/pp-iso.c"),
      ("tri", c17, "tests/regalloc/c17/trigraph.c"),
      ("tri2-gnu", load, "tests/regalloc/tri2.c"), ("tri2-c17", c17, "tests/regalloc/tri2.c")] do
    let prog ← mode path
    -- The checks on `use` are of the very unit emitted.
    match prog.bind VerifiedCC.Backend.X64.RegallocTests.allocUseAsm with
    | .error e => throw (IO.userError s!"{path} ({name}): {e}")
    | .ok s => IO.FS.writeFile s!"{dir}/{name}.s" s
EOF
TMPDIR="$work" lake env lean --run "$work/Main.lean" "$work"
# Allocated code from C, run: values live across external calls, the
# calls' results used. The host compiler's build is the reference.
as --fatal-warnings "$work/call.s" -o "$work/call.o"
as --fatal-warnings "$work/mx.s" -o "$work/mx.o"
gcc -no-pie -o "$work/call" tests/regalloc/host/call-main.c "$work/call.o" "$work/mx.o"
gcc -std=gnu17 -O0 -o "$work/call-ref" tests/regalloc/host/call-main.c tests/regalloc/call.c tests/regalloc/host/mx-ref.c
# Bounded: a clobbered loop counter must fail the test, not hang it.
timeout 10 "$work/call" > "$work/call.out" || { echo "regalloc corpus: the allocated program failed or timed out (exit $?)" >&2; exit 1; }
timeout 10 "$work/call-ref" > "$work/call-ref.out"
diff -u "$work/call-ref.out" "$work/call.out"
# The preprocessing cases, each in its mode, run against the expected
# g(), __LINE__ (the presumed line number) and use(5) = 15 + g() +
# line(), which keeps 3x in a register across both calls (checked on
# the allocated code that is assembled, `allocUseAsm`, which also checks
# that the allocation reuses a register, and so a spill slot) (the values follow from
# C17 and the frontend's documented choices, see each fixture), and
# cross-checked against GCC in the same mode, named explicitly (the
# driver's default is gnu17, and GCC's own default differs between
# versions): gnu17, trigraphs ignored; c17, trigraphs on.
while IFS='|' read -r name std src want; do
  as --fatal-warnings "$work/$name.s" -o "$work/$name.o"
  gcc -no-pie -o "$work/$name" tests/regalloc/host/tri-main.c "$work/$name.o"
  gcc $std -O0 -w -o "$work/$name-ref" tests/regalloc/host/tri-main.c "$src"
  timeout 10 "$work/$name" > "$work/$name.out" || { echo "regalloc corpus: $name failed or timed out" >&2; exit 1; }
  timeout 10 "$work/$name-ref" > "$work/$name-ref.out"
  diff -u "$work/$name-ref.out" "$work/$name.out"
  [ "$(cat "$work/$name.out")" = "$want" ] || { echo "regalloc corpus: $name: expected '$want', got '$(cat "$work/$name.out")'" >&2; exit 1; }
done <<'CASES'
pp-gnu|-std=gnu17|tests/regalloc/pp-gnu.c|2 20 37
pp-gnu-c17|-std=c17|tests/regalloc/pp-gnu.c|2 20 37
pp-iso|-std=gnu17|tests/regalloc/iso/pp-iso.c|2 15 32
pp-iso-c17|-std=c17|tests/regalloc/iso/pp-iso.c|2 15 32
tri|-std=c17|tests/regalloc/c17/trigraph.c|2 15 32
tri2-gnu|-std=gnu17|tests/regalloc/tri2.c|2 18 35
tri2-c17|-std=c17|tests/regalloc/tri2.c|1 18 34
CASES
# The ISO fixtures use no GNU extension: GCC in strict C17 refuses any
# (`-std=c17` alone selects C17's preprocessing, not strictness).
# pp-gnu.c, with its backslash-space-newline, is the deliberate
# extension case and is not checked here.
for src in tests/regalloc/iso/*.c tests/regalloc/c17/*.c; do
  gcc -std=c17 -pedantic-errors -fsyntax-only "$src" || { echo "regalloc corpus: $src is not strict C17" >&2; exit 1; }
done
echo "regalloc corpus: tests/regalloc/call.c, the seven preprocessing cases and RegallocTests.mxUnit, allocated, run as the host builds do"
