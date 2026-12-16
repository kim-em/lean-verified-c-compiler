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
  -- Mode-sensitive: in C17 mode the trigraph `??/` splices the comment.
  match (← c17 "tests/regalloc/c17/trigraph.c").bind VerifiedCC.Backend.X64.RegallocTests.allocAsm with
  | .error e => throw (IO.userError s!"tests/regalloc/c17/trigraph.c: {e}")
  | .ok s => IO.FS.writeFile s!"{dir}/tri.s" s
EOF
TMPDIR="$work" lake env lean --run "$work/Main.lean" "$work"
# Allocated code from C, run: values live across external calls, the
# calls' results used. The host compiler's build is the reference.
as --fatal-warnings "$work/call.s" -o "$work/call.o"
as --fatal-warnings "$work/mx.s" -o "$work/mx.o"
gcc -no-pie -o "$work/call" tests/regalloc/host/call-main.c "$work/call.o" "$work/mx.o"
gcc -O0 -o "$work/call-ref" tests/regalloc/host/call-main.c tests/regalloc/call.c tests/regalloc/host/mx-ref.c
# Bounded: a clobbered loop counter must fail the test, not hang it.
timeout 10 "$work/call" > "$work/call.out" || { echo "regalloc corpus: the allocated program failed or timed out (exit $?)" >&2; exit 1; }
timeout 10 "$work/call-ref" > "$work/call-ref.out"
diff -u "$work/call-ref.out" "$work/call.out"
# The trigraph program, in C17 mode, against GCC in C17 mode (trigraphs
# on): the result shows which line the splice joined and __LINE__.
as --fatal-warnings "$work/tri.s" -o "$work/tri.o"
gcc -no-pie -o "$work/tri" tests/regalloc/host/tri-main.c "$work/tri.o"
gcc -std=c17 -O0 -o "$work/tri-ref" tests/regalloc/host/tri-main.c tests/regalloc/c17/trigraph.c
timeout 10 "$work/tri" > "$work/tri.out" || { echo "regalloc corpus: the trigraph program failed or timed out" >&2; exit 1; }
timeout 10 "$work/tri-ref" > "$work/tri-ref.out"
diff -u "$work/tri-ref.out" "$work/tri.out"
grep -qx '2 15' "$work/tri.out" || { echo "regalloc corpus: trigraph.c: expected g() = 2 and __LINE__ = 15, got $(cat "$work/tri.out")" >&2; exit 1; }
echo "regalloc corpus: tests/regalloc/call.c, c17/trigraph.c and RegallocTests.mxUnit, allocated, run as the host builds do"
