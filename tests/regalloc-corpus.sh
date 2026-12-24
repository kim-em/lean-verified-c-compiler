#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# The register allocator's corpus test (RegallocTests.checkCorpus) run
# against the C sources of tests/intake/accept and tests/regalloc as
# they are now (the
# build does not track them, so the check is not part of the build).
# The sources are preprocessed and taken in by the driver's own path
# (Driver.frontendSlice), so the check sees what lean-cc compiles. Then
# programs compiled with the allocator are run against the host
# compiler's builds: tests/regalloc/call.c through Compile.compileUnit
# (RegallocTests.allocAsm, the production path), the preprocessing
# cases (RegallocTests.allocUseAsm, which checks that compileUnit gives
# the same assembly), RegallocTests.mxUnit allocated and destructed
# directly, DestructTests.dxUnit destructed with and without allocation, and
# tri2.c, cond-div.c, zero-agg.c (at -O0 and -O1), cond-ptr.c and cond-conv.c through the lean-cc executable. It prints the
# corpus totals, at -O1, of the spill slots before allocation, the
# distinct registers, the colours after, and the spill slots of the
# emitted functions under the actual placement (RegallocTests.FuncCounts). The build
# restores the artifacts from Lake's cache into .lake/build, where
# `lake env lean` reads them (LAKE_RESTORE_ARTIFACTS; the cache stays
# in use).
set -euo pipefail
unset CDPATH   # `cd` would print the directory it found through CDPATH
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
work=$(mktemp -d "${TMPDIR:-/tmp}/regalloc-corpus.XXXXXX")
trap 'rm -rf "$work"' EXIT
# Quiet on success; on failure (a failing #guard, say) Lake's output is
# the diagnostic, so it is printed.
if ! build_log=$(LAKE_RESTORE_ARTIFACTS=true lake build VerifiedCC.Backend.X64.RegallocTests VerifiedCC.Backend.X64.DestructTests Driver.Frontend lean-cc 2>&1); then
  printf '%s\n' "$build_log" >&2
  echo "regalloc corpus: the build failed" >&2
  exit 1
fi
cat > "$work/Main.lean" <<'EOF'
import VerifiedCC.Backend.X64.RegallocTests
import VerifiedCC.Backend.X64.DestructTests
import Driver.Frontend
def loadWith (o : Driver.Options) (p : System.FilePath) : IO (Except String LeanCFrontend.Ast.Program) :=
  match Driver.frontendOptions o with
  | .error e => return .error e
  | .ok fo => Driver.frontendSlice fo p.toString
def load := loadWith {}
def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  let (checked, counts) ← VerifiedCC.Backend.X64.RegallocTests.checkCorpus load
  -- The ISO splice, in strict C17 mode too.
  let c17 := loadWith { std := some "c17" }
  let (iso, _) ← VerifiedCC.Backend.X64.RegallocTests.checkCorpus c17 ["tests/regalloc/iso"] (saves := false)
  -- tests/regalloc/c17 is compiled in C17 mode only, so its counts join
  -- the totals (the ISO fixtures' are already in, from the default mode).
  let (only, onlyCounts) ← VerifiedCC.Backend.X64.RegallocTests.checkCorpus c17 ["tests/regalloc/c17"] (saves := false)
  IO.println s!"regalloc corpus: ok ({checked.length} sources checked, preprocessed by the driver; {iso.length} also with -std=c17; {only.length} with -std=c17 only)"
  -- The spill-slot savings (SSA.md section 5.6), summed over the
  -- functions of every source, each counted once.
  IO.println s!"regalloc corpus: {VerifiedCC.Backend.X64.RegallocTests.countTotals (counts ++ onlyCounts)}"
  match (← load "tests/regalloc/call.c").bind VerifiedCC.Backend.X64.RegallocTests.allocAsm with
  | .error e => throw (IO.userError s!"tests/regalloc/call.c: {e}")
  | .ok s => IO.FS.writeFile s!"{dir}/call.s" s
  match VerifiedCC.Backend.X64.RegallocTests.mxAsm with
  | .error e => throw (IO.userError s!"RegallocTests.mxUnit: {e}")
  | .ok s => IO.FS.writeFile s!"{dir}/mx.s" s
  -- SSA destruction's hand-built functions, directly and after allocation.
  match VerifiedCC.Backend.X64.DestructTests.dxAsm, VerifiedCC.Backend.X64.DestructTests.dxAllocAsm with
  | .ok s, .ok t => IO.FS.writeFile s!"{dir}/dx.s" s; IO.FS.writeFile s!"{dir}/dxra.s" t
  | .error e, _ | _, .error e => throw (IO.userError s!"DestructTests.dxUnit: {e}")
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
# Its summary lines (the sources checked, the allocator's totals) are
# notes, which tests/run.sh replays (#773).
TMPDIR="$work" lake env lean --run "$work/Main.lean" "$work" | sed 's/^regalloc corpus: /# regalloc corpus: /'
# Allocated code from C, run: values live across external calls, the
# calls' results used. The host compiler's build is the reference.
as --fatal-warnings "$work/call.s" -o "$work/call.o"
as --fatal-warnings "$work/mx.s" -o "$work/mx.o"
gcc -no-pie -o "$work/call" tests/regalloc/host/call-main.c "$work/call.o" "$work/mx.o"
gcc -std=gnu17 -O0 -DREF_BUILD -o "$work/call-ref" tests/regalloc/host/call-main.c tests/regalloc/call.c tests/regalloc/host/mx-ref.c
# Bounded: a clobbered loop counter must fail the test, not hang it.
timeout 10 "$work/call" > "$work/call.out" || { echo "regalloc corpus: the allocated program failed or timed out (exit $?)" >&2; exit 1; }
timeout 10 "$work/call-ref" > "$work/call-ref.out"
diff -u "$work/call-ref.out" "$work/call.out"
# SSA destruction (DestructTests.dxUnit): a back-edge swap through the
# scratch colour, an acyclic copy whose order matters, copies on one
# edge of a branch only and dropped self-moves; destructed directly and
# after allocation, run against the host build of the references.
as --fatal-warnings "$work/dx.s" -o "$work/dx.o"
as --fatal-warnings "$work/dxra.s" -o "$work/dxra.o"
gcc -no-pie -o "$work/dx" tests/regalloc/host/dx-main.c "$work/dx.o" "$work/dxra.o"
gcc -std=gnu17 -O0 -o "$work/dx-ref" tests/regalloc/host/dx-main.c tests/regalloc/host/dx-ref.c
timeout 10 "$work/dx" > "$work/dx.out" || { echo "regalloc corpus: the destructed program failed or timed out (exit $?)" >&2; exit 1; }
timeout 10 "$work/dx-ref" > "$work/dx-ref.out"
diff -u "$work/dx-ref.out" "$work/dx.out"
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
# The ISO fixtures: GCC in strict C17 (`-pedantic-errors`; `-std=c17`
# alone selects C17's preprocessing, not strictness) is a diagnostic
# check that catches most GNU constructs, not a proof that a fixture is
# ISO C17 only. It accepts, for one, a backslash followed by blanks at a
# line's end (the splice extension pp-gnu.c exercises deliberately), so
# the bytes are checked for that directly.
for src in tests/regalloc/iso/*.c tests/regalloc/c17/*.c; do
  gcc -std=c17 -pedantic-errors -fsyntax-only "$src" || { echo "regalloc corpus: $src is not strict C17" >&2; exit 1; }
  # The checks read the source with every CR made a line end: the
  # preprocessors take LF, CRLF and a lone CR as line endings, grep only
  # LF.
  if grep -nE '\\[[:blank:]]+$' <<<"$(tr '\r' '\n' < "$src")" >&2; then echo "regalloc corpus: $src has a backslash followed by blanks (the GNU splice)" >&2; exit 1; fi
  # And the trigraph `??/`, which phase 1 makes a backslash: a phase-2
  # splice needs the newline right after it too (C17 5.1.1.2).
  if grep -nE '\?\?/[[:blank:]]+$' <<<"$(tr '\r' '\n' < "$src")" >&2; then echo "regalloc corpus: $src has ??/ followed by blanks (the GNU splice)" >&2; exit 1; fi
done
grep -qE '\\[[:blank:]]+$' <<<"$(tr '\r' '\n' < tests/regalloc/pp-gnu.c)" || { echo "regalloc corpus: pp-gnu.c lost its backslash-blank-newline" >&2; exit 1; }
# tri2.c through the lean-cc executable, whose -std option selects the
# mode (above, the Lean main sets Driver.Options.std itself): with
# -std=c17 its trigraph is replaced and g() returns 1; in the default
# gnu17 it is not, and g() returns 2.
while IFS='|' read -r name opts want; do
  # shellcheck disable=SC2086
  .lake/build/bin/lean-cc $opts -c tests/regalloc/tri2.c -o "$work/$name.o"
  gcc -no-pie -o "$work/$name" tests/regalloc/host/tri-main.c "$work/$name.o"
  timeout 10 "$work/$name" > "$work/$name.out" || { echo "regalloc corpus: $name failed or timed out" >&2; exit 1; }
  [ "$(cat "$work/$name.out")" = "$want" ] || { echo "regalloc corpus: $name: expected '$want', got '$(cat "$work/$name.out")'" >&2; exit 1; }
done <<'CASES'
lcc-tri2-gnu||2 18 35
lcc-tri2-c17|-std=c17|1 18 34
CASES
# A conditional whose unselected arm would divide by zero, at d = 0 and
# d = 5 (cond-div.c; SSA.md section 10), through the lean-cc executable:
# only the selected arm may be evaluated (C17 6.5.15p4).
.lake/build/bin/lean-cc -c tests/regalloc/cond-div.c -o "$work/cond-div.o"
gcc -no-pie -o "$work/cond-div" tests/regalloc/host/cond-main.c "$work/cond-div.o"
timeout 10 "$work/cond-div" > "$work/cond-div.out" || { echo "regalloc corpus: cond-div failed or timed out (exit $?)" >&2; exit 1; }
[ "$(cat "$work/cond-div.out")" = "42 20" ] || { echo "regalloc corpus: cond-div: expected '42 20', got '$(cat "$work/cond-div.out")'" >&2; exit 1; }
# The loop that zeroes the rest of `int a[100] = {1};`, whose counter SSA
# construction makes a block parameter of the loop's head (zero-agg.c;
# SSA.md section 3.2), through the lean-cc executable.
.lake/build/bin/lean-cc -c tests/regalloc/zero-agg.c -o "$work/zero-agg.o"
gcc -no-pie -o "$work/zero-agg" tests/regalloc/host/agg-main.c "$work/zero-agg.o"
timeout 10 "$work/zero-agg" > "$work/zero-agg.out" || { echo "regalloc corpus: zero-agg failed or timed out (exit $?)" >&2; exit 1; }
[ "$(cat "$work/zero-agg.out")" = "0 10 11 6 6" ] || { echo "regalloc corpus: zero-agg: expected '0 10 11 6 6', got '$(cat "$work/zero-agg.out")'" >&2; exit 1; }
# And at -O1, where the loops' comparisons are selected as
# compare-and-branch (OPT.md section 3.3, B3), both outcomes taken.
.lake/build/bin/lean-cc -O1 -c tests/regalloc/zero-agg.c -o "$work/zero-agg1.o"
gcc -no-pie -o "$work/zero-agg1" tests/regalloc/host/agg-main.c "$work/zero-agg1.o"
timeout 10 "$work/zero-agg1" > "$work/zero-agg1.out" || { echo "regalloc corpus: zero-agg at -O1 failed or timed out (exit $?)" >&2; exit 1; }
[ "$(cat "$work/zero-agg1.out")" = "0 10 11 6 6" ] || { echo "regalloc corpus: zero-agg at -O1: expected '0 10 11 6 6', got '$(cat "$work/zero-agg1.out")'" >&2; exit 1; }
# Pointer-valued conditionals, their results pointer-typed block
# parameters: one written through at both outcomes, one with a null
# pointer constant arm, both outcomes (cond-ptr.c; C17 6.5.15p3 and p6),
# strict C17, through the lean-cc executable.
gcc -std=c17 -pedantic-errors -fsyntax-only tests/regalloc/cond-ptr.c || { echo "regalloc corpus: cond-ptr.c is not strict C17" >&2; exit 1; }
.lake/build/bin/lean-cc -std=c17 -c tests/regalloc/cond-ptr.c -o "$work/cond-ptr.o"
gcc -no-pie -o "$work/cond-ptr" tests/regalloc/host/condptr-main.c "$work/cond-ptr.o"
timeout 10 "$work/cond-ptr" > "$work/cond-ptr.out" || { echo "regalloc corpus: cond-ptr failed or timed out (exit $?)" >&2; exit 1; }
[ "$(cat "$work/cond-ptr.out")" = "42 41 7 -1" ] || { echo "regalloc corpus: cond-ptr: expected '42 41 7 -1', got '$(cat "$work/cond-ptr.out")'" >&2; exit 1; }
# A conditional whose operands are converted (`d ? -1 : 4294967299UL`, an
# unsigned long; C17 6.5.15p5), its result an unsigned long block
# parameter, both outcomes (cond-conv.c), strict C17, through the lean-cc
# executable.
gcc -std=c17 -pedantic-errors -fsyntax-only tests/regalloc/cond-conv.c || { echo "regalloc corpus: cond-conv.c is not strict C17" >&2; exit 1; }
.lake/build/bin/lean-cc -std=c17 -c tests/regalloc/cond-conv.c -o "$work/cond-conv.o"
gcc -no-pie -o "$work/cond-conv" tests/regalloc/host/condconv-main.c "$work/cond-conv.o"
timeout 10 "$work/cond-conv" > "$work/cond-conv.out" || { echo "regalloc corpus: cond-conv failed or timed out (exit $?)" >&2; exit 1; }
[ "$(cat "$work/cond-conv.out")" = "1 4294967299" ] || { echo "regalloc corpus: cond-conv: expected '1 4294967299', got '$(cat "$work/cond-conv.out")'" >&2; exit 1; }
# One result line, then the completion trailer tests/run.sh checks (#773).
echo "PASS regalloc corpus: tests/regalloc/call.c, the seven preprocessing cases, RegallocTests.mxUnit and DestructTests.dxUnit, allocated and destructed, run as the host builds do; tri2.c through lean-cc in both modes; cond-div.c (42 20), zero-agg.c (0 10 11 6 6, at -O0 and -O1), cond-ptr.c (42 41 7 -1) and cond-conv.c (1 4294967299), both -std=c17, through lean-cc"
# The scratch directory is removed first: the trailer is the last line.
trap - EXIT; rm -rf -- "$work"
echo "regalloc corpus: 1 results"
