#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# The register allocator's corpus test (RegallocTests.checkCorpus) run
# against the C sources of tests/intake/accept as they are now (the
# build does not track them, so the check is not part of the build).
# The sources that preprocessing could change are skipped and listed:
# the check parses without preprocessing. Then two programs
# compiled with the allocator are run against the host compiler's
# builds: tests/regalloc/call.c and RegallocTests.mxUnit. The build
# restores the artifacts from Lake's cache into .lake/build, where
# `lake env lean` reads them (LAKE_RESTORE_ARTIFACTS; the cache stays
# in use).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
work=$(mktemp -d "${TMPDIR:-/tmp}/regalloc-corpus.XXXXXX")
trap 'rm -rf "$work"' EXIT
LAKE_RESTORE_ARTIFACTS=true lake build VerifiedCC.Backend.X64.RegallocTests >/dev/null
cat > "$work/Main.lean" <<'EOF'
import VerifiedCC.Backend.X64.RegallocTests
def main (args : List String) : IO Unit := do
  let dir := args.headD "."
  let (checked, skipped) ← VerifiedCC.Backend.X64.RegallocTests.checkCorpus
  IO.println s!"regalloc corpus: ok ({checked.length} sources checked; skipped, as preprocessing could change them: {", ".intercalate skipped})"
  match VerifiedCC.Backend.X64.RegallocTests.allocAsm (← IO.FS.readFile "tests/regalloc/call.c") with
  | .error e => throw (IO.userError s!"tests/regalloc/call.c: {e}")
  | .ok s => IO.FS.writeFile s!"{dir}/call.s" s
  match VerifiedCC.Backend.X64.RegallocTests.mxAsm with
  | .error e => throw (IO.userError s!"RegallocTests.mxUnit: {e}")
  | .ok s => IO.FS.writeFile s!"{dir}/mx.s" s
EOF
TMPDIR="$work" lake env lean --run "$work/Main.lean" "$work"
# Allocated code from C, run: values live across external calls, the
# calls' results used. The host compiler's build is the reference.
as --fatal-warnings "$work/call.s" -o "$work/call.o"
as --fatal-warnings "$work/mx.s" -o "$work/mx.o"
gcc -no-pie -o "$work/call" tests/regalloc/call-main.c "$work/call.o" "$work/mx.o"
gcc -O0 -o "$work/call-ref" tests/regalloc/call-main.c tests/regalloc/call.c tests/regalloc/mx-ref.c
"$work/call" > "$work/call.out"
"$work/call-ref" > "$work/call-ref.out"
diff -u "$work/call-ref.out" "$work/call.out"
echo "regalloc corpus: tests/regalloc/call.c and RegallocTests.mxUnit, allocated, run as the host builds do"
