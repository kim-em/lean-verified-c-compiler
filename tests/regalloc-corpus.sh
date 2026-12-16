#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# The register allocator's corpus test (RegallocTests.checkCorpus) run
# against the C sources of tests/intake/accept as they are now (the
# build does not track them, so the check is not part of the build).
# The sources with an #include are skipped and listed: the check parses
# without preprocessing. The module is built without Lake's artifact
# cache because `lake env lean` reads the .olean files from .lake/build
# (as in scripts/statement-deps.sh).
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
work=$(mktemp -d "${TMPDIR:-/tmp}/regalloc-corpus.XXXXXX")
trap 'rm -rf "$work"' EXIT
LAKE_ARTIFACT_CACHE=false lake build VerifiedCC.Backend.X64.RegallocTests >/dev/null
cat > "$work/Main.lean" <<'EOF'
import VerifiedCC.Backend.X64.RegallocTests
def main : IO Unit := do
  let (checked, skipped) ← VerifiedCC.Backend.X64.RegallocTests.checkCorpus
  IO.println s!"regalloc corpus: ok ({checked.length} sources checked; skipped, with an #include: {", ".intercalate skipped})"
  match VerifiedCC.Backend.X64.RegallocTests.allocAsm (← IO.FS.readFile "tests/regalloc/call.c") with
  | .error e => throw (IO.userError s!"tests/regalloc/call.c: {e}")
  | .ok s => IO.FS.writeFile "WORK/call.s" s
EOF
sed -i "s|WORK|$work|" "$work/Main.lean"
TMPDIR="$work" lake env lean --run "$work/Main.lean"
# Allocated code from C, run: values live across external calls, the
# calls' results used. The host compiler's build is the reference.
as --fatal-warnings "$work/call.s" -o "$work/call.o"
gcc -no-pie -o "$work/call" tests/regalloc/call-main.c "$work/call.o"
gcc -O0 -o "$work/call-ref" tests/regalloc/call-main.c tests/regalloc/call.c
"$work/call" > "$work/call.out"
"$work/call-ref" > "$work/call-ref.out"
diff -u "$work/call-ref.out" "$work/call.out"
echo "regalloc corpus: tests/regalloc/call.c, allocated, runs as the host build does"
