#!/usr/bin/env bash
# Emission smoke test (lane E): print the hand-built Mx unit of
# VerifiedCC/Proof/Emit/Tests.lean, assemble it with GNU as, check that
# every instruction starts where the model says (the sizes the encoder
# gives are the assembler's: no relaxation), link it with a C driver
# and compare the output.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd); cd "$root"
work=$(mktemp -d "${TMPDIR:-/tmp}/emit-smoke.XXXXXX")
trap 'rm -rf "$work"' EXIT
LAKE_ARTIFACT_CACHE=false lake build VerifiedCC.Proof.Emit.Smoke >/dev/null
printf 'import VerifiedCC.Proof.Emit.Smoke\ndef main (a : List String) : IO Unit := VerifiedCC.Proof.Emit.Smoke.run a\n' > "$work/Main.lean"
lake env lean --run "$work/Main.lean" "$work"
as --fatal-warnings "$work/unit1.s" -o "$work/unit1.o"
objdump -dw --section=.text "$work/unit1.o" |
  sed -n 's/^ *\([0-9a-f]\+\):\t.*/\1/p' > "$work/as.offsets"
if ! diff -q "$work/unit1.offsets" "$work/as.offsets" >/dev/null; then
  echo "emit smoke: instruction boundaries differ from the model" >&2
  diff "$work/unit1.offsets" "$work/as.offsets" | head >&2
  exit 1
fi
gcc -no-pie -o "$work/h" tests/emit/harness.c "$work/unit1.o"
"$work/h" > "$work/out.txt"
diff -u tests/emit/expected.txt "$work/out.txt"
# The same unit in a PIE (docs/design/CODE-MODELS.md, section 1): its
# read-only table of addresses is emitted in `.data`, so its
# R_X86_64_RELATIVE relocations need no text relocation.
gcc -fPIE -pie -Wl,-z,now -o "$work/h-pie" tests/emit/harness.c "$work/unit1.o" 2>"$work/pie.err"
if [ -s "$work/pie.err" ]; then cat "$work/pie.err" >&2; exit 1; fi
readelf -h "$work/h-pie" > "$work/pie.h"
grep -q "Type: *DYN" "$work/pie.h" || { echo "emit smoke: the PIE is not ET_DYN" >&2; exit 1; }
readelf -d "$work/h-pie" > "$work/pie.d"
if grep -q TEXTREL "$work/pie.d"; then echo "emit smoke: the PIE has a text relocation" >&2; exit 1; fi
"$work/h-pie" > "$work/out-pie.txt"
diff -u tests/emit/expected.txt "$work/out-pie.txt"
echo "emit smoke: ok ($(wc -l < "$work/unit1.offsets") instructions)"
