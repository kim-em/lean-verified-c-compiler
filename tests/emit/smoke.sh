#!/usr/bin/env bash
# Emission smoke test (lane E): print the hand-built Mx units of
# VerifiedCC/Proof/Emit/Tests.lean, assemble it with GNU as, check that
# every instruction starts where the model says (the sizes the encoder
# gives are the assembler's: no relaxation), link it with a C driver
# and compare the output.
set -euo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd); cd "$root"
work=$(mktemp -d "${TMPDIR:-/tmp}/emit-smoke.XXXXXX")
trap 'rm -rf "$work"' EXIT
LAKE_RESTORE_ARTIFACTS=true lake build VerifiedCC.Proof.Emit.Smoke >/dev/null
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
# readelf and nm in the C locale: their output is parsed.
LC_ALL=C readelf -h "$work/h-pie" > "$work/pie.h"
grep -q "Type: *DYN" "$work/pie.h" || { echo "emit smoke: the PIE is not ET_DYN" >&2; exit 1; }
LC_ALL=C readelf -d "$work/h-pie" > "$work/pie.d"
if grep -q -e TEXTREL -e RELR "$work/pie.d"; then
  echo "emit smoke: the PIE has a text relocation or packed relative relocations (DT_RELR)" >&2; exit 1
fi
# The table's two address words are R_X86_64_RELATIVE relocations.
tbl=$(LC_ALL=C nm "$work/h-pie" | awk '$3 == "table" { print $1 }')
LC_ALL=C readelf -rW "$work/h-pie" > "$work/pie.r"
for off in 0 8; do
  a=$(printf '%016x' $((0x$tbl + off)))
  grep -q "^$a .*R_X86_64_RELATIVE" "$work/pie.r" \
    || { echo "emit smoke: table+$off has no R_X86_64_RELATIVE relocation" >&2; exit 1; }
done
"$work/h-pie" > "$work/out-pie.txt"
diff -u tests/emit/expected.txt "$work/out-pie.txt"
# The same functions after register allocation (unit1a: registers whose
# lives do not overlap share a colour, so a spill slot): same driver,
# same output.
as --fatal-warnings "$work/unit1a.s" -o "$work/unit1a.o"
objdump -dw --section=.text "$work/unit1a.o" |
  sed -n 's/^ *\([0-9a-f]\+\):\t.*/\1/p' > "$work/as-a.offsets"
if ! diff -q "$work/unit1a.offsets" "$work/as-a.offsets" >/dev/null; then
  echo "emit smoke: unit1a: instruction boundaries differ from the model" >&2
  diff "$work/unit1a.offsets" "$work/as-a.offsets" | head >&2
  exit 1
fi
gcc -no-pie -o "$work/h-a" tests/emit/harness.c "$work/unit1a.o"
# Bounded: an allocation that clobbers a loop counter must fail, not hang.
timeout 10 "$work/h-a" > "$work/out-a.txt" || { echo "emit smoke: the allocated unit failed or timed out (exit $?)" >&2; exit 1; }
diff -u tests/emit/expected.txt "$work/out-a.txt"
# The original functions placed by `place` without allocation or
# destruction (unit1p): register homes on edges that still carry
# arguments, so emission's own edge moves read and write registers.
as --fatal-warnings "$work/unit1p.s" -o "$work/unit1p.o"
objdump -dw --section=.text "$work/unit1p.o" |
  sed -n 's/^ *\([0-9a-f]\+\):\t.*/\1/p' > "$work/as-p.offsets"
if ! diff -q "$work/unit1p.offsets" "$work/as-p.offsets" >/dev/null; then
  echo "emit smoke: unit1p: instruction boundaries differ from the model" >&2
  diff "$work/unit1p.offsets" "$work/as-p.offsets" | head >&2
  exit 1
fi
gcc -no-pie -o "$work/h-p" tests/emit/harness.c "$work/unit1p.o"
timeout 10 "$work/h-p" > "$work/out-p.txt" || { echo "emit smoke: the placed unit failed or timed out (exit $?)" >&2; exit 1; }
diff -u tests/emit/expected.txt "$work/out-p.txt"
# Registers shared across a call (Tests.regsUnit under the explicit
# assignments Tests.regsAl): the caller's value in rbx survives the
# callee's own use of rbx, and a foreign caller's rbx, r12 and r13 survive
# the outer call, and all six allocatable registers survive a call of
# regsSix, which uses every one (regs-shim.s puts sentinels there); and
# regsViaCb's rbx survives a foreign callee (regs_cb) that uses rbx and
# calls back into compiled code, whose own rbx survives the callback.
as --fatal-warnings "$work/regs.s" -o "$work/regs.o"
objdump -dw --section=.text "$work/regs.o" |
  sed -n 's/^ *\([0-9a-f]\+\):\t.*/\1/p' > "$work/as-r.offsets"
if ! diff -q "$work/regs.offsets" "$work/as-r.offsets" >/dev/null; then
  echo "emit smoke: regs: instruction boundaries differ from the model" >&2
  diff "$work/regs.offsets" "$work/as-r.offsets" | head >&2
  exit 1
fi
as --fatal-warnings tests/emit/regs-shim.s -o "$work/regs-shim.o"
gcc -no-pie -o "$work/h-r" tests/emit/regs-harness.c "$work/regs.o" "$work/regs-shim.o"
timeout 10 "$work/h-r" > "$work/out-r.txt" || { echo "emit smoke: the register fixture failed or timed out (exit $?)" >&2; exit 1; }
diff -u tests/emit/regs-expected.txt "$work/out-r.txt"
# One result line, then the completion trailer tests/run.sh checks (#773).
echo "PASS emit smoke: ok ($(wc -l < "$work/unit1.offsets") instructions; allocated: $(wc -l < "$work/unit1a.offsets"); placed: $(wc -l < "$work/unit1p.offsets"); registers: $(wc -l < "$work/regs.offsets"))"
# The scratch directory is removed first: the trailer is the last line.
trap - EXIT; rm -rf -- "$work"
echo "emit smoke: 1 results"
