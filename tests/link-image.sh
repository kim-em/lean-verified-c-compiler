#!/usr/bin/env bash
# The linked-image check end to end (PLAN.md, *Testing*, item 6):
# registered units (VerifiedCC/Target/ImageUnits.lean) printed by
# `lean-cc --emit-unit`, assembled with `as`, linked with `ld` together with
# foreign components (a gcc-compiled C function and a startup file), read
# back and checked by `lean-cc --check-image` (with the asm library's
# decoder and objdump, the independent disassembler, reading the code
# back); then corrupted images, and wrong disassemblers, must be rejected,
# each for its reason. Assumes `lake build` has been run.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cc="$root/.lake/build/bin/lean-cc"
src="$root/tests/link-image"
out="$root/tests/out/link-image"
rm -rf "$out"; mkdir -p "$out"
pass() { echo "PASS link-image: $1"; }
fail() { echo "FAIL link-image: $1"; }
check() { "$cc" --check-image="$1" --unit=demo --unit=aux --foreign=helper:1 "${@:2}"; }

"$cc" --emit-unit=demo -o "$out/demo.s" && "$cc" --emit-unit=aux -o "$out/aux.s" \
  && "$cc" --emit-unit=demoPlt -o "$out/demoPlt.s" \
  && pass "units print as assembly the asm library's checker accepts" || fail "--emit-unit"
as "$src/start.s" -o "$out/start.o" && as "$out/demo.s" -o "$out/demo.o" && as "$out/aux.s" -o "$out/aux.o" \
  && as "$out/demoPlt.s" -o "$out/demoPlt.o" \
  && gcc -c -O2 -fno-pic -fno-asynchronous-unwind-tables "$src/helper.c" -o "$out/helper.o" \
  || fail "assemble and compile"
ld -static --emit-relocs "$out/start.o" "$out/demo.o" "$out/aux.o" "$out/helper.o" -o "$out/a.out" \
  || fail "ld --emit-relocs"
ld -static "$out/start.o" "$out/demo.o" "$out/aux.o" "$out/helper.o" -o "$out/norelocs" || fail "ld"
ld -static -s "$out/start.o" "$out/demo.o" "$out/aux.o" "$out/helper.o" -o "$out/stripped" || fail "ld -s"
ld -static --emit-relocs "$out/start.o" "$out/demoPlt.o" "$out/aux.o" "$out/helper.o" -o "$out/plt" || fail "ld (plt)"

if check "$out/a.out" 2>"$out/err"; then pass "the linked image (relocations kept) passes"
else fail "the linked image must pass: $(head -5 "$out/err")"; fi
if check "$out/norelocs" 2>"$out/err"; then pass "the linked image without relocations passes"
else fail "the image without relocations must pass: $(head -5 "$out/err")"; fi
"$out/a.out"; rc=$?
[ "$rc" -lt 128 ] && pass "the linked image runs (exit $rc)" || fail "the linked image crashed ($rc)"

# Must be rejected: name, the problem's text, then the lean-cc arguments.
reject() {
  local name=$1 want=$2; shift 2
  if "$@" 2>"$out/err" >/dev/null; then fail "$name: accepted"
  elif grep -qF -- "$want" "$out/err"; then pass "$name: rejected ($want)"
  else fail "$name: wrong reason: $(head -3 "$out/err")"; fi
}
corrupt() { python3 -I "$src/corrupt.py" "$out/a.out" "$out/$1" "${@:2}"; }

corrupt code1 code main 6 && reject "flipped byte in our call" "image: VerifiedCC.Target.LinkCheck.ImageError.code" check "$out/code1"
reject "flipped byte in our call (the decoder)" "decoder at 0x" check "$out/code1"
reject "flipped byte in our call (objdump)" "independent disassembler at 0x" check "$out/code1"
corrupt code2 code main 15 && reject "flipped byte in our load's displacement" "ImageError.code" check "$out/code2"
corrupt data2 code limit 2 && reject "flipped byte in our .long word" "ImageError.data" check "$out/data2"
corrupt data1 code counter 1 && reject "flipped byte in our .data word" "ImageError.data" check "$out/data1"
corrupt ro1 code msg 0 && reject "flipped byte in our .rodata" "ImageError.data" check "$out/ro1"
corrupt sym1 symval limit 4 && reject "wrong value of our symbol limit" 'ImageError.symbol "limit"' check "$out/sym1"
corrupt sym4 symval buf 8 && reject "wrong value of the anchor buf" "ImageError.piece" check "$out/sym4"
corrupt sym2 symval helper 1 && reject "wrong value of the foreign symbol helper" "ImageError.code" check "$out/sym2"
corrupt sym3 symval main 4 && reject "wrong value of the anchor main" "LinkError.layout" check "$out/sym3"
corrupt ovl overlap .rodata .data && reject "overlapping segments" "overlap" check "$out/ovl"
corrupt segw segw .rodata && reject "writable .rodata (segment)" 'ImageError.outside ".rodata"' check "$out/segw"
corrupt secw secw .rodata && reject "writable .rodata (section flag)" 'ImageError.outside ".rodata"' check "$out/secw"
corrupt textw segw .text && reject "writable .text" 'ImageError.writeExec ".text"' check "$out/textw"
corrupt trunc truncate 1000 && reject "truncated file" "end beyond the file" check "$out/trunc"
reject "stripped image" "no symbol table" check "$out/stripped"
reject "undeclared foreign function" 'LinkError.noArity "helper"' "$cc" --check-image="$out/a.out" --unit=demo --unit=aux
reject "call helper@PLT (a relocation modifier)" 'LinkError.modifier' "$cc" --check-image="$out/plt" --unit=demoPlt --unit=aux --foreign=helper:1
reject "declared foreign function the image lacks" "declared foreign function nosuch" check "$out/a.out" --foreign=nosuch:0
printf 'int main(void) { return 0; }\n' > "$out/dyn.c"; gcc "$out/dyn.c" -o "$out/dyn"
reject "dynamically linked executable" "unsupported" "$cc" --check-image="$out/dyn"
reject "not an ELF file" "bad magic" "$cc" --check-image="$src/helper.c"

# The independent disassembler must agree with the model: a wrong listing
# (one instruction's mnemonic, an operand, a branch target, an instruction
# missing, a boundary moved) or no disassembler at all fails the check.
fake() { FAKE_OBJDUMP_SED=$1 check "$out/a.out" --objdump="$src/fake-objdump.sh"; }
reject "objdump: wrong mnemonic" "independent disassembler at" fake 's/\tret *$/\tleave/'
reject "objdump: wrong register" "independent disassembler at" fake 's/,%rax  /,%rcx  /'
reject "objdump: wrong branch target" "independent disassembler at" fake 's/call   \([0-9a-f]*\) <aux>/call   401021 <aux>/'
reject "objdump: an instruction missing" "objdump starts no instruction here" fake '/<aux>$/d'
reject "objdump: a boundary moved" "objdump reads" fake 's/^\(  [0-9a-f]*:\)\tc3 \( *\tret\)/\1\tc3 00\2/'
reject "objdump: none" "cannot run" check "$out/a.out" --objdump=/nonexistent/objdump
if FAKE_OBJDUMP_SED='s/x/x/' check "$out/a.out" --objdump="$src/fake-objdump.sh" 2>"$out/err"; then
  pass "objdump through the wrapper unchanged: passes"
else fail "the unchanged wrapper must pass: $(head -3 "$out/err")"; fi
