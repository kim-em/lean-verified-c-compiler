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
rm -rf "$out"; mkdir -p "$out" "$out/stage-root"
nfail=0
# The completion trailer tests/run.sh checks (#649): each result line adds
# a byte to this file (from a subshell too), and the last line printed is
# "link-image: N results", N the number of result lines (each one line: a
# message's newlines become spaces).
results="$out/results.count"; : > "$results"
pass() { printf . >> "$results"; printf 'PASS link-image: %s\n' "${1//$'\n'/ }"; }
fail() { printf . >> "$results"; printf 'FAIL link-image: %s\n' "${1//$'\n'/ }"; nfail=$((nfail + 1)); }
skip() { printf . >> "$results"; printf 'SKIP link-image: %s\n' "${1//$'\n'/ }"; }
# has GREP-ARGS: grep -q of standard input that reads all of it (#58).
# Under pipefail, `PRODUCER | grep -q` fails with the producer's SIGPIPE
# (exit 141) when grep stops at a match while the producer still writes.
has() { local r; grep -q "$@"; r=$?; cat > /dev/null; return $r; }
check() { "$cc" --check-image="$1" --unit=demo --unit=aux --foreign=helper:1 "${@:2}"; }

"$cc" --emit-unit=demo -o "$out/demo.s" && "$cc" --emit-unit=aux -o "$out/aux.s" \
  && "$cc" --emit-unit=demoPlt -o "$out/demoPlt.s" && "$cc" --emit-unit=weakCall -o "$out/weakCall.s" \
  && "$cc" --emit-unit=demoOff -o "$out/demoOff.s" \
  && pass "units print as assembly the asm library's checker accepts" || fail "--emit-unit"
as "$src/start.s" -o "$out/start.o" && as "$out/demo.s" -o "$out/demo.o" && as "$out/aux.s" -o "$out/aux.o" \
  && as "$out/demoPlt.s" -o "$out/demoPlt.o" \
  && gcc -c -O2 -fno-pic -fno-asynchronous-unwind-tables "$src/helper.c" -o "$out/helper.o" \
  && gcc -c -O2 -fno-pic -fno-asynchronous-unwind-tables "$src/tally.c" -o "$out/tally.o" \
  && gcc -c -O2 -fno-pic -fno-asynchronous-unwind-tables "$src/alias.c" -o "$out/alias.o" \
  && gcc -c -O2 -fno-pic -fno-asynchronous-unwind-tables "$src/big.c" -o "$out/big.o" \
  && gcc -c -g -O2 -fno-pic -fno-asynchronous-unwind-tables "$src/helper.c" -o "$out/helper-g.o" \
  && as "$src/helper-notype.s" -o "$out/helper-notype.o" \
  && as "$out/weakCall.s" -o "$out/weakCall.o" && as "$src/wfn.s" -o "$out/wfn.o" \
  && as "$src/rofar.s" -o "$out/rofar.o" && as "$src/min.s" -o "$out/min.o" \
  && as "$src/wfn-data.s" -o "$out/wfn-data.o" && as "$src/wfn-weak.s" -o "$out/wfn-weak.o" \
  && as "$out/demoOff.s" -o "$out/demoOff.o" && as "$src/dbgvcc.s" -o "$out/dbgvcc.o" \
  || fail "assemble and compile"
ld -static --emit-relocs "$out/start.o" "$out/demo.o" "$out/aux.o" "$out/helper.o" -o "$out/a.out" \
  || fail "ld --emit-relocs"
ld -static "$out/start.o" "$out/demo.o" "$out/aux.o" "$out/helper.o" -o "$out/norelocs" || fail "ld"
ld -static -s "$out/start.o" "$out/demo.o" "$out/aux.o" "$out/helper.o" -o "$out/stripped" || fail "ld -s"
ld -static --emit-relocs "$out/start.o" "$out/demoPlt.o" "$out/aux.o" "$out/helper.o" -o "$out/plt" || fail "ld (plt)"
ld -static --emit-relocs "$out/start.o" "$out/demo.o" "$out/aux.o" "$out/helper.o" "$out/tally.o" -o "$out/tally" \
  || fail "ld (tally)"
ld -static --emit-relocs "$out/start.o" "$out/demo.o" "$out/aux.o" "$out/alias.o" -o "$out/alias" || fail "ld (alias)"
ld -static --emit-relocs "$out/start.o" "$out/demo.o" "$out/aux.o" "$out/helper.o" "$out/big.o" -o "$out/big" \
  || fail "ld (big)"
ld -static --emit-relocs --compress-debug-sections=zlib "$out/start.o" "$out/demo.o" "$out/aux.o" "$out/helper-g.o" \
  -o "$out/zdebug" || fail "ld (compressed debug sections)"
ld -static --emit-relocs "$out/start.o" "$out/demo.o" "$out/aux.o" "$out/helper-notype.o" -o "$out/notype" \
  || fail "ld (untyped helper)"
base=("$out/start.o" "$out/demo.o" "$out/aux.o" "$out/helper.o")
ld -static --emit-relocs "${base[@]}" "$out/weakCall.o" -o "$out/wcall" || fail "ld (weakCall)"
ld -static --emit-relocs "${base[@]}" "$out/weakCall.o" "$out/wfn.o" -o "$out/wcall-foreign" || fail "ld (weakCall, wfn.s)"
ld -static --emit-relocs -Tdata=0x40c000 --section-start=.farro=0x40a000 "${base[@]}" "$out/rofar.o" -o "$out/rofar" \
  || fail "ld (far read-only section)"
ld -static --emit-relocs -Tbss=0x600000 "${base[@]}" -o "$out/bssfar" || fail "ld (.bss-only segment)"
ld -static --emit-relocs --section-start=.debug_info=0x10000000 "$out/start.o" "$out/demo.o" "$out/aux.o" \
  "$out/helper-g.o" -o "$out/dbgaddr" || fail "ld (.debug_info at an address)"
ld -static "$out/min.o" -o "$out/min" || fail "ld (minimal)"
ld -static --emit-relocs "${base[@]}" "$out/weakCall.o" "$out/wfn-data.o" -o "$out/wcall-data" \
  || fail "ld (weakCall, wfn-data.s)"
as "$src/wfn-data-notype.s" -o "$out/wfn-data-notype.o" \
  && ld -static --emit-relocs "${base[@]}" "$out/weakCall.o" "$out/wfn-data-notype.o" -o "$out/wcall-data-notype" \
  || fail "ld (weakCall, wfn-data-notype.s)"
ld -static --emit-relocs "${base[@]}" "$out/wfn-weak.o" "$out/weakCall.o" -o "$out/wcall-weakfirst" \
  || fail "ld (wfn-weak.s before weakCall)"
ld -static --emit-relocs "${base[@]}" "$out/weakCall.o" "$out/wfn-weak.o" -o "$out/wcall-weaklast" \
  || fail "ld (weakCall before wfn-weak.s)"
ld -static --emit-relocs "$out/start.o" "$out/demoOff.o" "$out/aux.o" "$out/helper.o" -o "$out/off" || fail "ld (demoOff)"
# dbgvcc.s's .debug_vcc placed at main's address (read from a first link;
# a section that is not allocated moves nothing else).
ld -static --emit-relocs "${base[@]}" "$out/dbgvcc.o" -o "$out/dbgvcc0" || fail "ld (dbgvcc.s)"
mainaddr=$(nm "$out/dbgvcc0" | awk '$3 == "main" { print $1 }')
ld -static --emit-relocs --section-start=.debug_vcc="0x$mainaddr" "${base[@]}" "$out/dbgvcc.o" -o "$out/dbgvcc" \
  || fail "ld (dbgvcc.s at main's address)"

if check "$out/a.out" 2>"$out/err"; then pass "the linked image (relocations kept) passes"
else fail "the linked image must pass: $(head -5 "$out/err")"; fi
if check "$out/norelocs" 2>"$out/err"; then pass "the linked image without relocations passes"
else fail "the image without relocations must pass: $(head -5 "$out/err")"; fi
"$out/a.out"; rc=$?
[ "$rc" -lt 128 ] && pass "the linked image runs (exit $rc)" || fail "the linked image crashed ($rc)"
# The weak `tally` of `aux` loses to tally.c's strong one; the piece is
# placed by its local anchor, so the image still matches (PR 18's first review).
if check "$out/tally" 2>"$out/err"; then pass "a weak definition of ours that loses to a foreign one passes"
else fail "the image with a foreign tally must pass: $(head -5 "$out/err")"; fi
# A 4 GiB foreign .bss: checked by interval, not byte by byte.
if timeout 120 "$cc" --check-image="$out/big" --unit=demo --unit=aux --foreign=helper:1 2>"$out/err"; then
  pass "a large foreign .bss passes (checked by interval)"
else fail "the image with a large .bss must pass quickly: $(head -5 "$out/err")"; fi
# PR 18's second review: compressed debug sections (their relocations'
# offsets address the uncompressed contents); objdump under another
# locale (the driver runs it with LC_ALL=C); an image file named `-image`
# (objdump gets `--`); an untyped assembly `helper` with its contract.
if check "$out/zdebug" 2>"$out/err"; then pass "an image with compressed debug sections passes"
else fail "the image with compressed debug sections must pass: $(head -5 "$out/err")"; fi
if LC_ALL=fr_FR.UTF-8 LANG=fr_FR.UTF-8 check "$out/a.out" 2>"$out/err"; then pass "the check under a French locale passes"
else fail "the check under LC_ALL=fr_FR.UTF-8 must pass: $(head -5 "$out/err")"; fi
cp "$out/a.out" "$out/-image"
if (cd "$out" && "$cc" --check-image=-image --unit=demo --unit=aux --foreign=helper:1 2>"$out/err"); then
  pass "an image file named -image passes"
else fail "the image named -image must pass: $(head -5 "$out/err")"; fi
if check "$out/notype" 2>"$out/err"; then pass "an untyped assembly helper with its contract passes"
else fail "the untyped helper with --foreign=helper:1 must pass: $(head -5 "$out/err")"; fi

# PR 18's third review: the weak `wfn` and `walias` of `weakCall` win
# (no foreign ones), or lose to wfn.s's: `wcall`'s address then holds
# `walias`'s erased label and stays fetchable, and the call of `wfn`
# needs its contract; a non-allocated section at an address (its
# relocations' offsets are addresses); a .bss-only segment whose file
# offset is past the end of the file; a far read-only section.
checkw() { check "$@" --unit=weakCall; }
if checkw "$out/wcall" 2>"$out/err"; then pass "a unit calling its own weak function (which wins) passes"
else fail "the image with weakCall must pass: $(head -5 "$out/err")"; fi
if checkw "$out/wcall-foreign" --foreign=wfn:0 2>"$out/err"; then
  pass "a weak alias of an export erased at its address; a call to the foreign winner with its contract: passes"
else fail "the image with weakCall and wfn.s must pass with --foreign=wfn:0: $(head -5 "$out/err")"; fi
if check "$out/dbgaddr" 2>"$out/err"; then pass "a .debug_info at a nonzero address (relocations at addresses) passes"
else fail "the image with .debug_info at 0x10000000 must pass: $(head -5 "$out/err")"; fi
if check "$out/rofar" 2>"$out/err"; then pass "a far read-only section (two read-only segments) passes"
else fail "the image with .farro must pass: $(head -5 "$out/err")"; fi
if python3 -I "$src/corrupt.py" "$out/bssfar" "$out/bssoff" segoffset .bss 0x100000 2>"$out/err" \
  && chmod +x "$out/bssoff" && check "$out/bssoff" 2>"$out/err" && "$out/bssoff"; then
  pass "a .bss-only segment with its file offset past the end passes (and runs)"
else fail "the image with a .bss-only segment's offset past the end must pass and run: $(head -5 "$out/err")"; fi
if "$cc" --check-image="$out/min" --loader-only --objdump=/nonexistent/objdump 2>"$out/err"; then
  pass "--loader-only needs neither objdump nor the environment's return label"
else fail "--loader-only on a minimal executable without objdump must pass: $(head -3 "$out/err")"; fi
if python3 -I "$src/corrupt.py" "$out/a.out" "$out/ph73" phnum 73 2>"$out/err" && chmod +x "$out/ph73" \
  && check "$out/ph73" 2>"$out/err" && "$out/ph73"; then pass "73 program headers (4088 bytes) pass (and run)"
else fail "the image with 73 program headers must pass and run: $(head -5 "$out/err")"; fi

# PR 18's fourth review: weakCall linked before a weak foreign wfn (ours
# wins, as with our units first); an image file named `@image` next to a
# file `image` that objdump would read as a response file.
if checkw "$out/wcall-weaklast" 2>"$out/err"; then pass "our weak wfn winning over a later weak foreign one passes"
else fail "the image with weakCall before wfn-weak.s must pass: $(head -5 "$out/err")"; fi
cp "$out/a.out" "$out/@image"; printf '%s\n' "$out/helper.o" > "$out/image"
if (cd "$out" && "$cc" --check-image=@image --unit=demo --unit=aux --foreign=helper:1 2>"$out/err"); then
  pass "an image file named @image passes (objdump reads no response file)"
else fail "the image named @image must pass: $(head -5 "$out/err")"; fi

# PR 18's fifth review: a debug section's relocation at our main's
# address is not ours.
if [ -n "$mainaddr" ] && check "$out/dbgvcc" 2>"$out/err"; then
  pass "a debug section's unsupported relocation at our code's address passes (it patches no loaded byte)"
else fail "the image with .debug_vcc at main's address must pass: $(head -5 "$out/err")"; fi

# Must be rejected: name, the problem's text, then the lean-cc arguments.
reject() {
  local name=$1 want=$2; shift 2
  if "$@" 2>"$out/err" >/dev/null; then fail "$name: accepted"
  elif grep -qF -- "$want" "$out/err"; then pass "$name: rejected ($want)"
  else fail "$name: wrong reason: $(head -3 "$out/err")"; fi
}
# A fixture that cannot be generated is a failure, not a skipped case.
corrupt_from() {
  python3 -I "$src/corrupt.py" "$out/$1" "$out/$2" "${@:3}" 2>"$out/corrupt-err" \
    || { fail "fixture $2 ($3): corrupt.py failed: $(head -3 "$out/corrupt-err")"; return 1; }
}
corrupt() { corrupt_from a.out "$@"; }

corrupt code1 code main 6 && reject "flipped byte in our call" "image: VerifiedCC.Target.LinkCheck.ImageError.code" check "$out/code1"
reject "flipped byte in our call (the decoder)" "decoder at 0x" check "$out/code1"
reject "flipped byte in our call (objdump)" "independent disassembler at 0x" check "$out/code1"
corrupt code2 code main 15 && reject "flipped byte in our load's displacement" "ImageError.code" check "$out/code2"
corrupt data2 code limit 2 && reject "flipped byte in our .long word" "ImageError.data" check "$out/data2"
corrupt data1 code counter 1 && reject "flipped byte in our .data word" "ImageError.data" check "$out/data1"
corrupt ro1 code msg 0 && reject "flipped byte in our .rodata" "ImageError.data" check "$out/ro1"
corrupt sym1 symval limit 4 && reject "wrong value of our symbol limit" 'ImageError.symbol "limit"' check "$out/sym1"
corrupt sym4 symval buf 8 && reject "wrong value of the anchor buf" "is not inside the section its symbol names" check "$out/sym4"
corrupt sym2 symval helper 1 && reject "wrong value of the foreign symbol helper" "ImageError.code" check "$out/sym2"
# The layout's diagnostic, from one run: the addresses of aux's piece and
# of main's moved one read from the image (the linker's base for .text is
# not pinned); main's piece is 0x12 bytes, aux's 1.
# symhex FILE NAME: the one hexadecimal value nm gives the symbol NAME,
# or nothing (the oracle then fails, rather than the arithmetic).
symhex() { local v; v=$(nm "$1" 2>/dev/null | awk -v n="$2" '$3 == n { print $1 }'); case $v in *[!0-9a-f]*|'') ;; *) echo "$v";; esac; }
if corrupt sym3 symval main 4; then
  check "$out/sym3" 2>"$out/err" >/dev/null; r=$?
  m3h=$(symhex "$out/sym3" main); a3h=$(symhex "$out/sym3" aux)
  if [ -z "$m3h" ] || [ -z "$a3h" ]; then fail "wrong value of the anchor main: no single value of main and aux in nm's listing of sym3"
  else
    m3=$((0x$m3h)); a3=$((0x$a3h))
    w3=$(printf "the piece at 0x%x is out of the model's layout: our .text piece [0x%x, 0x%x) (section .text) overlaps our .text piece [0x%x, 0x%x) (section .text)" \
      $a3 $a3 $((a3 + 1)) $m3 $((m3 + 0x12)))
    if [ $r = 1 ] && grep -qFx -- "  link: $w3" "$out/err"; then
      pass "wrong value of the anchor main: rejected, the layout's diagnostic naming both pieces"
    else fail "wrong value of the anchor main (status $r; want $w3): $(head -3 "$out/err")"; fi
  fi
fi
corrupt ovl overlap .rodata .data && reject "overlapping segments" "overlap" check "$out/ovl"
corrupt segw segw .rodata && reject "writable .rodata (segment)" 'ImageError.outside ".rodata"' check "$out/segw"
corrupt secw secw .rodata && reject "writable .rodata (section flag) in a read-only segment" "SHF_WRITE, but its segment" check "$out/secw"
corrupt segnx segflags .text 4 && reject ".text in a segment without PF_X" "SHF_EXECINSTR, but its segment" check "$out/segnx"
corrupt segnr segflags .rodata 0 && reject ".rodata in a segment without PF_R" "is not readable (PF_R)" check "$out/segnr"
corrupt segpg segvaddr .rodata 16 && reject "segment address and offset in different page offsets" "modulo the page size" check "$out/segpg"
corrupt segal segalign .data 3 && reject "p_align not a power of two" "is not a power of two" check "$out/segal"
corrupt ent1 entry counter && reject "entry point in .data" "is not in an executable section" check "$out/ent1"
corrupt ent2 entry main && reject "entry point in our code" "is in our units' pieces" check "$out/ent2"
corrupt ent3 entry helper && reject "entry point not the startup symbol" "is not the startup symbol _start" check "$out/ent3"
corrupt styp symtype counter 0 && reject "our object counter as STT_NOTYPE" "our symbol counter has ELF type 0" check "$out/styp"
corrupt shx symshndx limit 999 && reject "a symbol's section index past the table" "names no section" check "$out/shx"
corrupt rotail segmemsz .rodata 16 && reject "a read-only segment with a zero-filled tail" "zero-filled tail" check "$out/rotail"
corrupt dupname secname .rodata .text && reject "two sections named .text" "two sections named .text" check "$out/dupname"
corrupt ancsec symsec aux_data .strtab && reject "an anchor indexing a section that is not allocated" "is not inside the section its symbol names" check "$out/ancsec"
# A relocation section naming a section that is not allocated: its
# relocations are read by their addresses all the same (PR 18's third
# review), so one of an unsupported type at our call is still caught.
corrupt rinfo relinfo .rela.text .comment && corrupt_from rinfo rinfo9 reltype .rela.text 1 9 \
  && reject "a GOT relocation at our call, its section naming .comment" "relocation of type 9" check "$out/rinfo9"
if check "$out/rinfo" 2>"$out/err"; then pass "a relocation section naming another section: read by address, passes"
else fail "the image whose .rela.text names .comment must pass: $(head -5 "$out/err")"; fi
corrupt textw segw .text && reject "writable .text" 'ImageError.writeExec ".text"' check "$out/textw"
corrupt trunc truncate 1000 && reject "truncated file" "end beyond the file" check "$out/trunc"
reject "stripped image" "no symbol table" check "$out/stripped"
reject "undeclared foreign function" 'LinkError.noArity "helper"' "$cc" --check-image="$out/a.out" --unit=demo --unit=aux
reject "call helper@PLT (a relocation modifier)" 'LinkError.modifier' "$cc" --check-image="$out/plt" --unit=demoPlt --unit=aux --foreign=helper:1
reject "declared foreign function the image lacks" "declared foreign function nosuch" check "$out/a.out" --foreign=nosuch:0
# A declared object `y` defined by foreign read-only data (lane E6's
# LinkError.readOnlyObject, Integration A's read-only const declarations):
# `extern const int y;` links, `extern int y;` does not.
"$cc" --emit-unit=roMain -o "$out/roMain.s" && "$cc" --emit-unit=rwMain -o "$out/rwMain.s" \
  && as "$out/roMain.s" -o "$out/roMain.o" && as "$out/rwMain.s" -o "$out/rwMain.o" && gcc -c -O2 -fno-pic -fno-asynchronous-unwind-tables "$src/yro.c" -o "$out/yro.o" \
  && ld -static --emit-relocs "$out/start.o" "$out/roMain.o" "$out/yro.o" -o "$out/yro-const" \
  && ld -static --emit-relocs "$out/start.o" "$out/rwMain.o" "$out/yro.o" -o "$out/yro-mut" \
  || fail "assemble and link the extern y fixtures"
# The C the units stand for (tests/link-image/ro-main.c, rw-main.c): gcc's
# yro.o puts y in .rodata, and gcc compiles and links both declarations.
if readelf -sW "$out/yro.o" | has " y$" && objdump -h "$out/yro.o" | has "\.rodata" \
  && gcc -c -O2 -fno-pic "$src/ro-main.c" -o "$out/ro-main.o" && gcc -c -O2 -fno-pic "$src/rw-main.c" -o "$out/rw-main.o" \
  && gcc "$out/ro-main.o" "$out/yro.o" -o "$out/ro-main-gcc" && gcc "$out/rw-main.o" "$out/yro.o" -o "$out/rw-main-gcc" \
  && { "$out/ro-main-gcc"; [ $? -eq 5 ]; } && { "$out/rw-main-gcc"; [ $? -eq 5 ]; }; then
  pass "the extern y fixtures' C sources compile and link with gcc (y in .rodata)"
else fail "the extern y fixtures' C sources"; fi
if "$cc" --check-image="$out/yro-const" --unit=roMain 2>"$out/err"; then
  pass "extern const int y against a foreign .rodata y: passes"
else fail "extern const int y against a foreign .rodata y must pass: $(head -3 "$out/err")"; fi
reject "extern int y against a foreign .rodata y" 'LinkError.readOnlyObject "y"' \
  "$cc" --check-image="$out/yro-mut" --unit=rwMain
# PR 21's first review: the same, from the verified pipeline's output on
# rw-main.c (`lean-cc --emit-c-unit`: frontend, compileUnit; checked with
# `--c-unit`, the compiled unit's writable objects): against the foreign
# .rodata y the link is refused, against a foreign .data y (yrw.c) it
# passes, and runs.
"$cc" --emit-c-unit="$src/rw-main.c" -o "$out/rw-c.s" && as "$out/rw-c.s" -o "$out/rw-c.o" \
  && gcc -c -O2 -fno-pic -fno-asynchronous-unwind-tables "$src/yrw.c" -o "$out/yrw.o" \
  && ld -static --emit-relocs "$out/start.o" "$out/rw-c.o" "$out/yro.o" -o "$out/rw-c-ro" \
  && ld -static --emit-relocs "$out/start.o" "$out/rw-c.o" "$out/yrw.o" -o "$out/rw-c-rw" \
  || fail "compile rw-main.c through the pipeline, assemble and link"
reject "compiled rw-main.c against a foreign .rodata y" 'LinkError.readOnlyObject "y"' \
  "$cc" --check-image="$out/rw-c-ro" --c-unit="$src/rw-main.c"
if "$cc" --check-image="$out/rw-c-rw" --c-unit="$src/rw-main.c" 2>"$out/err" && { "$out/rw-c-rw"; [ $? -eq 5 ]; }; then
  pass "compiled rw-main.c against a foreign .data y: passes (and returns y)"
else fail "compiled rw-main.c against a foreign .data y must pass and exit 5: $(head -3 "$out/err")"; fi
# PR 21's second review: with C units the check carries their source
# interface, so the foreign definition of the declared y must fit it
# (Open.objsFit: at least as large; Open.declsFit: aligned).
as "$src/ysmall.s" -o "$out/ysmall.o" && as "$src/ymis.s" -o "$out/ymis.o" \
  && ld -static --emit-relocs "$out/start.o" "$out/rw-c.o" "$out/ysmall.o" -o "$out/rw-c-small" \
  && ld -static --emit-relocs "$out/start.o" "$out/rw-c.o" "$out/ymis.o" -o "$out/rw-c-mis" \
  || fail "assemble and link the undersized and misaligned foreign y"
reject "compiled rw-main.c against a 1-byte foreign y" 'Open.objsFit: the foreign definition of [y]' \
  "$cc" --check-image="$out/rw-c-small" --c-unit="$src/rw-main.c"
reject "compiled rw-main.c against a misaligned foreign y" 'Open.declsFit' \
  "$cc" --check-image="$out/rw-c-mis" --c-unit="$src/rw-main.c"
# The driver's own check after a link (Driver/Main.lean, postLink) carries
# the same interface (CUnit.ifaceOfTagged, with the invocation's tags).
reject "lean-cc -nostdlib rw-main.c with a 1-byte foreign y" 'Open.objsFit: the foreign definition of [y]' \
  env TMPDIR="$out/stage-root" "$cc" -nostdlib "$src/rw-main.c" "$out/ysmall.o" -o "$out/rw-drv-small"
reject "lean-cc -nostdlib rw-main.c with a misaligned foreign y" 'Open.declsFit' \
  env TMPDIR="$out/stage-root" "$cc" -nostdlib "$src/rw-main.c" "$out/ymis.o" -o "$out/rw-drv-mis"
# PR 21's fourth review: a rejected image is not published (the driver
# links to a staging path and renames it only after the check passes).
for f in rw-drv-small rw-drv-mis; do
  if [ -e "$out/$f" ]; then fail "lean-cc published the rejected image $f"; else pass "the rejected image $f is not published"; fi
done
# The driver stages in TMPDIR (PR #43's third review): the rejected links
# above ran with a dedicated one, which must be empty afterwards.
if ls -a "$out" | has "\.lean-cc-" || [ -n "$(ls -A "$out/stage-root")" ]; then
  fail "a staged image is left behind: $(ls -A "$out/stage-root")"
else pass "no staged image is left behind (in the output's directory or the staging root)"; fi
# A mixed check (registry units with --c-unit sources) runs the C units'
# link check too (#1177), over the --c-unit sources:
# - clink-k2.c declares k as unsigned k(unsigned), which does not link as C
#   with clink-k1.c's int k(int): refused, though the image is as compiled;
#   so too clink-k2d.c, the same declaration alone (no code or data);
# - clink-e1.c declares f (unused) with struct in holding a one-byte
#   (packed) enumerated member and clink-e2.c defines it with struct in incomplete: the units
#   link as C, but the slice's member-type guard (enumUnitsOK) refuses them;
# - clink-k2ok.c declares k as clink-k1.c defines it and calls aux, which
#   only the registry unit defines: passes; with a byte of kk flipped, the
#   C units' code is still compared with the image, and refused.
for f in clink-k1 clink-k2 clink-k2d clink-k2ok clink-e1 clink-e2; do
  "$cc" --emit-c-unit="$src/$f.c" -o "$out/$f.s" && as "$out/$f.s" -o "$out/$f.o" || fail "setup: $f.c"
done
for p in "bad clink-k1 clink-k2" "decl clink-k1 clink-k2d" "ok clink-k1 clink-k2ok" "enum clink-e1 clink-e2"; do
  read -r cn ca cb <<< "$p"
  ld -static --emit-relocs "${base[@]}" "$out/$ca.o" "$out/$cb.o" -o "$out/clink-$cn" || fail "ld (clink-$cn)"
done
checkc() { check "$out/clink-$1" --c-unit="$src/$2.c" --c-unit="$src/$3.c"; }
kdis="the C units do not link: the declarations of 'k' do not agree"
reject "a mixed check of C units that do not link as C (k(int) against k(unsigned))" "$kdis" checkc bad clink-k1 clink-k2
reject "a mixed check of C units that do not link as C, one of them declarations alone" "$kdis" checkc decl clink-k1 clink-k2d
reject "a mixed check of C units that link as C but reach a one-byte enumerated member (enumUnitsOK)" \
  "the C units do not link: a declaration of 'f' names a structure or union that has, or reaches through its members, a member whose type mentions an enumerated type outside the slice" \
  checkc enum clink-e1 clink-e2
if checkc ok clink-k1 clink-k2ok 2>"$out/err" >/dev/null; then
  pass "a mixed check of C units that link as C, one calling a registry unit's function, passes"
else fail "a mixed check of C units that link as C: $(head -3 "$out/err")"; fi
corrupt_from clink-ok clink-okcode code kk 0 \
  && reject "a mixed check of C units with a flipped byte in their code" "ImageError.code" \
    check "$out/clink-okcode" --c-unit="$src/clink-k1.c" --c-unit="$src/clink-k2ok.c"
# PR 21's first review: each of our pieces is placed at a multiple of its
# alignment (UnitPiece.align, the compiled section's ObjSection.align).
# alignedData's .data piece needs 64 but is printed without an alignment,
# so after odd.s's byte it is misaligned; the compiled aligned-data.c
# asks its 4 (.p2align), so the linker aligns it there.
"$cc" --emit-unit=alignedData -o "$out/alignedData.s" && as "$out/alignedData.s" -o "$out/alignedData.o" \
  && as "$src/odd.s" -o "$out/odd.o" \
  && ld -static --emit-relocs "${base[@]}" "$out/odd.o" "$out/alignedData.o" -o "$out/misaligned" \
  && "$cc" --emit-c-unit="$src/aligned-data.c" -o "$out/aligned-data.s" && as "$out/aligned-data.s" -o "$out/aligned-data.o" \
  && ld -static --emit-relocs "$out/start.o" "$out/odd.o" "$out/aligned-data.o" -o "$out/aligned-c" \
  || fail "assemble and link the alignment fixtures"
reject "a piece placed off its alignment" "ImageError.misaligned" check "$out/misaligned" --unit=alignedData
if "$cc" --check-image="$out/aligned-c" --c-unit="$src/aligned-data.c" 2>"$out/err" && { "$out/aligned-c"; [ $? -eq 7 ]; }; then
  pass "a compiled 4-aligned .data after a foreign byte: placed aligned, passes (and runs)"
else fail "the compiled aligned-data.c after odd.s must pass and exit 7: $(head -3 "$out/err")"; fi
# PR 21's third review: the compiled get-main.c calls the foreign
# get(void) (get.c). Declared get:0, the prototype's arity, it passes and
# runs; declared get:1 it is refused (ImageCheck.arityProblems). Linked
# with -Ttext=0, the startup code's .text lies at address 0, which the
# loader never maps: refused (ImageCheck.zeroPieceProblems, the static half
# of Link.LinkLoaded.pieces).
"$cc" --emit-c-unit="$src/get-main.c" -o "$out/get-main.s" && as "$out/get-main.s" -o "$out/get-main.o" \
  && gcc -c -O2 -fno-pic -fno-asynchronous-unwind-tables "$src/get.c" -o "$out/get.o" \
  && ld -static --emit-relocs "$out/start.o" "$out/get-main.o" "$out/get.o" -o "$out/get-c" \
  && ld -static --emit-relocs -Ttext=0 "$out/start.o" "$out/get-main.o" "$out/get.o" -o "$out/get-c0" \
  || fail "compile get-main.c through the pipeline, assemble and link"
if "$cc" --check-image="$out/get-c" --c-unit="$src/get-main.c" --foreign=get:0 2>"$out/err" \
    && { "$out/get-c"; [ $? -eq 7 ]; }; then
  pass "compiled get-main.c with get:0: passes (and returns 7)"
else fail "compiled get-main.c with get:0 must pass and exit 7: $(head -3 "$out/err")"; fi
reject "compiled get-main.c with get:1, against the prototype get(void)" \
  "foreign function get is declared as get:1 (--foreign, or one of our units' declarations), but our units' declarations give get:0" \
  "$cc" --check-image="$out/get-c" --c-unit="$src/get-main.c" --foreign=get:1
# The floating point contracts (ImageCheck.ForeignFn.sse, sseRet): get:0
# and get:0:int are int get(void)'s, get:0:sse (a result in %xmm0) and
# get:0+1 (an SSE argument) are not, and a malformed contract is refused.
if "$cc" --check-image="$out/get-c" --c-unit="$src/get-main.c" --foreign=get:0:int 2>"$out/err"; then
  pass "compiled get-main.c with get:0:int: passes"
else fail "compiled get-main.c with get:0:int must pass: $(head -3 "$out/err")"; fi
reject "compiled get-main.c with get:0:sse, against the prototype int get(void)" \
  "foreign function get is declared as get:0:sse (--foreign, or one of our units' declarations), but our units' declarations give get:0" \
  "$cc" --check-image="$out/get-c" --c-unit="$src/get-main.c" --foreign=get:0:sse
reject "compiled get-main.c with get:0+1, against the prototype int get(void)" \
  "foreign function get is declared as get:0+1 (--foreign, or one of our units' declarations), but our units' declarations give get:0" \
  "$cc" --check-image="$out/get-c" --c-unit="$src/get-main.c" --foreign=get:0+1
reject "a contract with an unknown result class" "expected NAME:N, NAME:N+M" \
  "$cc" --check-image="$out/get-c" --c-unit="$src/get-main.c" --foreign=get:0:x87
reject "compiled get-main.c with get:0+1:sse, against the prototype int get(void)" \
  "foreign function get is declared as get:0+1:sse (--foreign, or one of our units' declarations), but our units' declarations give get:0" \
  "$cc" --check-image="$out/get-c" --c-unit="$src/get-main.c" --foreign=get:0+1:sse
if "$cc" --check-image="$out/get-c" --c-unit="$src/get-main.c" --foreign=get:0+0:int 2>"$out/err"; then
  pass "compiled get-main.c with get:0+0:int (get:0 spelt out): passes"
else fail "compiled get-main.c with get:0+0:int must pass: $(head -3 "$out/err")"; fi
for bad in get:1+ get:+1 get:1++2 get: get:x :0+0:sse get:0+0: get:0+0:sse:int; do
  reject "a malformed contract $bad" "lean-cc: --foreign=$bad:" \
    "$cc" --check-image="$out/get-c" --c-unit="$src/get-main.c" --foreign="$bad"
done
reject "an image linked with -Ttext=0" "piece of the program starts at address 0" \
  "$cc" --check-image="$out/get-c0" --c-unit="$src/get-main.c" --foreign=get:0
# #558's first review: the foreign get defined in .text as an explicit
# object (STT_OBJECT, get-obj.s) is no function, whatever its section
# (ImageCheck.modelWith keeps an STT_OBJECT an object, RawSym.obj; C17 6.2.7p2).
as "$src/get-obj.s" -o "$out/get-obj.o" \
  && ld -static --emit-relocs "$out/start.o" "$out/get-main.o" "$out/get-obj.o" -o "$out/get-objc" \
  || fail "assemble and link get-main.c with get-obj.s"
reject "compiled get-main.c against a get defined as an object in .text" \
  "declared foreign function get is not a function defined outside our units" \
  "$cc" --check-image="$out/get-objc" --c-unit="$src/get-main.c" --foreign=get:0
# Decision 50, C2c: a function declared and never used has no address in
# the image, and the check passes (Open.declsFit (c) asks an address only
# of the declared functions some unit uses, Open.Iface.extNames).
"$cc" --emit-c-unit="$src/unused-decl.c" -o "$out/unused-decl.s" && as "$out/unused-decl.s" -o "$out/unused-decl.o" \
  && ld -static --emit-relocs "$out/start.o" "$out/unused-decl.o" -o "$out/unused-decl" \
  || fail "compile unused-decl.c through the pipeline, assemble and link"
if ! nm "$out/unused-decl" > "$out/unused-decl.nm" 2>"$out/err"; then
  fail "nm cannot read the compiled unused-decl image: $(head -3 "$out/err")"
elif ! awk '$NF == "unused"' "$out/unused-decl.nm" | has .; then
  if "$cc" --check-image="$out/unused-decl" --c-unit="$src/unused-decl.c" 2>"$out/err" \
      && { "$out/unused-decl"; [ $? -eq 4 ]; }; then
    pass "compiled unused-decl.c: unused has no address, the image passes (and returns 4)"
  else fail "compiled unused-decl.c must pass and exit 4: $(head -3 "$out/err")"; fi
else fail "unused-decl: the image has a symbol unused"; fi
# A used function only unreachable code names has no address either; the
# driver refuses its link (the contract rule, before C2c as after; and
# Open.declsFit (c) asks an address of every used declared function).
reject "lean-cc -nostdlib dead-call.c (unused only in unreachable code)" \
  "declared foreign function unused is not a function defined outside our units" \
  env TMPDIR="$out/stage-root" "$cc" -nostdlib "$src/dead-call.c" -o "$out/dead-call"
if [ -e "$out/dead-call" ]; then fail "lean-cc published the rejected image dead-call"
else pass "the rejected image dead-call is not published"; fi
# PR 21's fourth review: a static -nostdlib link with -z relro and an
# unrelated gcc PIC object holding a const pointer in .data.rel.ro has a
# PT_GNU_RELRO header that nothing applies (no program interpreter): the
# image passes.
gcc -c -O2 -fPIC -fno-asynchronous-unwind-tables "$src/relro.c" -o "$out/relro.o" \
  && ld -static --emit-relocs -z relro "$out/start.o" "$out/get-main.o" "$out/get.o" "$out/relro.o" -o "$out/get-relro" \
  && readelf -lW "$out/get-relro" | has GNU_RELRO \
  || fail "link get-main.c statically with -z relro and a .data.rel.ro object (with a PT_GNU_RELRO header)"
if "$cc" --check-image="$out/get-relro" --c-unit="$src/get-main.c" --foreign=get:0 2>"$out/err" \
    && { "$out/get-relro"; [ $? -eq 7 ]; }; then
  pass "a static image with PT_GNU_RELRO over an unrelated .data.rel.ro object passes (and returns 7)"
else fail "the static -z relro image must pass and exit 7: $(head -3 "$out/err")"; fi
corrupt_from get-relro get-relro2 relrodup \
  && { if "$cc" --check-image="$out/get-relro2" --c-unit="$src/get-main.c" --foreign=get:0 2>"$out/err"; then
         pass "a static image with two PT_GNU_RELRO headers passes (no dynamic loader applies them; the trusted static-startup premise)"
       else fail "a static image's two inert PT_GNU_RELRO headers must pass: $(head -3 "$out/err")"; fi; }
# PR 21's third review: a/io.c and b/io.c share a basename; their unit
# tags (CUnit.tagOf, from the resolved path: b/io.c is emitted as
# ./b/io.c and checked as b/io.c) differ, so their static k and their
# section anchors have different labels, and the image passes and runs.
"$cc" --emit-c-unit="$src/a/io.c" -o "$out/a-io.s" && as "$out/a-io.s" -o "$out/a-io.o" \
  && (cd "$src" && "$cc" --emit-c-unit=./b/io.c -o "$out/b-io.s") && as "$out/b-io.s" -o "$out/b-io.o" \
  && ld -static --emit-relocs "$out/start.o" "$out/a-io.o" "$out/b-io.o" -o "$out/io-c" \
  || fail "compile a/io.c and b/io.c through the pipeline, assemble and link"
if "$cc" --check-image="$out/io-c" --c-unit="$src/a/io.c" --c-unit="$src/b/io.c" 2>"$out/err" \
    && { "$out/io-c"; [ $? -eq 7 ]; }; then
  pass "compiled a/io.c and b/io.c (one basename): passes (and returns 7)"
else fail "compiled a/io.c and b/io.c must pass and exit 7: $(head -3 "$out/err")"; fi
# Lane D: dynamically linked executables (docs/design/LINKING.md,
# *Dynamically linked executables*). Lazy binding is refused; with -z now
# a gcc link against libc.so.6 passes, with the PLT entries as the
# library's functions and the library's objects copied into the image.
printf 'int main(void) { return 0; }\n' > "$out/dyn.c"; gcc -no-pie -Wl,-z,lazy "$out/dyn.c" -o "$out/dyn" \
  && gcc -no-pie -Wl,-z,now,-z,relro "$out/dyn.c" -o "$out/dyn-now" && gcc -pie -fpie -Wl,-z,lazy "$out/dyn.c" -o "$out/dyn-pie" \
  || fail "link the dynamically linked minimal executables"
reject "dynamically linked executable, lazy binding" "lazy binding: link with -z now" "$cc" --check-image="$out/dyn" --loader-only
reject "a PIE, lazy binding" "lazy binding: link with -z now" "$cc" --check-image="$out/dyn-pie" --loader-only
if gcc -pie -fpie -Wl,-z,now,-z,relro "$out/dyn.c" -o "$out/dyn-pie-now" && "$cc" --check-image="$out/dyn-pie-now" --loader-only 2>"$out/err"; then
  pass "a PIE (-z now): the loader's view"
else fail "the -z now PIE's loader view must pass: $(head -3 "$out/err")"; fi
# PIC PR 2 (docs/design/CODE-MODELS.md, D5): glibc applies only the last
# PT_GNU_RELRO header, so a dynamically loaded file with two is refused
# (ImageCheck.relroCountProblems), by the loader's view and by the full
# check; a static file's headers are inert by the trusted premise on
# static startup (no dynamic loader applies them), so two there pass.
# The PIE and dyndemo are linked with -z relro, not relying on GNU ld's
# configured default, since relrodup copies an existing header.
corrupt_from dyn-pie-now dyn-pie-relro2 relrodup \
  && reject "a PIE with two PT_GNU_RELRO headers (--loader-only)" "PT_GNU_RELRO headers: the dynamic loader applies only the last" \
    "$cc" --check-image="$out/dyn-pie-relro2" --loader-only
if "$cc" --check-image="$out/dyn-now" --loader-only 2>"$out/err"; then pass "a dynamically linked executable (-z now): the loader's view"
else fail "the -z now executable's loader view must pass: $(head -3 "$out/err")"; fi
# A version whose name hashes to 0 (#169's fourteenth review): GNU ld
# emits vd_hash 0 for bpekHsoyMkJZkFp, glibc runs the executable, and
# the reader accepts it (glibc looks that version's symbols up
# unversioned, which only the PIE bias relocations take into account).
printf 'int foo = 3;\nint main(void) { return foo - 3; }\n' > "$out/zh.c"
printf 'bpekHsoyMkJZkFp { global: foo; };\n' > "$out/zh.map"
if gcc -no-pie -Wl,-z,now,--version-script="$out/zh.map",-E "$out/zh.c" -o "$out/zh" \
  && LC_ALL=C readelf -V "$out/zh" > "$out/zh.V" 2>&1 && grep -q 'Name: bpekHsoyMkJZkFp' "$out/zh.V" \
  && "$out/zh" && "$cc" --check-image="$out/zh" --loader-only 2>"$out/err"; then
  pass "a -z now executable with a version of hash 0 (vd_hash 0): runs, and the loader's view passes"
else fail "the zero-hash version executable must run and its loader view pass: $(head -3 "$out/err")"; fi
# PR 21's seventh review: the hash and version tags name their tables,
# walkable inside them (both hash styles pass), and PT_PHDR is the
# program-header table where the first loadable segment maps it.
if gcc -no-pie -Wl,-z,now,--hash-style=both "$out/dyn.c" -o "$out/dyn-both" \
  && "$cc" --check-image="$out/dyn-both" --loader-only 2>"$out/err"; then
  pass "a -z now executable with DT_HASH and DT_GNU_HASH: the loader's view"
else fail "the --hash-style=both executable's loader view must pass: $(head -3 "$out/err")"; fi
corrupt_from dyn-both dyn-gnuhash dyntag 0x6ffffef5 0x400000 \
  && reject "DT_GNU_HASH at the ELF header" "DT_GNU_HASH is not the address of the file's one allocated table" "$cc" --check-image="$out/dyn-gnuhash" --loader-only
corrupt_from dyn-both dyn-versym dyntag 0x6ffffff0 0x400000 \
  && reject "DT_VERSYM at the ELF header" "DT_VERSYM is not the address of the file's one allocated table" "$cc" --check-image="$out/dyn-versym" --loader-only
corrupt_from dyn-now dyn-phdr phdrvaddr 0x1000 \
  && reject "PT_PHDR off the mapped program headers" "PT_PHDR is not the program-header table" "$cc" --check-image="$out/dyn-phdr" --loader-only
# PR 21's eighth review: --loader-only checks that every page of
# PT_GNU_RELRO is mapped, and DT_NEEDED names a dynamic string.
corrupt_from dyn-now dyn-relro-gap relro 0x100000 \
  && reject "PT_GNU_RELRO past the mapped pages (--loader-only)" "(PT_GNU_RELRO) has a page no loadable segment maps" "$cc" --check-image="$out/dyn-relro-gap" --loader-only
corrupt_from dyn-now dyn-needed dyntag 1 0x10000 \
  && reject "DT_NEEDED outside the dynamic string table" "dynamic tag 0x1: an offset that names no string of the dynamic string table" "$cc" --check-image="$out/dyn-needed" --loader-only
# PR 21's ninth review: DT_PLTREL alone, the interpreter's name not
# mapped at PT_INTERP's p_vaddr, a DT_HASH chain cycle a bucket reaches,
# PT_GNU_RELRO over the entry point's executable page (--loader-only).
corrupt_from dyn-now dyn-pltrel dynadd 20 7 \
  && reject "DT_PLTREL without DT_JMPREL and DT_PLTRELSZ" "DT_PLTREL, DT_JMPREL and DT_PLTRELSZ: all three or none" "$cc" --check-image="$out/dyn-pltrel" --loader-only
corrupt_from dyn-now dyn-interp-va interpvaddr 0x10000000 \
  && reject "PT_INTERP's p_vaddr unmapped" "PT_INTERP: the interpreter's name is not mapped from the file, readable, at p_vaddr" "$cc" --check-image="$out/dyn-interp-va" --loader-only
corrupt_from dyn-both dyn-hashloop hashloop \
  && reject "a DT_HASH chain cycle reachable from a bucket" "does not end at index 0" "$cc" --check-image="$out/dyn-hashloop" --loader-only
corrupt_from dyn-now dyn-relro-entry relroentry \
  && reject "PT_GNU_RELRO over the entry point (--loader-only)" "(PT_GNU_RELRO) meets our pieces, code or an object" "$cc" --check-image="$out/dyn-relro-entry" --loader-only
"$cc" --emit-unit=dynMain -o "$out/dynMain.s" && as "$out/dynMain.s" -o "$out/dynMain.o" \
  && gcc -no-pie -Wl,-z,now,--emit-relocs "$out/dynMain.o" -o "$out/dynm" \
  && gcc -no-pie -Wl,-z,now,-z,ibtplt,--emit-relocs "$out/dynMain.o" -o "$out/dynm-ibt" \
  && gcc -no-pie -Wl,--emit-relocs "$out/dynMain.o" -o "$out/dynm-lazy" \
  && gcc -no-pie -Wl,-z,now,--emit-relocs,-E "$out/dynMain.o" -o "$out/dynm-export" \
  && gcc -no-pie -Wl,-z,now,-z,relro,--emit-relocs "$out/demo.o" "$out/aux.o" "$out/helper.o" -o "$out/dyndemo" \
  && gcc -no-pie -Wl,-z,now,-z,norelro,--emit-relocs "$out/demo.o" "$out/aux.o" "$out/helper.o" -o "$out/dyndemo-norelro" \
  || fail "link the dynamically linked units"
checkd() { "$cc" --check-image="$1" --unit=dynMain --foreign=labs:1 "${@:2}"; }
# Ends by exiting, not by a signal.
runs() { python3 -I -c 'import subprocess, sys; sys.exit(subprocess.run([sys.argv[1]]).returncode < 0)' "$1"; }
# dynMain returns labs(-5) after reading through environ (a startup and
# PLT smoke test; opt.c checks a copy's initial value).
dyn_ok() { [ ! -s "$out/run.err" ] && [ "$(cat "$out/run.rc")" -eq 5 ]; }
dynruns() { "$1" 2>"$out/run.err"; echo $? > "$out/run.rc"; dyn_ok; }
if checkd "$out/dynm" 2>"$out/err" && dynruns "$out/dynm"; then
  pass "a unit calling libc.so.6's labs and reading its environ (gcc -no-pie -z now) passes (and runs)"
else fail "the dynamically linked dynMain must pass and run: $(head -5 "$out/err")"; fi
if checkd "$out/dynm-ibt" 2>"$out/err"; then pass "the same with IBT PLT entries (.plt.sec) passes"
else fail "the dynamically linked dynMain with -z ibtplt must pass: $(head -5 "$out/err")"; fi
if "$cc" --check-image="$out/dyndemo" --unit=demo --unit=aux --foreign=helper:1 2>"$out/err" && runs "$out/dyndemo"; then pass "demo and aux linked by gcc against libc.so.6 (-no-pie -z now) pass (and run)"
else fail "the dynamically linked demo must pass and run: $(head -5 "$out/err")"; fi
reject "dynMain, lazy binding" "lazy binding" checkd "$out/dynm-lazy"
reject "dynMain without labs's contract" "foreign code label labs, which has no declared contract" \
  "$cc" --check-image="$out/dynm" --unit=dynMain
corrupt_from dynm dynm-plt secbyte .plt 18 \
  && reject "a corrupted PLT byte (labs's jmp)" "declared foreign function labs is not a function defined outside our units" checkd "$out/dynm-plt"
corrupt_from dynm-ibt dynm-pltsec secbyte .plt.sec 6 \
  && reject "a corrupted .plt.sec byte (labs's jmp)" "declared foreign function labs is not a function defined outside our units" \
    checkd "$out/dynm-pltsec"
corrupt_from dynm dynm-got slotbyte .rela.plt 0 \
  && reject "a corrupted GOT byte (labs's slot)" "does not hold its lazy stub" checkd "$out/dynm-got"
corrupt_from dynm dynm-slot reloff .rela.plt 0 8 \
  && reject "labs's JUMP_SLOT relocation moved off its GOT slot (onto another relocation's field)" "overlap" \
    checkd "$out/dynm-slot"
corrupt_from dynm dynm-lazy2 dyntag 30 0 && corrupt_from dynm-lazy2 dynm-lazy3 dyntag 0x6ffffffb 0 \
  && reject "BIND_NOW cleared in the dynamic section" "lazy binding" checkd "$out/dynm-lazy3"
corrupt_from dynm dynm-code code main 12 && reject "a corrupted code byte (our call of labs)" "ImageError.code" checkd "$out/dynm-code"
corrupt_from dynm dynm-interp secbyte .interp 1 \
  && reject "another program interpreter" "the program interpreter is not /lib64/ld-linux-x86-64.so.2" checkd "$out/dynm-interp"
# PR 21's fourth review: DT_RELACOUNT, and the loader's tables tied to
# the bytes the reader decodes.
corrupt_from dynm dynm-relacount dynadd 0x6ffffff9 1 \
  && reject "a nonzero DT_RELACOUNT in a non-PIE" "(or is not 0 in a non-PIE)" checkd "$out/dynm-relacount"
# PR 21's ninth review: a zero-length DT_RELA at the end of DT_JMPREL,
# which glibc merges into an empty range (the PLT's relocations never
# applied); gcc's own layout (.rela.dyn, then .rela.plt, adjacent) passes
# above.
corrupt_from dynm dynm-rela-end1 dynend 7 .rela.plt && corrupt_from dynm-rela-end1 dynm-rela-end dyntag 8 0 \
  && reject "a zero-length DT_RELA at the end of DT_JMPREL" "DT_RELA and DT_JMPREL: a layout the loader may merge or skip" checkd "$out/dynm-rela-end"
corrupt_from dynm dynm-relacount0 dynadd 0x6ffffff9 0 \
  && { if checkd "$out/dynm-relacount0" 2>"$out/err"; then pass "DT_RELACOUNT 0 passes"
       else fail "DT_RELACOUNT 0 must pass: $(head -3 "$out/err")"; fi; }
corrupt_from dynm dynm-dynsym secunalloc .dynsym \
  && reject ".dynsym at DT_SYMTAB's address but not allocated" "the dynamic symbol table is not loaded from its file contents" \
    checkd "$out/dynm-dynsym"
corrupt_from dynm dynm-dynstr secunalloc .dynstr \
  && reject ".dynstr at DT_STRTAB's address but not allocated" "the dynamic string table is not loaded from its file contents" \
    checkd "$out/dynm-dynstr"
reject "our main in the dynamic symbol table (-E)" "the dynamic symbol table defines main in our pieces" checkd "$out/dynm-export"
corrupt_from dyndemo dyndemo-rel relat .rela.dyn 0 counter \
  && reject "a dynamic relocation writing our counter" "a dynamic relocation), which meets our pieces" \
    "$cc" --check-image="$out/dyndemo-rel" --unit=demo --unit=aux --foreign=helper:1
# PIC PR 2 (D5): a header is optional; with -z norelro there is none,
# and the full check passes.
if ! readelf -lW "$out/dyndemo-norelro" > "$out/norelro.ph" 2>"$out/err"; then fail "dyndemo-norelro: readelf -l failed: $(head -3 "$out/err")"
elif grep -q GNU_RELRO "$out/norelro.ph"; then fail "dyndemo-norelro: -z norelro left a PT_GNU_RELRO header"
elif "$cc" --check-image="$out/dyndemo-norelro" --unit=demo --unit=aux --foreign=helper:1 2>"$out/err" \
    && python3 -I -c 'import subprocess, sys
r = subprocess.run([sys.argv[1]], capture_output=True)
ok = r.returncode >= 0 and r.returncode != 127 and not r.stderr
ok or print(f"run: status {r.returncode}, stderr {r.stderr[:200]!r}", file=sys.stderr)
sys.exit(not ok)' "$out/dyndemo-norelro" 2>"$out/err"; then
  pass "demo and aux linked with -z norelro (no PT_GNU_RELRO header) pass the full check (and run to a normal exit)"
else fail "the -z norelro dyndemo must pass the full check and run: $(head -3 "$out/err")"; fi
corrupt_from dyndemo dyndemo-relro2 relrodup \
  && reject "two PT_GNU_RELRO headers" "PT_GNU_RELRO headers: the dynamic loader applies only the last" \
    "$cc" --check-image="$out/dyndemo-relro2" --unit=demo --unit=aux --foreign=helper:1
#     One run, both diagnostics: dynamicProblems' (.relro) and the
#     model's (relroDropped).
corrupt_from dyndemo dyndemo-relro relro 0x1100 \
  && { if "$cc" --check-image="$out/dyndemo-relro" --unit=demo --unit=aux --foreign=helper:1 2>"$out/err" >/dev/null; then
         fail "PT_GNU_RELRO over our .data: accepted"
       elif grep -qF -- "(PT_GNU_RELRO) meets our pieces, code or an object" "$out/err" \
           && grep -qF -- "so the link left it out of the model's read-only ranges" "$out/err"; then
         pass "PT_GNU_RELRO over our .data: rejected, by dynamicProblems and by the model"
       else fail "PT_GNU_RELRO over our .data: wrong reason: $(head -3 "$out/err")"; fi; }
#     glibc rounds PT_GNU_RELRO's end down to a page (PR 21's fifth
#     review): a range ending inside the page of our .data leaves it
#     writable, so the image passes.
corrupt_from dyndemo dyndemo-relro-part relro 0x100 \
  && { if "$cc" --check-image="$out/dyndemo-relro-part" --unit=demo --unit=aux --foreign=helper:1 2>"$out/err"; then
         pass "PT_GNU_RELRO ending inside our .data's page (a trailing partial page) passes"
       else fail "PT_GNU_RELRO's trailing partial page must pass: $(head -3 "$out/err")"; fi; }
# Milestone 6: position-independent executables (docs/design/CODE-MODELS.md).
# lean-cc's objects linked by gcc as PIEs pass the check and run, also
# without address-space randomisation and twice with it (two biases);
# each corruption of what the loader relies on is refused for its reason.
fxa="$root/tests/fixtures/addr-data"
# opt.c reads glibc's initial optind (1), directly and through p, so the
# copy relocation must have initialized the copy (#169's eighth review),
# then sees its own write through p (status 5). q is one past optind
# (C17 6.5.6p8), a relocation of optind with addend 4, stepped back
# before it is read (#169's thirteenth review).
cat > "$out/opt.c" <<'C'
extern int optind;
int *p = &optind;
int *q = &optind + 1;
int main(void) {
  if (optind != 1) return 9;
  if (*p != 1) return 8;
  if (*(q - 1) != 1) return 7;
  optind = 5;
  if (*(q - 1) != 5) return 6;
  return *p;
}
C
# mix.c (#169's fifteenth review): an array of the copied optind's
# addresses before one of its own object's, so that GNU ld's relative
# relocations (own) come first in .rela.dyn but their fields lie after
# the symbolic ones (optind's): the reader sorts the fields by address.
# main reads optind directly too, so that the image copies it.
cat > "$out/mix.c" <<'C'
extern int optind;
int x = 7;
int *lib[4] = { &optind, &optind, &optind, &optind };
int *own[4] = { &x, &x, &x, &x };
int main(void) {
  if (optind != 1) return 9;
  if (*lib[3] != 1) return 8;
  if (*own[3] != 7) return 7;
  return 5;
}
C
cat > "$out/optonly.c" <<'C'
extern int optind;
int *p = &optind;
int main(void) { return *p; }
C
cat > "$out/envw.c" <<'C'
extern char **environ;
char ***pe = &environ;
int main(void) { return *pe == environ ? 3 : 4; }
C
cat > "$out/sp.c" <<'C'
int x = 5;
int *p = &x;
int main(void) { return *p; }
C
printf '\t.text\n\t.globl f\nf:\tmovabs $x, %%rax\n\tret\n\t.section .note.GNU-stack,"",@progbits\n' > "$out/movabs.s"
pie() { gcc -pie -Wl,-z,now,--emit-relocs "$@"; }
"$cc" -c "$fxa/a.c" -o "$out/ad-a.o" && "$cc" -c "$fxa/b.c" -o "$out/ad-b.o" \
  && pie "$out/ad-a.o" "$out/ad-b.o" -o "$out/adpie" \
  && pie -Wl,-z,ibtplt "$out/ad-a.o" "$out/ad-b.o" -o "$out/adpie-ibt" \
  && pie -Wl,-z,max-page-size=0x200000 "$out/ad-a.o" "$out/ad-b.o" -o "$out/adpie-2m" \
  && gcc -pie -Wl,-z,now "$out/ad-a.o" "$out/ad-b.o" -o "$out/adpie-norel" \
  && pie "$out/dynMain.o" -o "$out/dynm-pie" \
  && "$cc" -c "$out/opt.c" -o "$out/opt.o" && pie -Wl,--hash-style=gnu "$out/opt.o" -o "$out/optpie" \
  && pie -Wl,--hash-style=sysv "$out/opt.o" -o "$out/optpie-sysv" \
  && "$cc" -c "$out/mix.c" -o "$out/mix.o" && pie "$out/mix.o" -o "$out/mixpie" \
  && "$cc" -c "$out/optonly.c" -o "$out/optonly.o" && pie "$out/optonly.o" -o "$out/optonly" \
  && "$cc" -c "$out/envw.c" -o "$out/envw.o" && pie "$out/envw.o" -o "$out/envw" \
  && "$cc" -c "$out/sp.c" -o "$out/sp.o" \
  && ld -pie --no-dynamic-linker -z now --emit-relocs "$out/start.o" "$out/sp.o" -o "$out/staticpie" \
  && ld -pie -z now -z relro --emit-relocs --dynamic-linker=/lib/ld-musl-x86_64.so.1 "$out/start.o" "$out/sp.o" -o "$out/muslpie" \
  && gcc -pie -fpie -Wl,-z,now,-z,relro,--dynamic-linker=/lib/ld-musl-x86_64.so.1 "$out/dyn.c" -o "$out/muslpie-glibcver" \
  && printf 'int obj = 4;\nlong labs(long a) { return a < 0 ? -a : a; }\n' > "$out/musl-stub.c" && mkdir -p "$out/musl-stub" \
  && gcc -shared -nodefaultlibs -fPIC -Wl,-z,now,-soname,libc.so "$out/musl-stub.c" -o "$out/musl-stub/libc.so" \
  && printf 'long labs(long);\nint main(void) { return (int)labs(-3); }\n' > "$out/muslimp.c" \
  && "$cc" -c "$out/muslimp.c" -o "$out/muslimp.o" \
  && ld -pie -z now -z relro --emit-relocs --dynamic-linker=/lib/ld-musl-x86_64.so.1 "$out/start.o" "$out/muslimp.o" \
       -L"$out/musl-stub" -lc -o "$out/muslimp" \
  && printf 'extern int obj;\nint main(void) { return obj; }\n' > "$out/muslcopy.c" \
  && gcc -c -O2 -fno-pic -fno-asynchronous-unwind-tables "$out/muslcopy.c" -o "$out/muslcopy.o" \
  && ld -pie -z now -z relro --dynamic-linker=/lib/ld-musl-x86_64.so.1 "$out/start.o" "$out/muslcopy.o" \
       -L"$out/musl-stub" -lc -o "$out/muslcopy" \
  && as "$out/movabs.s" -o "$out/movabs.o" && pie "$out/sp.o" "$out/movabs.o" -o "$out/textrel" 2>/dev/null \
  || fail "link the PIEs"
checka() { "$cc" --check-image="$1" --c-unit="$fxa/a.c" --c-unit="$fxa/b.c" --foreign=putchar:1 "${@:2}"; }
# Runs with addr-data's output and status (36), under the given launcher.
runad() { "${@:2}" "$1" > "$out/run.out"; [ $? -eq 36 ] && cmp -s "$fxa/expected.stdout" "$out/run.out"; }
# Runs a PIE once under the given launcher with the loader's auxiliary
# vector shown (LD_SHOW_AUXV): the program's own output goes to run.out,
# its standard error to run.err, its status to run.rc (negative for a
# signal), and the last AT_ENTRY (the program's entry point plus the
# bias, after a launcher's own) to run.entry.
biasrun() {
  python3 -I -c 'import os, subprocess, sys
with open(sys.argv[1], "wb") as o, open(sys.argv[2], "wb") as e:
    print(subprocess.run(sys.argv[3:], stdout=o, stderr=e, env=dict(os.environ, LD_SHOW_AUXV="1")).returncode)' \
    "$out/run.raw" "$out/run.err" "${@:2}" "$1" > "$out/run.rc"
  awk '!/^AT_/' "$out/run.raw" > "$out/run.out"
  awk '/^AT_ENTRY:/ { e = $2 } END { print e }' "$out/run.raw" > "$out/run.entry"
}
# Each run must leave standard error empty: under -z now, a symbol the
# loader cannot bind stops it before main with a message there (and
# status 127), so an empty run.err shows that the loader got to main.
ad_ok() { [ ! -s "$out/run.err" ] && [ "$(cat "$out/run.rc")" -eq 36 ] && cmp -s "$fxa/expected.stdout" "$out/run.out"; }
opt_ok() { [ ! -s "$out/run.err" ] && [ "$(cat "$out/run.rc")" -eq 5 ]; }
# dyn_ok (above) checks dynMain's runs.
# Runs a PIE twice with randomisation, where each run must satisfy OK and,
# with ASLR on, the two biases must differ. Where the host allows turning
# randomisation off (setarch -R: a container's seccomp profile may refuse
# the personality call), it also runs once at the fixed base.
pie_runs() {
  local name=$1 prog=$2 ok=$3 e1 e2 e3 e4
  biasrun "$prog" && $ok || { fail "$name: the first run"; return; }
  e1=$(cat "$out/run.entry")
  biasrun "$prog" && $ok || { fail "$name: the second run"; return; }
  e2=$(cat "$out/run.entry")
  # Each run records its entry (#169's fourth review): a hex AT_ENTRY.
  case "$e1" in 0x[0-9a-f]*) ;; *) fail "$name: the first run recorded no AT_ENTRY ('$e1')"; return ;; esac
  case "$e2" in 0x[0-9a-f]*) ;; *) fail "$name: the second run recorded no AT_ENTRY ('$e2')"; return ;; esac
  # Randomized unless the sysctl is 0 or this shell inherited
  # ADDR_NO_RANDOMIZE (0x0040000, `setarch -R`; #169's sixth review).
  local pers
  pers=$(cat /proc/self/personality 2>/dev/null) || pers=0
  if [ "$(cat /proc/sys/kernel/randomize_va_space)" != 0 ] && (( (0x$pers & 0x0040000) == 0 )); then
    # Two random bases may coincide: up to three more runs, each checked,
    # for a second bias (#169's fifteenth review).
    local k
    for k in 1 2 3; do
      [ "$e1" != "$e2" ] && break
      biasrun "$prog" && $ok || { fail "$name: a further run"; return; }
      e2=$(cat "$out/run.entry")
      case "$e2" in 0x[0-9a-f]*) ;; *) fail "$name: a further run recorded no AT_ENTRY ('$e2')"; return ;; esac
    done
    [ "$e1" != "$e2" ] || { fail "$name: five random runs at one bias (AT_ENTRY $e1)"; return; }
  fi
  # Two random biases are claimed only when the entries differ (#169's
  # twelfth review).
  local runs="at two random biases (AT_ENTRY $e1, $e2)"
  [ "$e1" == "$e2" ] && runs="twice with randomisation off here (AT_ENTRY $e1 both times)"
  if setarch "$(uname -m)" -R true 2>/dev/null; then
    # Twice at the fixed base: both runs at one bias.
    biasrun "$prog" setarch "$(uname -m)" -R && $ok || { fail "$name: the first run at the fixed base"; return; }
    e3=$(cat "$out/run.entry")
    case "$e3" in 0x[0-9a-f]*) ;; *) fail "$name: the run at the fixed base recorded no AT_ENTRY ('$e3')"; return ;; esac
    biasrun "$prog" setarch "$(uname -m)" -R && $ok || { fail "$name: the second run at the fixed base"; return; }
    e4=$(cat "$out/run.entry")
    [ "$e3" == "$e4" ] || { fail "$name: two runs at the fixed base at different biases ($e3, $e4)"; return; }
    pass "$name runs $runs and twice at the fixed base ($e3)"
  else pass "$name runs $runs (setarch -R is not allowed here)"; fi
}
if checka "$out/adpie" 2>"$out/err"; then pass "addr-data's units as a PIE pass"
else fail "addr-data's PIE must pass: $(head -5 "$out/err")"; fi
pie_runs "addr-data's PIE (relative relocations)" "$out/adpie" ad_ok
# Segments aligned to 2 MiB (#169's seventh review): the check passes,
# and at each run the kernel's bias (AT_ENTRY - e_entry) is a multiple
# of the alignment, as BiasOk (rule 3) assumes.
LC_ALL=C readelf -lW "$out/adpie-2m" > "$out/2m.l" 2>&1; LC_ALL=C readelf -hW "$out/adpie-2m" > "$out/2m.h" 2>&1
e2m=$(awk '/Entry point address:/ { print $4 }' "$out/2m.h")
if ! awk '/^ *LOAD/ { n++; if ($NF != "0x200000") bad = 1 } END { exit !(n > 0 && !bad) }' "$out/2m.l"; then
  fail "addr-data's PIE with -z max-page-size=0x200000 must align every PT_LOAD to 2 MiB"
elif ! checka "$out/adpie-2m" 2>"$out/err"; then fail "addr-data's 2 MiB-aligned PIE must pass: $(head -5 "$out/err")"
else
  why=  # a failed run or a wrong bias, reported apart (#169's sixteenth review)
  for run in 1 2; do
    biasrun "$out/adpie-2m" && ad_ok || { why="run $run failed"; break; }
    e=$(cat "$out/run.entry")
    case "$e" in 0x[0-9a-f]*) ;; *) why="run $run's entry ($e) is not an address"; break ;; esac
    (( (e - e2m) % 0x200000 == 0 && e > e2m )) || { why="run $run's bias ($e - $e2m) is not a positive multiple of 2 MiB"; break; }
  done
  if [ -z "$why" ]; then pass "addr-data's 2 MiB-aligned PIE passes and runs at biases that are multiples of 2 MiB"
  else fail "addr-data's 2 MiB-aligned PIE: $why"; fi
fi
if checka "$out/adpie-ibt" 2>"$out/err" && runad "$out/adpie-ibt"; then pass "addr-data's PIE with IBT PLT entries passes (and runs)"
else fail "addr-data's PIE with -z ibtplt must pass and run: $(head -5 "$out/err")"; fi
# Foreign thread-local storage (issue #290, item 2; Target/Elf.lean,
# *Foreign thread-local storage*): addr-data's units linked with gcc's
# tls.c, whose _Thread_local objects give the image a PT_TLS, a .tdata
# (with a relative relocation in the PIE) and a .tbss whose addresses ld gives to
# the next section too. As a PIE, as a non-PIE and through the driver,
# the image passes and runs; each malformed PT_TLS, and each of our
# pieces or symbols made thread-local, is refused for its reason.
# lean-cc's own units still refuse a retained thread-local definition
# (and every reference that needs a thread-local symbol after
# elaboration and pruning).
gcc -c -O2 -fpie "$src/tls.c" -o "$out/tls.o" \
  && pie "$out/ad-a.o" "$out/ad-b.o" "$out/tls.o" -o "$out/tlspie" \
  && gcc -no-pie -Wl,-z,now,--emit-relocs "$out/ad-a.o" "$out/ad-b.o" "$out/tls.o" -o "$out/tlsnopie" \
  || fail "link the foreign-TLS images"
LC_ALL=C readelf -lW "$out/tlspie" > "$out/tls.l" 2>&1
LC_ALL=C readelf -SW "$out/tlspie" 2>&1 | sed -n 's/^ *\[ *[0-9]*\] //p' > "$out/tls.s"
# .tbss's address and size, and the address and size of the first
# nonempty allocated section after it that is not thread-local.
read -r tba tbs < <(awk '$1 == ".tbss" { print $3, $5 }' "$out/tls.s")
read -r tna tns < <(awk 'f && $7 ~ /A/ && $7 !~ /T/ && $5 !~ /^0+$/ { print $3, $5; exit } $1 == ".tbss" { f = 1 }' "$out/tls.s")
if [ "$(grep -c '^ *TLS ' "$out/tls.l")" -ne 1 ] || [ -z "$tba" ] || [ -z "$tna" ] \
  || (( 16#$tna >= 16#$tba + 16#$tbs || 16#$tba >= 16#$tna + 16#$tns )); then
  fail "tls.c's PIE must have one PT_TLS and a .tbss overlapping the next section's addresses"
elif [ "$(LC_ALL=C readelf -sW "$out/tlspie" | awk -v i="$(LC_ALL=C readelf -SW "$out/tlspie" | sed -n 's/^ *\[ *\([0-9]*\)\] \.tbss .*/\1/p')" '$8 ~ /^__preinit_array_(start|end)$/ && $4 == "NOTYPE" && $7 == i { n++ } END { print n + 0 }')" != 2 ]; then
  fail "tls.c's PIE must have the empty .preinit_array's bounds at .tbss's index"
elif checka "$out/tlspie" 2>"$out/err"; then pass "a PIE with a foreign object's thread-local storage passes"
else fail "the foreign-TLS PIE must pass: $(head -5 "$out/err")"; fi
# Each run must also have run tls.c's constructor, which checked the
# main thread's TLS (tls_ran: its mark, removed for the next run).
export VCC_TLS_MARK="$out/tls.mark"
# A mark that cannot be removed fails the test (a later run could claim it).
tls_clear() { rm -f "$VCC_TLS_MARK" && [ ! -e "$VCC_TLS_MARK" ] || { fail "cannot remove the TLS run mark $VCC_TLS_MARK"; return 1; }; }
tls_ran() { local m; m=$(cat "$VCC_TLS_MARK" 2>/dev/null); tls_clear && [ "$m" == ok ]; }
# Each launch starts with no mark, so that it cannot claim an earlier one.
tlsrun() { tls_clear && runad "$@"; }
tls_ok() { ad_ok && tls_ran; }
tls_clear && pie_runs "the foreign-TLS PIE" "$out/tlspie" tls_ok
if checka "$out/tlsnopie" 2>"$out/err" && tlsrun "$out/tlsnopie" && tls_ran; then
  pass "a non-PIE with a foreign object's thread-local storage passes (and runs)"
else fail "the foreign-TLS non-PIE must pass and run: $(head -5 "$out/err")"; fi
if "$cc" -fvcc-require-image-check "$fxa/a.c" "$fxa/b.c" "$out/tls.o" -o "$out/tlsdrv" 2>"$out/err" && tlsrun "$out/tlsdrv" && tls_ran; then
  pass "-fvcc-require-image-check: a link with a foreign object's thread-local storage is checked (and runs)"
else fail "the driver's foreign-TLS link must be checked and run: $(head -5 "$out/err")"; fi
# The same link with a disassembler that cannot run: the driver's image
# check ran, so the link fails for it.
reject "the driver's foreign-TLS link runs the image check" "independent disassembler: cannot run /nonexistent/objdump" \
  env VCC_OBJDUMP=/nonexistent/objdump "$cc" -fvcc-require-image-check "$fxa/a.c" "$fxa/b.c" "$out/tls.o" -o "$out/tlsdrv-noobj"
# A .tbss aligned to 64 after a 4-byte .tdata, with padding between: PT_TLS's p_align is 64,
# and the run checks the main thread's copy (status 95 otherwise) and
# leaves its mark.
: >"$out/err"
if gcc -c -O2 -fpie "$src/tls-align.c" -o "$out/tls-align.o" \
  && pie "$out/ad-a.o" "$out/ad-b.o" "$out/tls-align.o" -o "$out/tlsalign" \
  && [ "$(LC_ALL=C readelf -lW "$out/tlsalign" | awk '$1 == "TLS" { print $NF }')" == 0x40 ] \
  && read -r tav taf < <(LC_ALL=C readelf -lW "$out/tlsalign" | awk '$1 == "TLS" { print $3, $5 }') \
  && tab=$(LC_ALL=C readelf -SW "$out/tlsalign" | sed -n 's/^ *\[ *[0-9]*\] //p' | awk '$1 == ".tbss" { print $3 }') && [ -n "$tab" ] \
  && (( 16#${tav#0x} + 16#${taf#0x} < 16#$tab )) \
  && checka "$out/tlsalign" 2>"$out/err" && tlsrun "$out/tlsalign" && tls_ran; then
  pass "a PIE with a foreign object's 64-byte-aligned TLS passes (and runs)"
else fail "the 64-byte-aligned foreign-TLS PIE must pass and run: $(head -5 "$out/err")"; fi
# A .tdata aligned to 8192, above the page: PT_TLS's p_align is 8192, and
# the run checks the main thread's copy (status 95 otherwise).
: >"$out/err"
if gcc -c -O2 -fpie "$src/tls-align8k.c" -o "$out/tls-align8k.o" \
  && pie "$out/ad-a.o" "$out/ad-b.o" "$out/tls-align8k.o" -o "$out/tlsalign8k" \
  && [ "$(LC_ALL=C readelf -lW "$out/tlsalign8k" | awk '$1 == "TLS" { print $NF }')" == 0x2000 ] \
  && checka "$out/tlsalign8k" 2>"$out/err" && tlsrun "$out/tlsalign8k" && tls_ran; then
  pass "a PIE with a foreign object's 8192-byte-aligned TLS passes (and runs)"
else fail "the 8192-byte-aligned foreign-TLS PIE must pass and run: $(head -5 "$out/err")"; fi
# GCC's zero-length thread-local array (a size-0 STT_TLS symbol) passes.
: >"$out/err"
if gcc -c -O2 -fpie "$src/tls-empty.c" -o "$out/tls-empty.o" \
  && pie "$out/ad-a.o" "$out/ad-b.o" "$out/tls-empty.o" -o "$out/tlsempty" \
  && LC_ALL=C readelf -sW "$out/tlsempty" | awk '$8 == "tls_none" && $4 == "TLS" && $3 == 0 { f = 1 } END { exit !f }' \
  && checka "$out/tlsempty" 2>"$out/err" && runad "$out/tlsempty"; then
  pass "a PIE with a foreign zero-length thread-local array passes (and runs)"
else fail "the zero-length foreign-TLS PIE must pass and run: $(head -5 "$out/err")"; fi
# A zero-filled TLS template above 4 GiB (p_filesz 0) passes; it is not
# run (the loader would allocate it).
: >"$out/err"
if gcc -c -O2 -fpie "$src/tls-big.c" -o "$out/tls-big.o" \
  && pie "$out/ad-a.o" "$out/ad-b.o" "$out/tls-big.o" -o "$out/tlsbig" \
  && [ "$(LC_ALL=C readelf -lW "$out/tlsbig" | awk '$1 == "TLS" { print $5, $6 }')" == "0x000000 0x100000001" ] \
  && timeout 120 "$cc" --check-image="$out/tlsbig" --c-unit="$fxa/a.c" --c-unit="$fxa/b.c" --foreign=putchar:1 2>"$out/err"; then
  pass "a PIE with a foreign zero-filled TLS template above 4 GiB passes"
else fail "the 4 GiB foreign-TLS PIE must pass: $(head -5 "$out/err")"; fi
# GNU ld's bounds of a thread-local section
# (__start_my_tls, __stop_my_tls: STT_NOTYPE, size 0), and its default
# script's __tdata_start marker, pass: the linked bound symbols are
# accepted and addr-data's program runs (its main calls no accessor).
: >"$out/err"
if gcc -c -O2 -fpie "$src/tls-bound.c" -o "$out/tls-bound.o" \
  && pie "$out/ad-a.o" "$out/ad-b.o" "$out/tls-bound.o" -o "$out/tlsbound" \
  && mti=$(LC_ALL=C readelf -SW "$out/tlsbound" | sed -n 's/^ *\[ *\([0-9]*\)\] my_tls .* WAT .*/\1/p') && [ -n "$mti" ] \
  && LC_ALL=C readelf -sW "$out/tlsbound" | awk -v i="$mti" -v t="$(LC_ALL=C readelf -SW "$out/tlsbound" | sed -n 's/^ *\[ *\([0-9]*\)\] /\1 /p' | awk '$8 ~ /T/ { printf "%s ", $1 }')" 'BEGIN { split(t, a, " "); for (k in a) tls[a[k]] = 1 } (($8 == "__start_my_tls" || $8 == "__stop_my_tls") && $7 == i || $8 == "__tdata_start" && !(($7) in tls)) && $4 == "NOTYPE" && $3 == 0 { n++ } END { exit n != 3 }' \
  && checka "$out/tlsbound" 2>"$out/err" && runad "$out/tlsbound"; then
  pass "a PIE whose foreign object refers to TLS section bounds (__start/__stop, __tdata_start) passes, and addr-data runs"
else fail "the TLS-bounds PIE must pass and run: $(head -5 "$out/err")"; fi
# With __start/__stop exported (--export-dynamic-symbol), they are
# dynamic symbols too; it passes.
: >"$out/err"
if pie -Wl,--export-dynamic-symbol=__start_my_tls,--export-dynamic-symbol=__stop_my_tls "$out/ad-a.o" "$out/ad-b.o" "$out/tls-bound.o" -o "$out/tlsbounddyn" \
  && mtd=$(LC_ALL=C readelf -SW "$out/tlsbounddyn" | sed -n 's/^ *\[ *\([0-9]*\)\] my_tls .* WAT .*/\1/p') && [ -n "$mtd" ] \
  && LC_ALL=C readelf -W --dyn-syms "$out/tlsbounddyn" | awk -v i="$mtd" '($8 == "__start_my_tls" || $8 == "__stop_my_tls") && $4 == "NOTYPE" && $7 == i { n++ } END { exit n != 2 }' \
  && checka "$out/tlsbounddyn" 2>"$out/err" && runad "$out/tlsbounddyn"; then
  pass "exported TLS section bounds pass, and addr-data runs"
else fail "the PIE exporting TLS section bounds must pass and run: $(head -5 "$out/err")"; fi
# GNU ld's absolute alias of a thread-local symbol (STT_TLS at SHN_ABS,
# its value a TLS offset) passes.
: >"$out/err"
if pie "$out/ad-a.o" "$out/ad-b.o" "$out/tls.o" -Wl,--defsym,tls_alias=tls_count+0 -o "$out/tlsabs" \
  && LC_ALL=C readelf -sW "$out/tlsabs" | awk '$8 == "tls_alias" && $4 == "TLS" && $7 == "ABS" { f = 1 } END { exit !f }' \
  && checka "$out/tlsabs" 2>"$out/err" && tlsrun "$out/tlsabs" && tls_ran; then
  pass "a PIE with an absolute alias of a foreign thread-local symbol passes (and runs)"
else fail "the absolute-TLS-alias PIE must pass and run: $(head -5 "$out/err")"; fi
unset VCC_TLS_MARK
# Each refusal names its header: PT_TLS's (and PT_GNU_STACK's, which
# tlsdup turns into a second PT_TLS) index in the program-header table,
# .comment's and .tdata's in the section-header table.
phidx() { awk -v t="$1" '/^Program Headers:/ { p = 1; next } p && /^ *$/ { exit } p && /^  [A-Z]/ && $1 != "Type" { if ($1 == t) { print n; exit } n++ }' "$out/tls.l"; }
# reject, with a second fixed string the same diagnostic line must also
# contain (one verdict per case).
reject_at() {
  local name=$1 want=$2 also=$3; shift 3
  if "$@" 2>"$out/err" >/dev/null; then fail "$name: accepted"
  elif grep -F -- "$want" "$out/err" | grep -F -- "$also" >/dev/null; then pass "$name: rejected ($want ... $also)"
  else fail "$name: wrong reason: $(head -3 "$out/err")"; fi
}
shidx() { LC_ALL=C readelf -SW "$out/tlspie" | sed -n "s/^ *\[ *\([0-9]*\)\] $1 .*/\1/p"; }
tph=$(phidx TLS); sph=$(phidx GNU_STACK); csh=$(shidx .comment); dsh=$(shidx .tdata)
[ -n "$tph" ] && [ -n "$sph" ] && [ -n "$csh" ] && [ -n "$dsh" ] || fail "the foreign-TLS PIE's header indices ($tph, $sph, $csh, $dsh)"
# The check's verdict does not depend on the initialization image's
# contents: a byte of tls_count's initializer changed, it passes as before (the run, whose
# constructor checks the value, is not made). The byte's offset in .tdata
# is read from the linked symbol (its TLS-block offset) and PT_TLS, and
# must be in .tdata and in no dynamic relocation's field.
tcv=$(LC_ALL=C readelf -sW "$out/tlspie" | awk '$8 == "tls_count" && $4 == "TLS" { print $2; exit }')
tlv=$(awk '$1 == "TLS" { print $3 }' "$out/tls.l")
read -r tda tdz < <(awk '$1 == ".tdata" { print $3, $5 }' "$out/tls.s")
# tls_ptr, the word the loader relocates: an eight-byte STT_TLS whose
# template word (PT_TLS's p_vaddr plus its value) has an
# R_X86_64_RELATIVE among the dynamic relocations.
read -r tpv tpz < <(LC_ALL=C readelf -sW "$out/tlspie" | awk '$8 == "tls_ptr" && $4 == "TLS" { print $2, $3; exit }')
LC_ALL=C readelf -rDW "$out/tlspie" > "$out/tls.r" 2>&1; trs=$?
ishex() { [[ $1 =~ ^(0x)?[0-9a-fA-F]+$ ]]; }
if [ "$trs" -ne 0 ]; then
  fail "readelf -rDW of the foreign-TLS PIE failed: $(head -3 "$out/tls.r")"
elif ! { ishex "$tcv" && ishex "$tlv" && ishex "$tda" && ishex "$tdz"; }; then
  fail "the foreign-TLS PIE's tls_count, PT_TLS or .tdata field is missing (tcv=$tcv tlv=$tlv tda=$tda tdz=$tdz)"
else
if ! ishex "$tpv" || [ "$tpz" != 8 ]; then
  fail "the foreign-TLS PIE's tls_ptr is not an eight-byte STT_TLS ($tpv, $tpz)"
elif awk -v a="$(printf '%016x' $(( 16#${tlv#0x} + 16#$tpv )))" '$1 == a && $3 == "R_X86_64_RELATIVE" { f = 1 } END { exit !f }' "$out/tls.r"; then
  pass "the loader relocates tls_ptr's template word (R_X86_64_RELATIVE at p_vaddr + st_value)"
else fail "no R_X86_64_RELATIVE at tls_ptr's template word ($tlv + $tpv)"; fi
tco=$(( 16#${tlv#0x} + 16#$tcv - 16#$tda ))
# The scan of the dynamic relocations' fields (readelf -D: the tables the
# dynamic section names, not the retained ones) must itself succeed
# (status 0: none meets the byte's word; 1: one does; else it failed).
# It takes every field as eight bytes, which holds for this fixture's
# relocations; an R_X86_64_COPY, whose field is its symbol's size, fails
# the scan.
python3 -I -c '
import re, sys
a = int(sys.argv[1])
seen = 0
for line in open(sys.argv[2]):
    m = re.match(r"([0-9a-f]{16})\s+[0-9a-f]{16}\s+R_X86_64_", line)
    if m:
        if "R_X86_64_COPY" in line:
            sys.exit(3)
        seen += 1
        o = int(m.group(1), 16)
        if o < a + 4 and a < o + 8:
            sys.exit(1)
sys.exit(0 if seen else 2)
' $(( 16#$tda + tco )) "$out/tls.r"; tsc=$?
if (( tco < 0 || tco + 4 > 16#$tdz )) || [ "$tsc" -ne 0 ]; then
  fail "tls_count's initializer is not a byte of .tdata outside every relocation field ($tcv, $tco)"
elif ! corrupt_from tlspie tls-byte secbyte .tdata $tco; then :
elif checka "$out/tls-byte" 2>"$out/err"; then
  pass "a PIE whose TLS initializer byte changed passes as before"
else fail "a changed TLS initializer byte must not change the check's answer: $(head -5 "$out/err")"; fi
fi
corrupt_from tlspie tls-dup tlsdup \
  && reject "a second PT_TLS" "program header $sph: a second PT_TLS (the first is program header $tph)" checka "$out/tls-dup"
# The corruptions follow the linked p_align (tal, a power of two of at
# least 2): p_align + 1, p_vaddr + tal / 2, p_offset + tal.
tal=$(awk '$1 == "TLS" { print $NF }' "$out/tls.l")
if [ -z "$tal" ] || (( tal < 2 || (tal & (tal - 1)) != 0 )); then fail "the foreign-TLS PIE's PT_TLS p_align ($tal) is not a power of two of at least 2"; tal=16; fi
corrupt_from tlspie tls-pow2 tls align 1 \
  && reject "PT_TLS's p_align not a power of two" "program header $tph: PT_TLS: p_align $((tal + 1)) is not a power of two" checka "$out/tls-pow2"
corrupt_from tlspie tls-mis tls vaddr $((tal / 2)) \
  && reject_at "PT_TLS's p_vaddr misaligned (not congruent to p_offset)" "program header $tph: PT_TLS: p_vaddr" "are not congruent modulo p_align $((tal))" checka "$out/tls-mis"
corrupt_from tlspie tls-fsz tls filesz 0x3000 \
  && reject "PT_TLS's p_filesz above its p_memsz" "program header $tph: PT_TLS: p_filesz exceeds p_memsz" checka "$out/tls-fsz"
corrupt_from tlspie tls-off tls offset $((tal)) \
  && reject_at "PT_TLS's initialization image at another file offset" "program header $tph: PT_TLS: its initialization image" "is not mapped from the file, readable, at p_vaddr" checka "$out/tls-off"
corrupt_from tlspie tls-data tlsat .data \
  && reject "PT_TLS moved onto our .data" "section header $dsh: thread-local section .tdata is not inside PT_TLS's initialization image" checka "$out/tls-data"
corrupt_from tlspie tls-meet allocdup .comment .tdata \
  && reject "a section that is not thread-local over the initialization image" "section header $csh: section .comment meets PT_TLS's initialization image" checka "$out/tls-meet"
tlsanc=$(nm "$out/tlspie" | awk '$3 ~ /^__vcc_data\.Lva/ { print $3; exit }')
[ -n "$tlsanc" ] || fail "the foreign-TLS PIE has no anchor of a.c's .data"
corrupt_from tlspie tls-anchor symsec "$tlsanc" .tdata \
  && reject "an anchor of ours in .tdata (not STT_TLS)" "symbol $tlsanc is defined in a thread-local section but is not STT_TLS" checka "$out/tls-anchor"
corrupt_from tlspie tls-sym symtype table 6 \
  && reject "our object table's symbol made STT_TLS, outside a thread-local section" "thread-local symbol table is not defined in a thread-local section" checka "$out/tls-sym"
corrupt_from tls-sym tls-sym2 symsec table .tdata \
  && reject "our object table's symbol made STT_TLS in .tdata (its st_value still table's address, which the check must not take as one)" 'ImageError.symbol "table"' checka "$out/tls-sym2"
printf '_Thread_local int own = 1;\nint main(void) { return 0; }\n' > "$out/owntls.c"
reject_at "_Thread_local defined in a unit of ours" "thread-local storage is a later slice" "[slice.global]" "$cc" -c "$out/owntls.c" -o "$out/owntls.o"
# A use of a thread-local object declared, not defined, in the unit is
# refused too; an unused declaration, which needs no object (C17 6.9p5),
# passes.
printf 'extern _Thread_local int own;\nint main(void) { return own; }\n' > "$out/owntls-use.c"
reject_at "a thread-local object used, not defined, in a unit of ours" "thread-local storage is a later slice" "[slice.global]" "$cc" -c "$out/owntls-use.c" -o "$out/owntls-use.o"
printf 'extern _Thread_local int own;\nint main(void) { return 0; }\n' > "$out/owntls-decl.c"
if "$cc" -c "$out/owntls-decl.c" -o "$out/owntls-decl.o" 2>"$out/err"; then pass "an unused extern _Thread_local declaration in a unit of ours passes"
else fail "an unused extern _Thread_local declaration must pass: $(head -3 "$out/err")"; fi
# Without --emit-relocs (#169's third review): no retained relocations,
# so the check reads our address words from the bytes and the relative
# relocations alone; it passes silently and runs, and a changed addend
# is still refused.
LC_ALL=C readelf -S "$out/adpie-norel" > "$out/norel.S" 2>&1 || fail "readelf -S of addr-data's PIE without --emit-relocs"
if grep -q '\.rela\.\(text\|data\)' "$out/norel.S"; then
  fail "addr-data's PIE without --emit-relocs must keep no static relocations"
elif checka "$out/adpie-norel" > "$out/norel.out" 2>"$out/err" && [ ! -s "$out/norel.out" ] && runad "$out/adpie-norel"; then
  pass "addr-data's PIE without --emit-relocs passes (no output) and runs"
else fail "addr-data's PIE without --emit-relocs must pass silently and run: $(head -5 "$out/err")"; fi
corrupt_from adpie-norel adpie-norel-addend reladdat .rela.dyn cursor 4 \
  && reject "PIE without --emit-relocs: a relative relocation's addend changed" "a bias relocation at 0x" checka "$out/adpie-norel-addend"
# A 4 GiB .bss of ours (#169's fourth review): the check indexes our
# pieces with a few entries each, whatever their size, so it passes in
# seconds, and the PIE runs (big[2^32-1] + *p = 6).
cat > "$out/big.c" <<'C'
char big[4294967296];
int x = 5;
int *p = &x;
int main(void) { big[4294967295] = 1; return *p + big[4294967295]; }
C
if "$cc" -c "$out/big.c" -o "$out/big.o" && pie "$out/big.o" -o "$out/bigpie" \
   && timeout 60 "$cc" --check-image="$out/bigpie" --c-unit="$out/big.c" 2>"$out/err"; then
  "$out/bigpie"; rc=$?
  if [ "$rc" -eq 6 ]; then pass "a PIE with a 4 GiB .bss of ours passes the check (within 60 s) and runs"
  else fail "the PIE with a 4 GiB .bss must run with status 6, not $rc"; fi
else fail "a PIE with a 4 GiB .bss of ours must pass the check within 60 s: $(head -3 "$out/err")"; fi
if checkd "$out/dynm-pie" 2>"$out/err"; then pass "dynMain (libc.so.6's labs and environ) as a PIE passes"
else fail "dynMain's PIE must pass: $(head -5 "$out/err")"; fi
pie_runs "dynMain's PIE" "$out/dynm-pie" dyn_ok
# The PIE's dynamic relocations name optind symbolically (#169's ninth
# review): p's R_X86_64_64 and the copy's R_X86_64_COPY, so the check's
# lookup walk is exercised, not a relative relocation.
optrels() {
  LC_ALL=C readelf -rW "$1" > "$out/optrel.txt" 2>&1 \
    && awk '/^Relocation section/ { d = index($0, "\x27.rela.dyn\x27") > 0 }
      d && / R_X86_64_64 .* optind@[^ ]* \+ 0$/ { a = 1 } d && / R_X86_64_64 .* optind@[^ ]* \+ 4$/ { b = 1 }
      d && / R_X86_64_COPY .* optind@/ { c = 1 }
      END { exit !(a && b && c) }' "$out/optrel.txt"
}
for v in optpie optpie-sysv; do
  optrels "$out/$v" && pass "$v's .rela.dyn has optind's R_X86_64_64 (addends 0 and 4) and R_X86_64_COPY" \
    || fail "$v's .rela.dyn must have optind's R_X86_64_64 (addends 0 and 4) and R_X86_64_COPY"
done
# Linked with --hash-style=gnu (#169's twelfth review), so that the
# reader's walk is the DT_GNU_HASH one whatever ld's default style.
LC_ALL=C readelf -d "$out/optpie" > "$out/optpie.d" 2>&1
if ! grep -q '(GNU_HASH)' "$out/optpie.d"; then
  fail "opt.c's --hash-style=gnu PIE must have DT_GNU_HASH"
elif "$cc" --check-image="$out/optpie" --c-unit="$out/opt.c" 2>"$out/err"; then
  pass "the address of a copied object (optind) in a PIE with DT_GNU_HASH passes"
else fail "opt.c's PIE must pass: $(head -5 "$out/err")"; fi
pie_runs "opt.c's PIE (a copied object's R_X86_64_64)" "$out/optpie" opt_ok
# A lookup miss through the whole check (#169's sixteenth review):
# optind stays defined and its relocations intact, but its GNU hash
# chain entry no longer matches its name's hash, so the walk from the
# executable, glibc's and the reader's, misses it: optind's R_X86_64_64
# relocations would bind to the C library's optind, writing a foreign
# address into our data, and the check refuses the image (not run).
corrupt_from optpie optpie-miss gnuhashmiss optind \
  && reject "a PIE whose GNU hash walk misses its copied optind" \
    "the dynamic loader writes" "$cc" --check-image="$out/optpie-miss" --c-unit="$out/opt.c"
LC_ALL=C readelf -rW "$out/mixpie" > "$out/mix.r" 2>&1
if ! awk '/^Relocation section/ { d = index($0, "\x27.rela.dyn\x27") > 0; next }
    d && / R_X86_64_RELATIVE / { if (!rel) rel = NR; if ("x" $1 > ro) ro = "x" $1 }
    d && / R_X86_64_64 .* optind@/ { if (!sym) sym = NR; if (ro != "" && "x" $1 < ro) inv = 1 }
    END { exit !(rel && sym && rel < sym && inv) }' "$out/mix.r"; then  # fixed-width hex, compared as strings
  # inv: a symbolic entry listed after a relative one whose field lies
  # after its own (#169's seventeenth review).
  fail "mix.c's PIE must list its relative relocations first, one of them after a later symbolic one's field"
elif "$cc" --check-image="$out/mixpie" --c-unit="$out/mix.c" 2>"$out/err"; then
  pass "a PIE whose relative relocations come first but lie after its symbolic ones passes"
  pie_runs "mix.c's PIE (relative and copied-object relocations out of address order)" "$out/mixpie" opt_ok
else fail "mix.c's PIE must pass: $(head -5 "$out/err")"; fi
# The same with only DT_HASH (#169's fifth review): the reader's lookup
# walk finds optind@GLIBC_2.2.5 through a table of several buckets (ld
# gives it three, and optind's is bucket 0; ElfTests' pie_bias_relocs
# walks from a nonzero bucket, #169's sixth review).
LC_ALL=C readelf -SW "$out/optpie-sysv" > "$out/sysv.S" 2>&1; LC_ALL=C readelf -I "$out/optpie-sysv" > "$out/sysv.I" 2>&1
if grep -q '\.gnu\.hash' "$out/sysv.S" || ! grep -q '^ *\[.*\] \.hash ' "$out/sysv.S" \
   || grep -q 'total of 1 bucket' "$out/sysv.I"; then
  fail "opt.c's --hash-style=sysv PIE must have only DT_HASH, with more than one bucket"
elif "$cc" --check-image="$out/optpie-sysv" --c-unit="$out/opt.c" 2>"$out/err"; then
  pass "the address of a copied object in a PIE with only DT_HASH (several buckets) passes"
  pie_runs "opt.c's DT_HASH-only PIE" "$out/optpie-sysv" opt_ok
else fail "opt.c's DT_HASH-only PIE must pass: $(head -5 "$out/err")"; fi
reject "PIE: the address of an object the image does not copy (address only)" 'LinkError.undefinedRef 0 "optind"' \
  "$cc" --check-image="$out/optonly" --c-unit="$out/optonly.c"
reject "PIE: the address of a weak copied object (environ)" "a dynamic relocation), which meets our pieces" \
  "$cc" --check-image="$out/envw" --c-unit="$out/envw.c"
# The loader writes beta + r_addend into a relative relocation's field
# whatever the file holds there, so a changed file word with the addend
# kept still passes, and runs (docs/design/CODE-MODELS.md, section 3).
corrupt_from adpie adpie-fileword symword cursor 0xdeadbeef && chmod +x "$out/adpie-fileword" && if checka "$out/adpie-fileword" 2>"$out/err" \
    && runad "$out/adpie-fileword"; then pass "PIE: a relative relocation's file word changed, its addend kept, passes and runs"
else fail "PIE: the addend, not the file word, is the field's value: $(head -5 "$out/err")"; fi
corrupt_from adpie adpie-addend reladdat .rela.dyn cursor 4 \
  && reject "PIE: a relative relocation's addend changed" "a bias relocation at 0x" checka "$out/adpie-addend"
corrupt_from adpie adpie-move relmove .rela.dyn cursor table \
  && reject "PIE: a relative relocation moved off our word" "no bias relocation relocates it" checka "$out/adpie-move" \
  && reject "PIE: a relative relocation moved onto a constant of ours" "a bias relocation of our pieces at no address word of ours" \
    checka "$out/adpie-move"
# DT_RELACOUNT 0 (#169's tenth review): glibc applies every relative
# relocation through its ordinary loop, with the version table, not the
# leading-entry fast path; the check passes and the PIE runs.
if corrupt_from adpie adpie-relacount0 dyntag 0x6ffffff9 0 && chmod +x "$out/adpie-relacount0" \
   && checka "$out/adpie-relacount0" 2>"$out/err" \
   && runad "$out/adpie-relacount0"; then pass "PIE: DT_RELACOUNT 0 passes and runs (the relative relocations in glibc's ordinary loop)"
else fail "PIE: DT_RELACOUNT 0 must pass and run: $(head -3 "$out/err")"; fi
corrupt_from adpie adpie-relacount dyntag 0x6ffffff9 1000 \
  && reject "PIE: DT_RELACOUNT past the leading relative relocations" "DT_RELACOUNT counts entries of DT_RELA that are not R_X86_64_RELATIVE" \
    checka "$out/adpie-relacount"
corrupt_from adpie adpie-relacount2 dynadd 0x6ffffff9 1 \
  && reject "PIE: DT_RELACOUNT twice" "dynamic tag 0x6ffffff9 more than once" checka "$out/adpie-relacount2"
corrupt_from adpie adpie-shared dyntag 0x6ffffffb 1 \
  && reject "PIE: DF_1_PIE cleared (the marker missing)" "without DF_1_PIE (the marker GNU ld gives a PIE" checka "$out/adpie-shared"
corrupt_from adpie adpie-nophdr phdrnull \
  && reject "PIE: no PT_PHDR" "first program header is not its PT_PHDR" checka "$out/adpie-nophdr"
corrupt_from adpie adpie-phdr2 phdrswap \
  && reject "PIE: PT_PHDR after another program header" "first program header is not its PT_PHDR" checka "$out/adpie-phdr2"
reject "PIE: a static PIE (no program interpreter)" "without a program interpreter, with DF_1_PIE (a static PIE)" \
  "$cc" --check-image="$out/staticpie" --c-unit="$out/sp.c"
reject "PIE: a text relocation (movabs in code)" "unsupported dynamic tag 0x16" "$cc" --check-image="$out/textrel" --loader-only
# MUSL-SH-3 (docs/TRUST.md, *musl's dynamic loader*): the loader is the
# mode's (--loader=), never the file's. A PIE naming musl's interpreter,
# with no version table, passes under --loader=musl, by the loader's view
# and by the full check, and is refused under glibc's, the default; a
# glibc PIE is refused under musl's; a musl-interpreter PIE linked
# against glibc's libc.so.6 has its version tables, refused under musl's
# (a completeness restriction, docs/COMPLETENESS.md).
if "$cc" --check-image="$out/muslpie" --loader-only --loader=musl 2>"$out/err" \
    && "$cc" --check-image="$out/muslpie" --c-unit="$out/sp.c" --loader=musl 2>>"$out/err"; then
  pass "a PIE naming musl's interpreter: passes under --loader=musl"
else fail "the musl-interpreter PIE must pass under --loader=musl: $(head -3 "$out/err")"; fi
reject "a musl-interpreter PIE under the default loader" "the program interpreter is not /lib64/ld-linux-x86-64.so.2" \
  "$cc" --check-image="$out/muslpie" --c-unit="$out/sp.c"
reject "a musl-interpreter PIE under --loader=glibc" "the program interpreter is not /lib64/ld-linux-x86-64.so.2" \
  "$cc" --check-image="$out/muslpie" --loader-only --loader=glibc
reject "a glibc PIE under --loader=musl" "the program interpreter is not /lib/ld-musl-x86_64.so.1" \
  "$cc" --check-image="$out/dyn-pie-now" --loader-only --loader=musl
# Controls: the explicit --loader=glibc spelling on that PIE, and a static
# executable (no interpreter, no lookup table) under --loader=musl.
if "$cc" --check-image="$out/dyn-pie-now" --loader-only --loader=glibc 2>"$out/err"; then pass "a glibc PIE under an explicit --loader=glibc: the loader's view passes"
else fail "a glibc PIE under --loader=glibc must pass: $(head -3 "$out/err")"; fi
if "$cc" --check-image="$out/min" --loader-only --loader=musl 2>"$out/err"; then pass "a static executable under --loader=musl: the loader's view passes"
else fail "a static executable under --loader=musl must pass: $(head -3 "$out/err")"; fi
reject "version tables under --loader=musl" "a version table or count (DT_VERSYM, DT_VERNEED, DT_VERNEEDNUM, DT_VERDEF or DT_VERDEFNUM, or a version section) under musl's loader" \
  "$cc" --check-image="$out/muslpie-glibcver" --loader-only --loader=musl
# A musl-interpreter PIE that needs libc.so (a stand-in shared object of
# that soname, unversioned) and imports labs from it through the PLT: the
# full check passes under --loader=musl, and the default refuses its
# interpreter. (readelf in English: its locale-pinned wrapper is below.)
if ! { LC_ALL=C readelf -dW "$out/muslimp" > "$out/muslimp.dyn" 2>&1 && has -F 'Shared library: [libc.so]' < "$out/muslimp.dyn"; }; then
  fail "fixture premise: muslimp needs libc.so: $(head -3 "$out/muslimp.dyn")"
elif ! { LC_ALL=C readelf -rW "$out/muslimp" > "$out/muslimp.rel" 2>&1 && has -E 'R_X86_64_JUMP_SLOT .* labs( |$)' < "$out/muslimp.rel"; }; then
  fail "fixture premise: muslimp has a JUMP_SLOT for labs: $(head -3 "$out/muslimp.rel")"
elif "$cc" --check-image="$out/muslimp" --c-unit="$out/muslimp.c" --loader=musl 2>"$out/err"; then
  pass "a musl-interpreter PIE needing libc.so, an import from it: passes under --loader=musl"
else fail "the musl-interpreter PIE needing libc.so must pass under --loader=musl: $(head -3 "$out/err")"; fi
reject "a musl-interpreter PIE needing libc.so under the default loader" "the program interpreter is not /lib64/ld-linux-x86-64.so.2" \
  "$cc" --check-image="$out/muslimp" --c-unit="$out/muslimp.c"
# Non-PIC code reading a libc.so object: GNU ld makes an R_X86_64_COPY in
# the PIE, which the musl profile refuses; muslimp above is the control.
if LC_ALL=C readelf -rW "$out/muslcopy" > "$out/muslcopy.rel" 2>&1 && has -F R_X86_64_COPY < "$out/muslcopy.rel"; then
  reject "an R_X86_64_COPY under --loader=musl" "R_X86_64_COPY under musl's loader" \
    "$cc" --check-image="$out/muslcopy" --loader-only --loader=musl
else fail "fixture premise: muslcopy has an R_X86_64_COPY"; fi
reject "--loader= with --emit-unit" "--loader= is an option of --check-image, not of --emit-unit" \
  "$cc" --emit-unit=demo --loader=musl -o "$out/eu-loader.s"
reject "an unknown --loader" "--loader=uclibc: the loader is glibc or musl" \
  "$cc" --check-image="$out/muslpie" --loader-only --loader=uclibc
reject "not an ELF file" "bad magic" "$cc" --check-image="$src/helper.c" --loader-only
reject "a foreign alias: two declared functions at one address" "another foreign function has its address" \
  "$cc" --check-image="$out/alias" --unit=demo --unit=aux --foreign=helper:1 --foreign=helper2:1
# Without a --unit the comparisons would be vacuous: refused unless
# --loader-only asks for the loader's view alone (PR 18's first review).
reject "an untyped assembly helper without a contract" "has no declared contract" \
  "$cc" --check-image="$out/notype" --unit=demo --unit=aux
reject "conflicting arities for one foreign function" "declared with conflicting contracts helper:1 and helper:2" check "$out/a.out" --foreign=helper:2
# The two banks' bounds together, with explicit contracts (registry
# units: nothing is compared with a prototype): six INTEGER and eight
# SSE arguments pass; a ninth SSE one is refused by the image check
# (sseProblems), a seventh INTEGER one by the link model (LinkError.arity).
if "$cc" --check-image="$out/a.out" --unit=demo --unit=aux --foreign=helper:6+8:sse 2>"$out/err"; then
  pass "a contract helper:6+8:sse (both banks full): passes"
else fail "helper:6+8:sse must pass: $(head -3 "$out/err")"; fi
reject "a contract with nine SSE arguments" "declared with 9 SSE arguments" \
  "$cc" --check-image="$out/a.out" --unit=demo --unit=aux --foreign=helper:6+9:sse
reject "a contract with seven INTEGER arguments" "LinkError.arity" \
  "$cc" --check-image="$out/a.out" --unit=demo --unit=aux --foreign=helper:7+8:sse
reject "conflicting result classes for one foreign function" "declared with conflicting contracts helper:1 and helper:1:sse" check "$out/a.out" --foreign=helper:1:sse
# PR 18's third review.
reject "a call of our weak function whose foreign winner has no contract" "foreign code label wfn, which has no declared contract" \
  checkw "$out/wcall-foreign"
corrupt_from rofar rogap stackload 0x405000 0x1000 6 \
  && reject "a writable segment between two read-only ones" "maps memory in the .rodata hull" check "$out/rogap"
corrupt ph74 phnum 74 && reject "74 program headers" "Linux loads a table of at most 4096 bytes" check "$out/ph74"
reject "74 program headers (--loader-only)" "Linux loads a table of at most 4096 bytes" "$cc" --check-image="$out/ph74" --loader-only
corrupt adup allocdup .comment .text && reject "two allocated sections at one range" "allocated sections .text and .comment overlap" check "$out/adup"
reject "--loader-only: the startup symbol missing" "the startup symbol nosuch" "$cc" --check-image="$out/min" --loader-only --start=nosuch
# PR 18's fourth review.
reject "a call of our weak wfn won by a foreign data object" "foreign code label wfn, which has no declared contract" \
  checkw "$out/wcall-data"
reject "a call of our weak wfn won by a foreign data object (the branch)" "our code branches to wfn" \
  checkw "$out/wcall-data"
# With a contract, the foreign STT_OBJECT stays an object (#558's first
# review), so it is no function defined outside our units.
reject "a call of our weak wfn won by a foreign data object, with a contract" \
  "declared foreign function wfn is not a function defined outside our units" checkw "$out/wcall-data" --foreign=wfn:0
reject "a call of our weak wfn won by an untyped foreign data label, with a contract" \
  "declared foreign function wfn: its address is not in an executable section" checkw "$out/wcall-data-notype" --foreign=wfn:0
reject "our weak wfn losing to a weak foreign one linked first" "lost to a weak foreign one" \
  checkw "$out/wcall-weakfirst" --foreign=wfn:0
corrupt xnum xnum && reject "e_phnum PN_XNUM, the count in section 0" "e_phnum is PN_XNUM" check "$out/xnum"
reject "e_phnum PN_XNUM (--loader-only)" "e_phnum is PN_XNUM" "$cc" --check-image="$out/xnum" --loader-only
# PR 18's fifth review.
reject "call helper+1: a declared name, but inside its function" "our code branches to helper" \
  "$cc" --check-image="$out/off" --unit=demoOff --unit=aux --foreign=helper:1
corrupt_from dbgvcc dbgvcc-info relinfo .rela.debug_vcc .comment \
  && reject "a debug relocation section naming another section: read by address" "relocation of type 12" check "$out/dbgvcc-info"
corrupt reldup reldup .rela.data .rela.text \
  && reject "two relocation sections with one table" "its relocation table overlaps that of section" check "$out/reldup"
reject "two relocation sections with one table (--loader-only)" "its relocation table overlaps that of section" \
  "$cc" --check-image="$out/reldup" --loader-only
reject "no --unit, no --loader-only" "needs a --unit" "$cc" --check-image="$out/code1"
if "$cc" --check-image="$out/code1" --loader-only 2>"$out/err"; then pass "--loader-only checks the loader's view alone"
else fail "--loader-only on a well-formed image must pass: $(head -3 "$out/err")"; fi
# The modes are selected by the first argument only: an option's value
# that looks like a mode is a value (PR 18's first review).
printf '\t.text\n' > "$out/empty.s"
rm -f "$out/--emit-unit=demo"
if (cd "$out" && "$cc" -c empty.s -o --emit-unit=demo 2>"$out/err") && [ -f "$out/--emit-unit=demo" ]; then
  pass "-o --emit-unit=demo names an output file, not a mode"
else fail "-c empty.s -o --emit-unit=demo must compile: $(head -3 "$out/err")"; fi

# Shared objects (milestone 6, PIC PR 4a; docs/design/CODE-MODELS.md,
# section 10): the reader and the check of an ET_DYN file without a
# program interpreter, read at bias 0 as a PIE is, its e_entry not validated as a startup address,
# its exports checked (ImageCheck.sharedExportProblems). Until the
# driver compiles at a PIC level (PR 6), the units are compiled at the
# PIE level: but for call.c, these make no call through PR 3's local
# aliases, so the PIC code would be the same. call.c's quad calls twice
# in its own unit, which PIC code would send through twice's local alias;
# its pair (callsym.so, callplt.so) is a PIE-mode test of what the linker
# and the reader make of a direct call to an export. Loading and running
# a library is in PIC PR 4b's block below.
so="$out/so"; mkdir -p "$so"
printf 'int add(int a, int b) { return a + b; }\nint twice(int a) { return a * 2; }\n' > "$so/lib.c"
printf 'int twice(int a) { return a * 2; }\nint quad(int a) { return twice(twice(a)); }\n' > "$so/call.c"
printf 'long labs(long);\nlong mag(long a) { return labs(a) + 1; }\n' > "$so/imp.c"
printf 'static int c;\nstatic int *p = &c;\nint bump(void) { *p = *p + 1; return *p; }\n' > "$so/ptr.c"
printf 'int counter;\nint bump(void) { counter = counter + 1; return counter; }\n' > "$so/ctr.c"
printf 'int counter = 5;\nint get(void) { return 7; }\n' > "$so/obj.c"
printf '{ global: add; local: *; };\n' > "$so/hide.map"
printf '{ global: bump; local: *; };\n' > "$so/ctr.map"
printf 'V1 { global: add; twice; local: *; };\n' > "$so/v1.map"
printf 'int get(void);\nint use(void) { return get() + 1; }\n' > "$so/useget.c"
printf '{ global: use; local: *; };\n' > "$so/useget.map"
sed 's/@object/@function/' "$src/get-obj.s" > "$so/get-fn.s" || fail "shared object: write get-fn.s"
for u in lib call imp ptr ctr obj useget; do "$cc" --emit-c-unit="$so/$u.c" -fPIE -o "$so/$u.s" || fail "shared object: --emit-c-unit $u.c"; done
solink() { local s=$1 o=$2; shift 2; gcc -shared -Wl,-z,now,-z,relro,--emit-relocs "$so/$s.s" "$@" -o "$so/$o.so" 2>"$so/link-err" \
  || { fail "shared object: link $o.so: $(head -3 "$so/link-err")"; return 1; }; }
checkso() { "$cc" --check-image="$so/$1.so" --c-unit="$so/$2.c" -fPIE "${@:3}"; }
acceptso() {
  if checkso "$2" "$3" "${@:4}" 2>"$so/err"; then pass "shared object: $1"
  else fail "shared object: $1 must pass: $(head -3 "$so/err")"; fi
}
# `acceptedso WHAT SO UNIT ARGS...`: acceptso, failing (status 1) when the
# check refuses, so that a loaded run is gated on a passing check.
acceptedso() {
  if checkso "$2" "$3" "${@:4}" 2>"$so/err"; then pass "shared object: $1"; return 0
  else fail "shared object: $1 must pass: $(head -3 "$so/err")"; return 1; fi
}
# readelf's headings and labels, which the premises parse, in English.
readelf() { LC_ALL=C command readelf "$@"; }
# A fixture's premise (what the linker made of it), or a failure: never a
# skipped case. `sosyms SO TABLE OUT` writes `readelf -W` TABLE (--dyn-syms
# or --syms) of SO.so to OUT, or fails.
sosyms() { readelf -W "$2" "$so/$1.so" > "$3" 2>"$so/readelf-err" || { fail "shared object: readelf $2 $1.so: $(head -3 "$so/readelf-err")"; return 1; }; }
premise() { local what=$1; shift; if "$@"; then return 0; else fail "shared object: fixture premise: $what"; return 1; fi; }
# A and B differ: cmp's difference status exactly (an error is not a difference).
differs() { local r; cmp -s -- "$1" "$2"; r=$?; [ "$r" -eq 1 ]; }
# NAME is no word of FILE: grep's no-match status exactly (an error is not absence).
absent() { local r; grep -qw -- "$1" "$2"; r=$?; [ "$r" -eq 1 ]; }
# The value, size, binding, type and section index of the first symbol
# NAME of TABLE (.dynsym or .symtab) of SO.so, or nothing; a failed read
# fails (the helpers below keep that status, and `nosym` is absence).
soval() {
  local o; o=$(readelf -Ws "$so/$1.so" 2>/dev/null) || return 1
  awk -v n="$2" -v t="'$3'" \
    '/^Symbol table/ { cur = $3; next } cur == t && $8 == n { print $2, $3, $5, $4, $7; exit }' <<< "$o"
}
# The binding, type and section name of that symbol.
sokind() {
  local l v z b ty x n; l=$(soval "$@") || return 1; read -r v z b ty x <<< "$l"
  [ -n "$x" ] || return 0
  n=$(secname "$1" "$x") || return 1
  echo "$b $ty $n"
}
# The name of section index X of SO.so (or X itself, ABS or UND).
secname() {
  local o; o=$(readelf -SW "$so/$1.so") || return 1
  sed -n 's/^ *\[ *'"$2"'\] \([^ ]*\) .*/\1/p' <<< "$o" | grep . || echo "$2"
}
# Section NAME's address and size, in hexadecimal.
secrange() {
  local o; o=$(readelf -SW "$so/$1.so") || return 1
  sed -n 's/^ *\[ *[0-9]*\] *//p' <<< "$o" | awk -v n="$2" '!f && $1 == n { print $3, $5; f = 1 }'
}
# The hex value alone (`soval`'s first field).
sohex() { local l; l=$(soval "$@") || return 1; [ -z "$l" ] || echo "${l%% *}"; }
# SO.so's TABLE has no symbol NAME, read successfully.
nosym() { local l; l=$(soval "$@") || return 1; [ -z "$l" ]; }
# SO.so's DT_SONAME is NAME.
soname_is() { local o; o=$(readelf -dW "$so/$1.so") || return 1; grep -qF "Library soname: [$2]" <<< "$o"; }
# SO.so's e_entry is the address of its .symtab symbol NAME.
entry_at() {
  local a o; a=$(sohex "$1" "$2" .symtab) && [ -n "$a" ] || return 1
  o=$(readelf -hW "$so/$1.so") || return 1
  [[ $o =~ Entry\ point\ address:\ +0x([0-9a-f]+) ]] && (( 0x${BASH_REMATCH[1]} == 0x$a ))
}
B=-Wl,-Bsymbolic-functions
if solink lib plain $B && sosyms plain --dyn-syms "$so/plain.dyn" \
  && premise "plain.so: add and twice global functions of .dynsym" \
       grep -qE 'FUNC +GLOBAL +DEFAULT +[0-9]+ add$' "$so/plain.dyn" \
  && premise "plain.so: twice a global function of .dynsym" grep -qE 'FUNC +GLOBAL +DEFAULT +[0-9]+ twice$' "$so/plain.dyn"; then
  acceptso "two exports (gcc -shared -z now -Bsymbolic-functions)" plain lib
fi
# Under musl's loader (MUSL-SH-3): impver.so imports labs from glibc's
# libc.so.6, whose version it records, and is refused; nodef.so, lib.c
# linked without the default libraries, has no version table, and
# passes.
# The dynamic tags of SO.so in SO.dyntags, or a failure (never a premise).
dyntags() { readelf -dW "$so/$1.so" > "$so/$1.dyntags" 2>"$so/readelf-err" \
  || { fail "shared object: readelf -d $1.so: $(head -3 "$so/readelf-err")"; return 1; }; }
# The version tags, in readelf's tag column; absence is grep's status 1.
vtags='\((VERSYM|VERNEED|VERNEEDNUM|VERDEF|VERDEFNUM)\)'
versioned() { dyntags "$1" && has -E "$vtags" < "$so/$1.dyntags"; }
unversioned() { local r; dyntags "$1" || return 1; grep -qE -- "$vtags" "$so/$1.dyntags"; r=$?; [ "$r" -eq 1 ]; }
if solink imp impver $B && premise "impver.so: version tables" versioned impver; then
  reject "shared object: version tables under --loader=musl" "a version table or count" checkso impver imp --loader=musl
fi
if solink lib nodef $B -nodefaultlibs && premise "nodef.so: no version table" unversioned nodef; then
  acceptso "unversioned, under --loader=musl" nodef lib --loader=musl
fi
# Where musl's lookup (its walk stops at a name's first entry in each
# object, and find_sym2 goes to the next object when that entry is
# ineligible) and the reader's glibc walk differ, musl's loader refuses: an absolute export of
# value 0 is glibc's match, not musl's. The glibc lane's loader view
# accepts it; nodef.so above is the control.
if solink lib abszero $B -nodefaultlibs -Wl,--defsym,zero=0 && sosyms abszero --dyn-syms "$so/abszero.dyn" \
  && premise "abszero.so: zero absolute, value 0" grep -qE '^ +[0-9]+: 0+ +0 NOTYPE +GLOBAL +DEFAULT +ABS zero$' "$so/abszero.dyn"; then
  reject "shared object: musl's lookup and the reader's walk differ, under --loader=musl" \
    "dynamic symbol zero: musl's lookup (find_sym2) stops at the name's first entry" "$cc" --check-image="$so/abszero.so" --loader-only --loader=musl
  if "$cc" --check-image="$so/abszero.so" --loader-only 2>"$so/err"; then pass "shared object: the same, glibc's loader view: accepted"
  else fail "shared object: abszero.so's glibc loader view must pass: $(head -3 "$so/err")"; fi
fi
if solink lib soname $B -Wl,-soname,libfoo.so.1 \
  && premise "soname.so: DT_SONAME libfoo.so.1" soname_is soname libfoo.so.1; then
  acceptso "with a DT_SONAME" soname lib
fi
outside_loads() {  # e_entry of SO.so is 0x12345678 and in no PT_LOAD
  local h l n=0 t off v pa fs ms rest
  h=$(readelf -hW "$so/$1.so") && l=$(readelf -lW "$so/$1.so") || return 1
  grep -qE 'Entry point address: +0x12345678$' <<< "$h" || return 1
  while read -r t off v pa fs ms rest; do
    [ "$t" = LOAD ] || continue; n=$((n + 1))
    if (( v <= 0x12345678 && 0x12345678 < v + ms )); then return 1; fi
  done <<< "$l"
  [ "$n" -gt 0 ]
}
entry_ok=0 ptr_ok=0 ptrword_ok=0
if solink lib entry $B -Wl,-e,0x12345678 && premise "entry.so: e_entry 0x12345678 outside every PT_LOAD" outside_loads entry; then
  acceptedso "e_entry outside every loadable segment is not validated as a startup address" entry lib && entry_ok=1
fi
if solink lib hide $B -Wl,--version-script="$so/hide.map" && sosyms hide --dyn-syms "$so/hide.dyn" \
  && premise "hide.so: twice not in .dynsym" absent twice "$so/hide.dyn" \
  && premise "hide.so: twice a local function of .symtab in .text" test "$(sokind hide twice .symtab)" = "LOCAL FUNC .text"; then
  acceptso "an export hidden by a version script is checked as a local .symtab definition" hide lib
  # Moved down by one byte, its whole extent still in .text: the reader
  # keeps it, and the model's address comparison refuses it.
  in_sec() {  # SO's .symtab NAME lies wholly inside the section its index names
    local v z b ty x a sz; read -r v z b ty x <<< "$(soval "$1" "$2" .symtab)"
    [ -n "$x" ] || return 1
    read -r a sz <<< "$(secrange "$1" "$(secname "$1" "$x")")"
    [ -n "$sz" ] && (( 0x$a <= 0x$v && 0x$v + z <= 0x$a + 0x$sz ))
  }
  python3 -I "$src/corrupt.py" "$so/hide.so" "$so/hidemoved.so" symval twice -1 2>"$so/corrupt-err" \
    || fail "shared object: fixture hidemoved: $(head -3 "$so/corrupt-err")"
  if [ -e "$so/hidemoved.so" ] && premise "hidemoved.so: the moved twice inside its section" in_sec hidemoved twice; then
    reject "shared object: our hidden definition moved in .symtab" 'ImageError.symbol "twice"' checkso hidemoved lib
  fi
fi
# An external object of ours that a function refers to, made local by a
# version script: checked at its .symtab address (C17 6.2.2p2: its
# linkage is the source's, its ELF binding the linker's).
if solink ctr ctrhide $B -Wl,--version-script="$so/ctr.map" && sosyms ctrhide --dyn-syms "$so/ctrhide.dyn" \
  && premise "ctrhide.so: counter not in .dynsym" absent counter "$so/ctrhide.dyn" \
  && premise "ctrhide.so: counter a local object of .symtab in .bss" test "$(sokind ctrhide counter .symtab)" = "LOCAL OBJECT .bss"; then
  acceptso "an external object of ours hidden by a version script" ctrhide ctr
fi
if solink obj objexp $B && sosyms objexp --dyn-syms "$so/objexp.dyn" \
  && premise "objexp.so: counter a global object of .dynsym" grep -qE 'OBJECT +GLOBAL +DEFAULT +[0-9]+ counter$' "$so/objexp.dyn"; then
  reject "shared object: an exported object of ours" "counter: in our pieces but not a function" checkso objexp obj
fi
# #558's second review: a foreign get defined as an object (get-obj.s)
# and made local by a version script stays an object: the reader keeps
# the localised definition with its ELF type (RawSym.obj), and the
# contract does not make it a function (C17 6.2.7p2). The same
# definition typed as a function passes.
if solink useget getobjhide $B "$src/get-obj.s" -Wl,--version-script="$so/useget.map" \
  && solink useget getfnhide $B "$so/get-fn.s" -Wl,--version-script="$so/useget.map" \
  && premise "getobjhide.so: get a local object of .symtab in .text" test "$(sokind getobjhide get .symtab)" = "LOCAL OBJECT .text" \
  && premise "getfnhide.so: get a local function of .symtab in .text" test "$(sokind getfnhide get .symtab)" = "LOCAL FUNC .text"; then
  acceptso "a foreign function made local by a version script" getfnhide useget --foreign=get:0
  reject "shared object: a foreign get defined as an object and made local" \
    "declared foreign function get is not a function defined outside our units" checkso getobjhide useget --foreign=get:0
fi
if solink lib defsym $B '-Wl,--defsym,extra=ADDR(.fini)' && sosyms defsym --dyn-syms "$so/defsym.dyn" \
  && premise "defsym.so: extra a section-backed global of .dynsym" grep -qE 'NOTYPE +GLOBAL +DEFAULT +[0-9]+ extra$' "$so/defsym.dyn" \
  && premise "defsym.so: extra at _fini" test -n "$(sohex defsym _fini .symtab)" -a "$(sohex defsym extra .dynsym)" = "$(sohex defsym _fini .symtab)"; then
  acceptso "a linker-defined dynamic symbol at CRT code carries no promise" defsym lib
fi
# --defsym reusing an export's name: GNU ld 2.41 makes `twice=_fini` a
# local of both tables, and `twice=ADDR(.fini)` a global of both, at
# _fini; the model's twice is then missing, or at another address.
if solink lib defsymtwice $B -Wl,--defsym,twice=_fini \
  && premise "defsymtwice.so: twice a local at _fini in .dynsym and .symtab" test -n "$(sohex defsymtwice _fini .symtab)" \
       -a "$(soval defsymtwice twice .symtab | awk '{ print $1, $3 }')" = "$(sohex defsymtwice _fini .symtab) LOCAL" \
       -a "$(soval defsymtwice twice .dynsym | awk '{ print $1, $3 }')" = "$(sohex defsymtwice _fini .symtab) LOCAL"; then
  reject "shared object: --defsym moves an export's name to CRT code (local)" 'ImageError.symbol "twice"' checkso defsymtwice lib
fi
if solink lib defsymglobal $B '-Wl,--defsym,twice=ADDR(.fini)' \
  && premise "defsymglobal.so: twice a global at _fini in .dynsym" test -n "$(sohex defsymglobal _fini .symtab)" \
       -a "$(soval defsymglobal twice .dynsym | awk '{ print $1, $3 }')" = "$(sohex defsymglobal _fini .symtab) GLOBAL" \
  && premise "defsymglobal.so: twice a global at _fini in .symtab" \
       test "$(soval defsymglobal twice .symtab | awk '{ print $1, $3 }')" = "$(sohex defsymglobal _fini .symtab) GLOBAL"; then
  reject "shared object: --defsym moves an export's name to CRT code (global)" 'ImageError.symbol "twice"' checkso defsymglobal lib
fi
relocs() { readelf -D -rW "$so/$1.so" > "$so/$1.rel" 2>"$so/readelf-err" || { fail "shared object: readelf -r $1.so: $(head -3 "$so/readelf-err")"; return 1; }; }
nomatch() { local r; grep -qE -- "$1" "$2"; r=$?; [ "$r" -eq 1 ]; }
# FN of SO.so has N direct calls to TARGET (objdump's `call ADDR <TARGET>`).
direct_calls() {
  local o; o=$(objdump -d --no-show-raw-insn "$so/$1.so") || return 1
  test "$(awk -v f="<$2>:" -v t="<$3>" '$2 == f { on = 1; next } /^$/ { on = 0 }
    on && $2 == "call" && $4 == t { n++ } END { print n + 0 }' <<< "$o")" = "$4"
}
if solink call callsym $B && relocs callsym && sosyms callsym --dyn-syms "$so/callsym.dyn" \
  && premise "callsym.so: quad and twice global functions of .dynsym" \
       test "$(grep -cE 'FUNC +GLOBAL +DEFAULT +[0-9]+ (quad|twice)$' "$so/callsym.dyn")" = 2 \
  && premise "callsym.so: no JUMP_SLOT for quad or twice" nomatch 'JUMP_SLOT .* (quad|twice)(@| |$)' "$so/callsym.rel" \
  && premise "callsym.so: quad calls twice directly, twice" direct_calls callsym quad twice 2; then
  acceptso "calls between exports, bound locally by -Bsymbolic-functions" callsym call
fi
if solink imp imp $B && relocs imp && premise "imp.so: a JUMP_SLOT for labs" grep -qE 'R_X86_64_JUMP_SLOT .* labs@' "$so/imp.rel"; then
  acceptso "an import through the PLT (labs)" imp imp
fi
# .symtab's name of the unit's static p or c (tagged by lean-cc): the one
# object of .symtab whose name ends so, or nothing.
ptrname() {
  local o; o=$(readelf -Ws "$so/$1.so") || return 1
  awk -v s="$2" '/^Symbol table/ { cur = $3; next }
    cur == "'"'"'.symtab'"'"'" && $4 == "OBJECT" && $8 ~ ("\\." s "$") { n++; m = $8 }
    END { if (n == 1) print m }' <<< "$o"
}
relative_at() {  # a R_X86_64_RELATIVE at p whose addend is c's address
  local p c off info ty add
  p=$(sohex "$1" "$(ptrname "$1" p)" .symtab); c=$(sohex "$1" "$(ptrname "$1" c)" .symtab)
  [ -n "$p" ] && [ -n "$c" ] || return 1
  while read -r off info ty add; do
    [ "$ty" = R_X86_64_RELATIVE ] && [[ $off =~ ^[0-9a-f]+$ ]] && [[ $add =~ ^[0-9a-f]+$ ]] || continue
    if (( 0x$off == 0x$p && 0x$add == 0x$c )); then return 0; fi
  done < "$so/$1.rel"
  return 1
}
if solink ptr ptr $B && relocs ptr && premise "ptr.so: a R_X86_64_RELATIVE at p holding &c" relative_at ptr; then
  acceptedso "a static pointer to a static object (our R_X86_64_RELATIVE word)" ptr ptr && ptr_ok=1
  # The loader writes the bias plus the addend: the file's word is not
  # read (0 there passes), and another addend is refused.
  pn=$(ptrname ptr p)
  if python3 -I "$src/corrupt.py" "$so/ptr.so" "$so/ptrword.so" symword "$pn" 0 2>"$so/corrupt-err" \
    && premise "ptrword.so: its bytes differ from ptr.so's" differs "$so/ptr.so" "$so/ptrword.so" \
    && premise "ptrword.so: the file word at p is 0" python3 -I "$src/corrupt.py" "$so/ptrword.so" "$so/ptrword.chk" symwordis "$pn" 0 \
    && relocs ptrword && premise "ptrword.so: the R_X86_64_RELATIVE at p kept" relative_at ptrword; then
    acceptedso "our relative word's file bytes changed, its addend kept" ptrword ptr && ptrword_ok=1
  else fail "shared object: fixture ptrword: $(head -3 "$so/corrupt-err")"; fi
  python3 -I "$src/corrupt.py" "$so/ptr.so" "$so/ptraddend.so" reladdat .rela.dyn "$pn" 4 2>"$so/corrupt-err" \
    && reject "shared object: our relative word's addend changed" "the bias relocations at our address word" checkso ptraddend ptr \
    || fail "shared object: fixture ptraddend: $(head -3 "$so/corrupt-err")"
fi
if [ -e "$so/plain.so" ]; then
  # A startup symbol that is e_entry's, as an executable's check would
  # accept: still refused for a shared object, in both modes.
  if solink lib entryadd $B -Wl,-e,add \
    && premise "entryadd.so: e_entry is add's address" entry_at entryadd add; then
    acceptso "e_entry at an export, no --start" entryadd lib
    acceptso "e_entry at an export, --start=" entryadd lib --start=
    reject "shared object: --start=add at e_entry" "a shared object has no startup symbol (given add)" checkso entryadd lib --start=add
    reject "shared object: --start=add at e_entry (--loader-only)" "a shared object has no startup symbol (given add)" \
      "$cc" --check-image="$so/entryadd.so" --loader-only --start=add
  fi
  # The return label without --env-ret: __vcc_env_ret when the image has
  # it (here with -nostartfiles, so no _fini), else _fini; --env-ret
  # still comes first.
  printf '\t.text\n\t.globl __vcc_env_ret\n__vcc_env_ret:\n\thlt\n' > "$so/envret.s"
  if solink lib envret $B -nostartfiles "$so/envret.s" \
    && premise "envret.so: no _fini" nosym envret _fini .symtab \
    && premise "envret.so: __vcc_env_ret defined" test -n "$(sohex envret __vcc_env_ret .symtab)"; then
    acceptso "__vcc_env_ret as the return label without _fini (-nostartfiles)" envret lib
    reject "shared object: --env-ret before __vcc_env_ret" "the environment's return label nosuch is not a symbol of the image" \
      checkso envret lib --env-ret=nosuch
  fi
  if solink lib nostart $B -nostartfiles && premise "nostart.so: no _fini" nosym nostart _fini .symtab; then
    reject "shared object: -nostartfiles without a return label" "the environment's return label _fini is not a symbol of the image" checkso nostart lib
  fi
  acceptso "another foreign code label as the return label (--env-ret=_init)" plain lib --env-ret=_init
  reject "shared object: an absent return label (--env-ret=nosuch)" "the environment's return label nosuch is not a symbol of the image" \
    checkso plain lib --env-ret=nosuch
  reject "shared object: a startup symbol asked for" "a shared object has no startup symbol (given init)" checkso plain lib --start=init
  reject "shared object: --start=_start asked for" "a shared object has no startup symbol (given _start)" checkso plain lib --start=_start
  acceptso "no startup contract (--start=)" plain lib --start=
  if "$cc" --check-image="$so/plain.so" --loader-only 2>"$so/err"; then pass "shared object: the loader's view (--loader-only)"
  else fail "shared object: the loader's view must pass: $(head -3 "$so/err")"; fi
  reject "shared object: --start=_start asked for (--loader-only)" "a shared object has no startup symbol (given _start)" \
    "$cc" --check-image="$so/plain.so" --loader-only --start=_start
  gcc -shared -Wl,-z,lazy,-z,relro,-Bsymbolic-functions,--emit-relocs "$so/lib.s" -o "$so/lazy.so" 2>"$so/link-err" \
    && reject "shared object: lazy binding (-z lazy)" "lazy binding: link with -z now" checkso lazy lib \
    || fail "shared object: link lazy.so: $(head -3 "$so/link-err")"
  strip -s "$so/plain.so" -o "$so/stripped.so" 2>"$so/strip-err" \
    && reject "shared object: stripped" "no symbol table" checkso stripped lib \
    || fail "shared object: fixture stripped: $(head -3 "$so/strip-err")"
  solink lib seg $B -Wl,-Ttext-segment=0x10000 \
    && reject "shared object: the first loadable segment above 0" "a shared object whose first loadable segment's p_vaddr 0x10000 is not 0" checkso seg lib
  for a in 1 0; do
    python3 -I "$src/corrupt.py" "$so/plain.so" "$so/align$a.so" segalign .text $a 2>"$so/corrupt-err" \
      && reject "shared object: p_align $a" "has p_align $a, not a positive multiple of the page size" checkso align$a lib \
      || fail "shared object: fixture align$a: $(head -3 "$so/corrupt-err")"
  done
  abs="an absolute (SHN_ABS) symbol, global, weak or unique and of a type glibc's lookup returns"
  solink lib abs $B -Wl,--defsym,add2=0x1234 \
    && reject "shared object: an absolute dynamic symbol" "add2: $abs" checkso abs lib
  tw=$(sohex plain twice .symtab)
  # Built with a `twin` at plain.so's twice: its own twice must be there too.
  if solink lib alias $B -Wl,--defsym,twin=twice && sosyms alias --dyn-syms "$so/alias.dyn" \
    && premise "alias.so: twin a global function of .dynsym" grep -qE 'FUNC +GLOBAL +DEFAULT +[0-9]+ twin$' "$so/alias.dyn" \
    && premise "alias.so: twin at twice" test -n "$(sohex alias twice .symtab)" -a "$(sohex alias twin .dynsym)" = "$(sohex alias twice .symtab)"; then
    reject "shared object: a dynamic alias of an export" "twin: not an external function definition of our units" checkso alias lib
  fi
  if premise "plain.so: twice has a value" test -n "$tw" && solink lib absentry $B -Wl,--defsym,twin=0x$tw \
    && sosyms absentry --dyn-syms "$so/absentry.dyn" \
    && premise "absentry.so: twin absolute at twice's value" grep -qE "^ +[0-9]+: 0*$tw .* ABS twin\$" "$so/absentry.dyn" \
    && premise "absentry.so: its own twice at twin's value" test "$(sohex absentry twice .symtab)" = "$tw"; then
    reject "shared object: an absolute dynamic symbol at an export's link-time address" "twin: $abs" checkso absentry lib
  fi
  solink lib v1 $B -Wl,--version-script="$so/v1.map" \
    && reject "shared object: a named version script (its version node V1 is absolute)" "V1: $abs" checkso v1 lib \
    && reject "shared object: an export with a named version" "add: not version index 1 in DT_VERSYM's table" checkso v1 lib
  for t in "plain:dynbind twice 0:local:not STB_GLOBAL" "plain:dynbind twice 2:weak:not STB_GLOBAL" \
           "plain:dynbind twice 10:unique:not STB_GLOBAL" "plain:dynother twice 3:protected:not of default visibility" \
           "gnu:gnuhashmiss twice:miss:glibc's lookup through the hash table does not find it"; do
    IFS=: read -r base op name want <<< "$t"
    if [ "$base" = gnu ] && [ ! -e "$so/gnu.so" ]; then
      solink lib gnu $B -Wl,--hash-style=gnu || continue
      readelf -SW "$so/gnu.so" > "$so/gnu.sec" 2>"$so/readelf-err" || fail "shared object: readelf -S gnu.so: $(head -3 "$so/readelf-err")"
      premise "gnu.so: a .gnu.hash" grep -q ' \.gnu\.hash ' "$so/gnu.sec" && premise "gnu.so: no .hash" nomatch ' \.hash ' "$so/gnu.sec" \
        && acceptso "two exports found through DT_GNU_HASH alone (--hash-style=gnu)" gnu lib
    fi
    python3 -I "$src/corrupt.py" "$so/$base.so" "$so/$name.so" $op 2>"$so/corrupt-err" \
      && reject "shared object: an export that is $name" "twice: $want" checkso $name lib \
      || fail "shared object: fixture $name: $(head -3 "$so/corrupt-err")"
  done
  python3 -I "$src/corrupt.py" "$so/plain.so" "$so/symshift.so" symval twice 1 2>"$so/corrupt-err" \
    && reject "shared object: our .symtab symbol moved from its .dynsym one" "two global or weak symbols named twice" checkso symshift lib \
    || fail "shared object: fixture symshift: $(head -3 "$so/corrupt-err")"
  python3 -I "$src/corrupt.py" "$so/plain.so" "$so/code.so" code add 2 2>"$so/corrupt-err" \
    && reject "shared object: a flipped byte of an export" "ImageError.code" checkso code lib \
    || fail "shared object: fixture code: $(head -3 "$so/corrupt-err")"
fi
if solink call callplt && relocs callplt \
  && premise "callplt.so: a JUMP_SLOT for twice" grep -qE 'R_X86_64_JUMP_SLOT .* twice( |$)' "$so/callplt.rel"; then
  reject "shared object: a call to our own export through the PLT (no -Bsymbolic-functions)" \
    "R_X86_64_JUMP_SLOT for a name the shared object's .dynsym defines" checkso callplt call
fi

# Shared objects, PIC PR 4b (docs/design/CODE-MODELS.md, section 10):
# the relocation rules, the slots and loader metadata on protected pages,
# the initialiser and finaliser targets, and loaded runs. The writable
# lookup metadata and an unrelocated table entry are the Lean tests'
# (ImageTests.shared_meta, shared_init_fini; ElfTests.shared_relocs); a
# repeated tag and a missing size tag are both theirs and fixtures here
# (tagN.so, initnosz.so).
# `dyntagval SO NAME`: the value of the dynamic tag readelf names (NAME), as
# readelf spells it, a 0x prefix and leading zeros stripped (0 kept): hex
# for an address, decimal for a count; fails on a failed read or an
# absent tag.
dyntagval() {
  local o; o=$(readelf -dW "$so/$1.so") || return 1
  awk -v n="($2)" '!f && $2 == n { v = $3; sub(/^0x0*/, "", v); if (v == "") v = "0"; print v; f = 1 } END { exit !f }' <<< "$o"
}
# `symhex SO NAME`: .symtab NAME's value without leading zeros (0 kept),
# or a failed or empty read.
symhex() { local v; v=$(sohex "$1" "$2" .symtab) && [ -n "$v" ] || return 1; sed 's/^0*//; s/^$/0/' <<< "$v"; }
# `sym_noexec SO NAME`: .symtab NAME (the row `symhex` reads) is in a
# section without SHF_EXECINSTR.
sym_noexec() {
  local l v z b ty ndx st
  l=$(soval "$1" "$2" .symtab) && [ -n "$l" ] || return 1
  read -r v z b ty ndx <<< "$l"
  [[ $ndx =~ ^[0-9]+$ ]] || return 1
  st=$(readelf -SW "$so/$1.so" | sed -n "s/^ *\[ *$ndx\] *//p") && [ -n "$st" ] || return 1
  [ "$(awk 'NF >= 7 { print ($7 ~ /X/) ? "exec" : "noexec" }' <<< "$st")" = noexec ]
}
# `tag_at SO TAG SYM`: SO's dynamic tag TAG is SYM's address.
tag_at() { local t v; t=$(dyntagval "$1" "$2") && v=$(symhex "$1" "$3") && [ -n "$t" ] && [ "$t" = "$v" ]; }
if [ -e "$so/plain.so" ]; then
  # `segs SO` writes `readelf -lW` of SO.so to SO.seg, or fails.
  segs() { readelf -lW "$so/$1.so" > "$so/$1.seg" 2>"$so/readelf-err" || { fail "shared object: readelf -l $1.so: $(head -3 "$so/readelf-err")"; return 1; }; }
  # Every R_X86_64_JUMP_SLOT on the PT_GNU_RELRO pages: -z norelro leaves
  # a JUMP_SLOT writable (a recorded restriction). The slot is a foreign
  # object's call through the PLT alone (jmp abort@PLT, no GOT reference):
  # the CRT's __cxa_finalize call also has a GOT entry, through which
  # binutils 2.42's ld (the CI image's) routes it, leaving no JUMP_SLOT,
  # where 2.41's (the pin's) keeps one (#658).
  printf '\t.text\n\t.globl vcc_fx_plt\n\t.type vcc_fx_plt, @function\nvcc_fx_plt:\n\tjmp abort@PLT\n\t.section .note.GNU-stack,"",@progbits\n' > "$so/fx-plt.s"
  if solink lib norelro $B -Wl,-z,norelro "$so/fx-plt.s" && relocs norelro \
    && premise "norelro.so: a JUMP_SLOT for abort" grep -qE 'R_X86_64_JUMP_SLOT +0+ abort(@|[[:space:]]|$)' "$so/norelro.rel" \
    && segs norelro && premise "norelro.so: no PT_GNU_RELRO" nomatch 'GNU_RELRO' "$so/norelro.seg"; then
    reject "shared object: a JUMP_SLOT slot not protected (-z norelro)" "(of abort) is not wholly on the pages the shared object's PT_GNU_RELRO range protects" \
      checkso norelro lib
    # The loader's view alone (`--loader-only`) refuses the slot and the
    # writable metadata too.
    if "$cc" --check-image="$so/norelro.so" --loader-only 2>"$so/err" >/dev/null; then
      fail "shared object: --loader-only on norelro.so: accepted"
    else
      for want in "(of abort) is not wholly on the pages the shared object's PT_GNU_RELRO range protects" "the dynamic loader's metadata .dynamic at"; do
        if grep -qF -- "$want" "$so/err"; then pass "shared object: --loader-only on norelro.so: rejected ($want)"
        else fail "shared object: --loader-only on norelro.so: missing \"$want\": $(head -3 "$so/err")"; fi
      done
    fi
  fi
  # The initialiser and finaliser targets: GNU ld's -init and -fini name
  # an export of ours, or CRT data (__dso_handle); DT_INIT at 0 is no
  # code; an .init_array or .fini_array entry relocated to an export.
  if solink lib initadd $B -Wl,-init,add && premise "initadd.so: DT_INIT at add" tag_at initadd INIT add; then
    reject "shared object: DT_INIT at an export (-init add)" "DT_INIT: its target 0x$(symhex initadd add) is in our pieces" checkso initadd lib
  fi
  if solink lib finitwice $B -Wl,-fini,twice && premise "finitwice.so: DT_FINI at twice" tag_at finitwice FINI twice; then
    reject "shared object: DT_FINI at an export (-fini twice)" "DT_FINI: its target 0x$(symhex finitwice twice) is in our pieces" checkso finitwice lib
  fi
  if solink lib initdso $B -Wl,-init,__dso_handle && premise "initdso.so: DT_INIT at __dso_handle" tag_at initdso INIT __dso_handle \
    && premise "initdso.so: __dso_handle in a non-executable section" sym_noexec initdso __dso_handle; then
    reject "shared object: DT_INIT at CRT data (-init __dso_handle)" \
      "DT_INIT: its target 0x$(symhex initdso __dso_handle) is in no allocated executable section with file contents" checkso initdso lib
  fi
  python3 -I "$src/corrupt.py" "$so/plain.so" "$so/init0.so" dyntag 12 0 2>"$so/corrupt-err" \
    && reject "shared object: DT_INIT at 0, no code" "DT_INIT: its target 0x0 is in no allocated executable section with file contents" checkso init0 lib \
    || fail "shared object: fixture init0: $(head -3 "$so/corrupt-err")"
  python3 -I "$src/corrupt.py" "$so/plain.so" "$so/fini0.so" dyntag 13 0 2>"$so/corrupt-err" \
    && reject "shared object: DT_FINI at 0, no code" "DT_FINI: its target 0x0 is in no allocated executable section with file contents" checkso fini0 lib \
    || fail "shared object: fixture fini0: $(head -3 "$so/corrupt-err")"
  # The targets are the full check's: the loader's view passes init0.so.
  if [ -e "$so/init0.so" ]; then
    if "$cc" --check-image="$so/init0.so" --loader-only 2>"$so/err"; then
      pass "shared object: --loader-only does not check DT_INIT's target (init0.so)"
    else fail "shared object: --loader-only on init0.so must pass: $(head -3 "$so/err")"; fi
  fi
  # Each of the six tags repeated in the file's bytes (a spare DT_NULL
  # made a second entry): refused by the reader, in both modes.
  for t in 12 13 25 26 27 28; do
    case $t in 27|28) v=8 ;; *) v=0x$(symhex plain twice) ;; esac
    th=$(printf '0x%x' "$t")
    if python3 -I "$src/corrupt.py" "$so/plain.so" "$so/tag$t.so" dynadd "$t" "$v" 2>"$so/corrupt-err"; then
      reject "shared object: dynamic tag $th twice" "dynamic tag $th more than once" checkso tag$t lib
      reject "shared object: dynamic tag $th twice (--loader-only)" "dynamic tag $th more than once" \
        "$cc" --check-image="$so/tag$t.so" --loader-only
    else fail "shared object: fixture tag$t: $(head -3 "$so/corrupt-err")"; fi
  done
  # A second DT_INIT past the terminator is not read: it passes.
  if python3 -I "$src/corrupt.py" "$so/plain.so" "$so/tagpad.so" dynpad 12 "0x$(symhex plain twice)" 2>"$so/corrupt-err" \
    && premise "tagpad.so: its bytes differ from plain.so's" differs "$so/plain.so" "$so/tagpad.so" \
    && premise "tagpad.so: a DT_INIT at twice past the terminator" \
      python3 -I "$src/corrupt.py" "$so/tagpad.so" "$so/tagpad.chk" dynpadis 12 "0x$(symhex plain twice)"; then
    acceptso "a DT_INIT past the DT_NULL terminator (not read)" tagpad lib
  else fail "shared object: fixture tagpad: $(head -3 "$so/corrupt-err")"; fi
  # DT_RELACOUNT raised by one, over the first DT_RELA record that is not
  # relative (the CRT's GLOB_DAT): glibc would take it as part of its
  # relative-relocation prefix, an invalid record there.
  if ! rc=$(dyntagval plain RELACOUNT); then fail "shared object: fixture premise: plain.so has DT_RELACOUNT"
  elif relocs plain \
    && premise "plain.so: the DT_RELA record after the counted ones is a GLOB_DAT" \
      awk -v n="$rc" '/relocation section/ { s++; next } s == 1 && $1 ~ /^[0-9a-f]+$/ && NF >= 3 { k++; if (k == n + 1) t = $3 }
        END { exit !(t == "R_X86_64_GLOB_DAT") }' "$so/plain.rel"; then
    if python3 -I "$src/corrupt.py" "$so/plain.so" "$so/relacount.so" dyntag 0x6ffffff9 $((rc + 1)) 2>"$so/corrupt-err"; then
      reject "shared object: DT_RELACOUNT over a GLOB_DAT" "DT_RELACOUNT counts entries of DT_RELA that are not R_X86_64_RELATIVE" \
        "$cc" --check-image="$so/relacount.so" --loader-only
      reject "shared object: DT_RELACOUNT over a GLOB_DAT (full check)" \
        "DT_RELACOUNT counts entries of DT_RELA that are not R_X86_64_RELATIVE" checkso relacount lib
    else fail "shared object: fixture relacount: $(head -3 "$so/corrupt-err")"; fi
  fi
  # DT_INIT_ARRAYSZ made a DT_DEBUG: the table without its size tag is
  # the full check's refusal, not the reader's or the loader's view's.
  if python3 -I "$src/corrupt.py" "$so/plain.so" "$so/initnosz.so" retag 27 21 2>"$so/corrupt-err"; then
    reject "shared object: DT_INIT_ARRAY without DT_INIT_ARRAYSZ" \
      "DT_INIT_ARRAY: a table without its size tag, or a size tag without its table" checkso initnosz lib
    if "$cc" --check-image="$so/initnosz.so" --loader-only 2>"$so/err"; then
      pass "shared object: --loader-only does not check the table's size tag (initnosz.so)"
    else fail "shared object: --loader-only on initnosz.so must pass: $(head -3 "$so/err")"; fi
  else fail "shared object: fixture initnosz: $(head -3 "$so/corrupt-err")"; fi
  tw=$(symhex plain twice) || fail "shared object: plain.so: twice has no value"
  # `relative_entry SO ADDR ADDEND`: SO's one dynamic relocation at ADDR
  # (hex, no leading zeros, zero as `0`) is an R_X86_64_RELATIVE of
  # addend ADDEND.
  relative_entry() {
    relocs "$1" || return 1
    awk -v o="$2" -v a="$3" '$1 ~ /^[0-9a-f]+$/ && NF >= 3 { x = $1; sub(/^0+/, "", x); if (x == "") x = "0" } $1 ~ /^[0-9a-f]+$/ && NF >= 3 && ("x" x) == ("x" o) { n++; t = $3; v = $NF; sub(/^0+/, "", v); if (v == "") v = "0" }
      END { exit !(n == 1 && t == "R_X86_64_RELATIVE" && ("x" v) == ("x" a)) }' "$so/$1.rel"
  }
  for arr in init fini; do
    up=$(tr a-z A-Z <<< "$arr")
    if ! python3 -I "$src/corrupt.py" "$so/plain.so" "$so/${arr}arr.so" relaaddend .rela.dyn ".${arr}_array" twice 2>"$so/corrupt-err"; then
      fail "shared object: fixture ${arr}arr: $(head -3 "$so/corrupt-err")"
    elif ent=$(dyntagval ${arr}arr ${up}_ARRAY) || { fail "shared object: ${arr}arr.so: no DT_${up}_ARRAY"; false; }; then
      if premise "${arr}arr.so: DT_${up}_ARRAY at .${arr}_array" test "$ent" = "$(secrange ${arr}arr .${arr}_array | awk '{ sub(/^0+/, "", $1); if ($1 == "") $1 = "0"; print $1 }')" \
        && premise "${arr}arr.so: entry 0 one R_X86_64_RELATIVE to twice" relative_entry ${arr}arr "$ent" "$tw"; then
        reject "shared object: a .${arr}_array entry relocated to an export" "DT_${up}_ARRAY entry 0: its target 0x$tw is in our pieces" \
          checkso ${arr}arr lib
        # The targets are the full check's: the loader's view passes it.
        if "$cc" --check-image="$so/${arr}arr.so" --loader-only 2>"$so/err"; then
          pass "shared object: --loader-only does not check the .${arr}_array targets (the full check's)"
        else fail "shared object: --loader-only on ${arr}arr.so must pass: $(head -3 "$so/err")"; fi
      fi
    fi
  done
fi
# An R_X86_64_64 naming an object the library defines is not taken for a
# bias relocation (the file alone does not fix where it resolves): our
# address word of counter has no bias relocation.
# `ptr_word SO`: SO has one dynamic relocation naming counter, an
# R_X86_64_64 + 0 at the address of our `p` (.symtab, `<unit>.p`), and
# counter is a defined, global, default-visibility .dynsym object at the
# value the relocation names.
ptr_word() {
  local o pa cv
  o=$(readelf -sW "$so/$1.so") || return 1
  pa=$(awk '/^Symbol table/ { t = $3 } t == "'"'"'.symtab'"'"'" && $4 == "OBJECT" && $8 ~ /\.p$/ { v = $2; sub(/^0+/, "", v); print v; exit }' <<< "$o") && [ -n "$pa" ] || return 1
  cv=$(soval "$1" counter .dynsym) && read -r cv _ cb ct cx <<< "$cv" && [ "$cb" = GLOBAL ] && [ "$ct" = OBJECT ] && [[ $cx =~ ^[0-9]+$ ]] || return 1
  cv=$(sed 's/^0*//' <<< "$cv")
  [ "$(awk '/^Symbol table/ { t = $3 } t == "'"'"'.dynsym'"'"'" && $8 == "counter" && $7 ~ /^[0-9]+$/ { print $6 }' <<< "$o")" = DEFAULT ] || return 1
  awk -v o="$pa" -v c="$cv" 'NF >= 3 && ($(NF-2) == "counter" || $(NF-2) ~ /^counter@/) { n++; x = $1; sub(/^0+/, "", x); v = $4; sub(/^0+/, "", v); ok = (x == o && $3 == "R_X86_64_64" && v == c && $(NF-1) == "+" && $NF == "0") }
    END { exit !(n == 1 && ok) }' "$so/$1.rel"
}
printf 'int counter;\nstatic int *p = &counter;\nint get(void) { return *p; }\n' > "$so/ptrext.c"
if ! "$cc" --emit-c-unit="$so/ptrext.c" -fPIE -o "$so/ptrext.s" 2>"$so/err"; then
  fail "shared object: --emit-c-unit ptrext.c: $(head -3 "$so/err")"
elif solink ptrext ptrext $B && relocs ptrext \
  && premise "ptrext.so: the one R_X86_64_64 for counter is at p and names its definition" ptr_word ptrext; then
  reject "shared object: our address word of a preemptible object of ours (R_X86_64_64)" "no bias relocation relocates it" checkso ptrext ptrext
fi
# Loaded runs: a gcc host loads a checked library with dlopen(RTLD_LAZY)
# and calls an export N times (`l` a long(long) with the argument, `i` an
# int(int), `v` an int(void)), with the loader's profiling, auditing,
# preload, eager-binding, debug and trace variables cleared from the
# environment (`/etc/ld.so.preload` is the host's).
cat > "$so/host.c" <<'HOST'
#include <dlfcn.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char **argv) {
  if (argc != 5) return 3;
  void *h = dlopen(argv[1], RTLD_LAZY);
  if (!h) { printf("dlopen: %s\n", dlerror()); return 2; }
  void *f = dlsym(h, argv[2]);
  if (!f) { printf("dlsym: %s\n", dlerror()); return 2; }
  int n = atoi(argv[4]);
  for (int i = 0; i < n; i++) {
    if (argv[3][0] == 'l') printf("%ld\n", ((long (*)(long))f)(atol(argv[3] + 1)));
    else if (argv[3][0] == 'i') printf("%d\n", ((int (*)(int))f)(atoi(argv[3] + 1)));
    else printf("%d\n", ((int (*)(void))f)());
  }
  return 0;
}
HOST
runso() {
  (unset LD_PROFILE LD_AUDIT LD_PRELOAD LD_BIND_NOW LD_DEBUG LD_DEBUG_OUTPUT LD_TRACE_LOADED_OBJECTS LD_TRACE_PRELINKING LD_SHOW_AUXV
   LD_LIBRARY_PATH="$so" exec "$so/host" "$so/$1.so" "${@:2}")
}
# `dynsyms_has SO RE`: SO's .dynsym has a row matching RE.
dynsyms_has() { sosyms "$1" --dyn-syms "$so/$1.dyn" && grep -qE "$2" "$so/$1.dyn"; }
# `needs SO LIB`: SO.so has DT_NEEDED LIB.
needs() { local o; o=$(readelf -dW "$so/$1.so") || return 1; grep -qF "Shared library: [$2]" <<< "$o"; }
needs_not() { local o r; o=$(readelf -dW "$so/$1.so") || return 1; grep -qF "Shared library: [$2]" <<< "$o"; r=$?; [ "$r" -eq 1 ]; }
# `binding SO`: eager or lazy, from SO's DT_BIND_NOW, DF_BIND_NOW (in
# DT_FLAGS) or DF_1_NOW (in DT_FLAGS_1), as the reader reads them.
binding() {
  local o; o=$(readelf -dW "$so/$1.so") || return 1
  awk '$2 == "(BIND_NOW)" { e = 1 }
       $2 == "(FLAGS)" { for (i = 3; i <= NF; i++) if ($i == "BIND_NOW") e = 1 }
       $2 == "(FLAGS_1)" { for (i = 4; i <= NF; i++) if ($i == "NOW") e = 1 }
       END { print (e ? "eager" : "lazy") }' <<< "$o"
}
bindnow() { [ "$(binding "$1")" = eager ]; }
lazybind() { [ "$(binding "$1")" = lazy ]; }
slot_for() { relocs "$1" && grep -qE "R_X86_64_JUMP_SLOT .* $2( |$)" "$so/$1.rel"; }
# `one_reloc_for SO NAME`: SO has exactly one dynamic relocation naming NAME.
one_reloc_for() { relocs "$1" && [ "$(awk -v n="$2" 'NF >= 3 && ($(NF-2) == n || $(NF-2) ~ "^" n "@") { c++ } END { print c + 0 }' "$so/$1.rel")" = 1 ]; }
undef_dep() { dynsyms_has "$1" 'NOTYPE +GLOBAL +DEFAULT +UND dep_inc$|FUNC +GLOBAL +DEFAULT +UND dep_inc$'; }
if gcc -o "$so/host" "$so/host.c" 2>"$so/link-err"; then
  printf 'long dep_inc(long a) { return a + 10; }\n' > "$so/dep.c"
  printf 'long dep_inc(long);\nlong call_dep(long a) { return dep_inc(a) + 1; }\n' > "$so/usedep.c"
  if gcc -shared -fPIC -Wl,-z,now "$so/dep.c" -o "$so/libdep.so" 2>"$so/link-err" \
    && "$cc" --emit-c-unit="$so/usedep.c" -fPIE -o "$so/usedep.s" && solink usedep usedep $B -L"$so" -ldep \
    && premise "usedep.so: a JUMP_SLOT for dep_inc" slot_for usedep dep_inc \
    && premise "usedep.so: dep_inc an undefined strong import" undef_dep usedep \
    && premise "usedep.so: DT_NEEDED libdep.so" needs usedep libdep.so; then
    if acceptedso "an import from a separate dependency (dep_inc)" usedep usedep; then
      if got=$(runso usedep call_dep l5 1 2>&1) && [ "$got" = 16 ]; then pass "shared object: loaded run, an import from a dependency (RTLD_LAZY)"
      else fail "shared object: loaded run of usedep.so: want 16, got: $got"; fi
    fi
    # Unresolved at load time under -z now, though dlopen asks RTLD_LAZY;
    # the same library linked -z lazy loads (its control).
    if solink usedep nodep $B && premise "nodep.so: a JUMP_SLOT for dep_inc" slot_for nodep dep_inc \
      && premise "nodep.so: one relocation for dep_inc" one_reloc_for nodep dep_inc \
      && premise "nodep.so: dep_inc an undefined strong import" undef_dep nodep \
      && premise "nodep.so: no DT_NEEDED libdep.so" needs_not nodep libdep.so \
      && premise "nodep.so: eager binding" bindnow nodep \
      && acceptedso "an unresolved import, checked alone" nodep usedep; then
      if got=$(runso nodep call_dep l5 1 2>&1); then fail "shared object: loaded run of nodep.so must fail at dlopen: $got"
      elif [[ $got =~ ^dlopen:\ .*undefined\ symbol:\ dep_inc( |,|$) ]]; then pass "shared object: an unresolved strong import fails at dlopen, not at the first call"
      else fail "shared object: loaded run of nodep.so: wrong failure: $got"; fi
    fi
    if solink usedep nodeplazy $B -Wl,-z,lazy && premise "nodeplazy.so: a JUMP_SLOT for dep_inc" slot_for nodeplazy dep_inc \
      && premise "nodeplazy.so: one relocation for dep_inc" one_reloc_for nodeplazy dep_inc \
      && premise "nodeplazy.so: dep_inc an undefined strong import" undef_dep nodeplazy \
      && premise "nodeplazy.so: no DT_NEEDED libdep.so" needs_not nodeplazy libdep.so \
      && premise "nodeplazy.so: lazy binding" lazybind nodeplazy; then
      if got=$(runso nodeplazy call_dep l5 0 2>&1) && [ -z "$got" ]; then pass "shared object: the same import linked -z lazy loads (the eager binding's control)"
      else fail "shared object: loaded run of nodeplazy.so must load: $got"; fi
      # Its first call does the lookup, which fails: dep_inc is unresolved.
      if got=$(runso nodeplazy call_dep l5 1 2>&1); then fail "shared object: nodeplazy.so's first call must fail its lookup: $got"
      elif [[ $got == *"undefined symbol: dep_inc"* ]]; then pass "shared object: under -z lazy the unresolved import fails at its first call"
      else fail "shared object: nodeplazy.so's first call: wrong failure: $got"; fi
    fi
  else fail "shared object: fixture usedep: $(head -3 "$so/link-err")"; fi
  if [ "$ptr_ok" = 1 ]; then
    if got=$(runso ptr bump v 2 2>&1) && [ "$got" = $'1\n2' ]; then pass "shared object: loaded run, our relocated R_X86_64_RELATIVE word (bump, bump)"
    else fail "shared object: loaded run of ptr.so: want 1 and 2, got: $got"; fi
  fi
  # Its file word 0: the loader writes the bias plus the addend.
  if [ "$ptrword_ok" = 1 ]; then
    if got=$(runso ptrword bump v 2 2>&1) && [ "$got" = $'1\n2' ]; then pass "shared object: loaded run, our relative word's file bytes 0 (bump, bump)"
    else fail "shared object: loaded run of ptrword.so: want 1 and 2, got: $got"; fi
  fi
  if [ "$entry_ok" = 1 ]; then
    if got=$(runso entry twice i5 1 2>&1) && [ "$got" = 10 ]; then pass "shared object: loaded run with e_entry outside every PT_LOAD (twice)"
    else fail "shared object: loaded run of entry.so: want 10, got: $got"; fi
  fi
else fail "shared object: build the dlopen host: $(head -3 "$so/link-err")"; fi

# The independent disassembler must agree with the model: a wrong listing
# (one instruction's mnemonic, an operand, a branch target, an instruction
# missing, a boundary moved) or no disassembler at all fails the check.
fake() { FAKE_OBJDUMP_SED=$1 check "$out/a.out" --objdump="$src/fake-objdump.sh"; }
reject "objdump: wrong mnemonic" "independent disassembler at" fake 's/\tret *$/\tleave/'
reject "objdump: wrong register" "independent disassembler at" fake 's/,%rax  /,%rcx  /'
reject "objdump: wrong branch target" "independent disassembler at" fake 's/call   \([0-9a-f]*\) <aux>/call   401021 <aux>/'
reject "objdump: an instruction missing" "objdump starts no instruction here" fake '/<aux>$/d'
reject "objdump: a boundary moved" "objdump reads" fake 's/^\(  [0-9a-f]*:\)\tc3 \( *\tret\)/\1\tc3 00\2/'
reject "objdump: other bytes than the image's" "not the image's" fake 's/^\(  [0-9a-f]*:\)\tc3 \( *\tret\)/\1\tc2\2/'
reject "objdump: none" "cannot run" check "$out/a.out" --objdump=/nonexistent/objdump
reject "objdump: a data16 prefix on ret" "which the model's instruction does not have" fake 's/\tret *$/\tdata16 ret/'
reject "objdump: a repnz prefix on ret" "which the model's instruction does not have" fake 's/\tret *$/\trepnz ret/'
if FAKE_OBJDUMP_SED='s/x/x/' check "$out/a.out" --objdump="$src/fake-objdump.sh" 2>"$out/err"; then
  pass "objdump through the wrapper unchanged: passes"
else fail "the unchanged wrapper must pass: $(head -3 "$out/err")"; fi

# lld (issue #244): lean-cc's objects linked by LLVM's lld, which places
# `.rodata` below `.text` (the two share `SecKind.rank`) and pads the
# RELRO region with `.relro_padding` (`Elf.File.relroPadding`), each
# image checked from its records and run; skipped without lld. The host
# links use the host clang and libraries with the ld.lld on PATH (LLD 18
# or later), or the Lean toolchain's when there is none. The Lake-profile cases are plain-C
# links with Lake's layout flags (not its full link line): the
# toolchain's clang with its sysroot and its own ld.lld and
# --gc-sections, plus -z now (eager binding), a PIE and a -no-pie link
# (docs/DRIVER.md).
lp=$(cd "$root" && lean --print-prefix 2>/dev/null || true)
lld=$(command -v ld.lld || true)
# lld writes `.relro_padding` from LLD 18 on: an older ld.lld on PATH
# gives way to the toolchain's (#490's eighth review).
lldmajor() { LC_ALL=C "$1" --version 2>/dev/null | sed -n 's/.*LLD \([0-9][0-9]*\)\..*/\1/p' | head -n 1; }
if [ -n "$lld" ]; then lv=$(lldmajor "$lld"); [ -n "$lv" ] && [ "$lv" -ge 18 ] || lld=""; fi
[ -n "$lld" ] || { [ -n "$lp" ] && [ -x "$lp/bin/ld.lld" ] && lld="$lp/bin/ld.lld"; }
if [ -z "$lld" ]; then
  skip "lld: no ld.lld (LLD 18 or later) on PATH or in the Lean toolchain"
else
  ld2="$out/lld"; mkdir -p "$ld2"
  np=("$ld2/lld-a.np.o" "$ld2/lld-b.np.o"); pie=("$ld2/lld-a.pie.o" "$ld2/lld-b.pie.o")
  # The units' objects, built once, only when a group runs.
  lldobjs_done=0
  lldobjs() {
    [ "$lldobjs_done" = 1 ] && return; lldobjs_done=1
    for u in lld-a lld-b; do
      "$cc" -c -fno-pie "$src/$u.c" -o "$ld2/$u.np.o" && "$cc" -c -fPIE "$src/$u.c" -o "$ld2/$u.pie.o" \
        || fail "lld: lean-cc -c $u.c"
    done
  }
  # lldrun NAME TYPE GC ER LINK-COMMAND...: the link's layout is lld's
  # (a nonempty `.relro_padding`, `SHT_NOBITS`, ending where
  # `PT_GNU_RELRO` ends; `.rodata` below `.text`), its ELF type is TYPE
  # (EXEC or DYN), with GC=1 lld_gc_unused is collected, with ER=1
  # `.rela.text` keeps a relocation of `sum` at the call's displacement field, both
  # units' records are kept, the check from the records passes silently,
  # and the program writes exactly "4\n" and exits 0.
  lldrun() {
    local name=$1 ty=$2 gc=$3 er=$4 st; shift 4
    if ! "$@" -o "$ld2/$name" > "$ld2/$name.log" 2>&1; then fail "lld: $name: the link failed: $(head -3 "$ld2/$name.log")"; return; fi
    if ! LC_ALL=C readelf -S -W "$ld2/$name" > "$ld2/$name.sec" 2>&1 || ! LC_ALL=C readelf -l -W "$ld2/$name" > "$ld2/$name.seg" 2>&1; then
      fail "lld: $name: readelf failed: $(head -3 "$ld2/$name.sec" "$ld2/$name.seg")"; return; fi
    local pad pa ps re ro tx
    pad=$(sed -n 's/^ *\[ *[0-9]*\] //p' "$ld2/$name.sec" | awk '$1 == ".relro_padding" && $2 == "NOBITS" { print $3, $5 }')
    pa=${pad% *}; ps=${pad#* }
    # The hex fields are added by bash (mawk has no strtonum).
    re=$(awk '$1 == "GNU_RELRO" { print $3, $6 }' "$ld2/$name.seg")
    [ -n "$re" ] && re=$(( ${re% *} + ${re#* } ))
    if [ -z "$pad" ] || [ $((16#$ps)) -eq 0 ] || [ -z "$re" ] || [ $((16#$pa + 16#$ps)) -ne "$re" ]; then
      fail "lld: $name: no nonempty SHT_NOBITS .relro_padding ending with PT_GNU_RELRO (padding ${pad:-none}, RELRO end ${re:-none})"; return; fi
    ro=$(sed -n 's/^ *\[ *[0-9]*\] //p' "$ld2/$name.sec" | awk '$1 == ".rodata" { print $3 }')
    tx=$(sed -n 's/^ *\[ *[0-9]*\] //p' "$ld2/$name.sec" | awk '$1 == ".text" { print $3 }')
    if [ -z "$ro" ] || [ -z "$tx" ] || [ $((16#$ro)) -ge $((16#$tx)) ]; then fail "lld: $name: .rodata (${ro:-none}) is not below .text (${tx:-none})"; return; fi
    if ! LC_ALL=C readelf -h "$ld2/$name" | has -E "Type: +$ty "; then fail "lld: $name: not of ELF type $ty"; return; fi
    if [ "$gc" = 1 ]; then
      local syms
      if ! syms=$(nm "$ld2/$name" 2>&1); then fail "lld: $name: nm failed: $syms"; return; fi
      if has -E ' lld_gc_unused$' <<< "$syms"; then fail "lld: $name: --gc-sections did not collect lld_gc_unused"; return; fi
      if ! has -E ' R lld_gc_kept$' <<< "$syms"; then fail "lld: $name: lld_gc_kept (retained) is missing: lld-gc.o was not linked"; return; fi
    fi
    if [ "$er" = 1 ]; then
      # The call's displacement field is one byte past the call's
      # opcode (objdump's address of the `call <sum>`); the relocation
      # must be at that field, not merely name sum.
      local ca rl ok=0 r
      ca=$(LC_ALL=C objdump -d --no-show-raw-insn "$ld2/$name" | awk '$2 == "call" && $NF ~ /^<sum>$/ { sub(":", "", $1); print $1; exit }')
      rl=$(LC_ALL=C readelf -rW "$ld2/$name" | awk "/^Relocation section '\\.rela\\.text'/ { f = 1; next } /^Relocation section/ { f = 0 } f" \
        | awk '$3 ~ /^R_X86_64_(PLT32|PC32)$/ && $5 == "sum" { print $1 }')
      if [ -n "$ca" ]; then for r in $rl; do [ $((16#$r)) -eq $((16#$ca + 1)) ] && ok=1; done; fi
      if [ "$ok" != 1 ]; then
        fail "lld: $name: --emit-relocs kept no R_X86_64_PLT32 or PC32 relocation of sum at the call's displacement (call at ${ca:-none}; relocations of sum at ${rl:-none})"; return; fi
    fi
    if ! LC_ALL=C readelf -p .note.vcc.unit "$ld2/$name" > "$ld2/$name.rec" 2>&1; then fail "lld: $name: readelf -p failed: $(head -3 "$ld2/$name.rec")"; return; fi
    if ! has '/lld-a\.c$' < "$ld2/$name.rec" || ! has '/lld-b\.c$' < "$ld2/$name.rec"; then fail "lld: $name: a unit record is missing"; return; fi
    if ! "$cc" --check-image="$ld2/$name" > "$ld2/$name.chk" 2>&1 || [ -s "$ld2/$name.chk" ]; then
      fail "lld: $name: $(head -3 "$ld2/$name.chk")"; return
    fi
    "$ld2/$name" > "$ld2/$name.out"; st=$?
    if [ "$st" -eq 0 ] && cmp -s "$ld2/$name.out" <(printf '4\n'); then pass "lld: $name: checked from its records, runs"
    else fail "lld: $name: wrote '$(od -c "$ld2/$name.out" | head -2)' with status $st, not 4 and a newline and 0"; fi
  }
  # The host clang must take --ld-path (clang 12 and later), else the
  # host group is skipped; a clang that takes it but cannot link with
  # lld is a failure, with its diagnostic.
  printf 'int main(void) { return 0; }\n' > "$ld2/probe.c"
  if ! command -v clang > /dev/null; then skip "lld: no clang on PATH for the host-library links"
  elif ! clang -fuse-ld=lld --ld-path="$lld" -### "$ld2/probe.c" -o "$ld2/probe" > /dev/null 2>&1; then
    skip "lld: the clang on PATH does not take --ld-path (clang 12 and later)"
  elif ! clang -fuse-ld=lld --ld-path="$lld" "$ld2/probe.c" -o "$ld2/probe" > "$ld2/probe.log" 2>&1; then
    fail "lld: clang --ld-path=$lld cannot link a probe: $(head -3 "$ld2/probe.log")"
  else
    lldobjs
    lldrun lld-np EXEC 0 0 clang -fuse-ld=lld --ld-path="$lld" -no-pie -Wl,-z,now "${np[@]}"
    lldrun lld-pie DYN 0 0 clang -fuse-ld=lld --ld-path="$lld" -pie -Wl,-z,now "${pie[@]}"
    lldrun lld-np-er EXEC 0 1 clang -fuse-ld=lld --ld-path="$lld" -no-pie -Wl,-z,now -Wl,--emit-relocs "${np[@]}"
  fi
  if [ -n "$lp" ] && [ -x "$lp/bin/clang" ] && [ -x "$lp/bin/ld.lld" ]; then
    lldobjs
    lk=("$lp/bin/clang" --sysroot="$lp" -fuse-ld=lld --ld-path="$lp/bin/ld.lld" -L"$lp/lib" -L"$lp/lib/glibc")
    # A foreign object with a function nothing calls in its own section:
    # --gc-sections must collect it. The control links it without
    # --gc-sections and must keep it, so its absence below is collection,
    # not a missing input.
    gcc -c -O2 -fPIC -ffunction-sections "$src/lld-gc.c" -o "$ld2/lld-gc.o" || fail "lld: gcc -c lld-gc.c"
    if "${lk[@]}" -no-pie -Wl,-z,now "${np[@]}" "$ld2/lld-gc.o" -lc -lc_nonshared -o "$ld2/lake-nogc" > "$ld2/lake-nogc.log" 2>&1 \
        && nm "$ld2/lake-nogc" 2>/dev/null | has -E ' T lld_gc_unused$'; then
      pass "lld: lake-nogc: without --gc-sections the link keeps lld_gc_unused"
    else fail "lld: lake-nogc: the control link does not keep lld_gc_unused: $(head -3 "$ld2/lake-nogc.log")"; fi
    lldrun lake-pie DYN 1 0 "${lk[@]}" -Wl,-z,now -Wl,--gc-sections "${pie[@]}" "$ld2/lld-gc.o" -lc -lc_nonshared
    lldrun lake-np EXEC 1 0 "${lk[@]}" -no-pie -Wl,-z,now -Wl,--gc-sections "${np[@]}" "$ld2/lld-gc.o" -lc -lc_nonshared
    # A recorded unit --gc-sections discards whole (gc-unused.c, nothing
    # refers to it) is no unit of the checked link: the check lists it by
    # its record on standard output, alone, and passes over the units the
    # link kept, as for GNU ld's links below (#467); the program runs.
    if env -u CPATH -u C_INCLUDE_PATH "$cc" -c -fPIE "$src/gc-unused.c" -o "$ld2/gc-unused.pie.o"; then
      if "${lk[@]}" -Wl,-z,now -Wl,--gc-sections "${pie[@]}" "$ld2/gc-unused.pie.o" -lc -lc_nonshared -o "$ld2/lake-pie-gc" > "$ld2/lake-pie-gc.log" 2>&1; then
        gw=0
        python3 -I "$src/record-line.py" "$ld2/gc-unused.pie.o" "$ld2/lake-pie-gc" "$src/gc-unused.c" > "$ld2/lake-pie-gc.want" || gw=1
        "$cc" --check-image="$ld2/lake-pie-gc" > "$ld2/lake-pie-gc.chk" 2> "$ld2/lake-pie-gc.err"; gk=$?
        "$ld2/lake-pie-gc" > "$ld2/lake-pie-gc.out"; gs=$?
        if [ "$gw" = 0 ] && [ -s "$ld2/lake-pie-gc.want" ] && [ "$gk" = 0 ] && [ ! -s "$ld2/lake-pie-gc.err" ] \
           && cmp -s "$ld2/lake-pie-gc.want" "$ld2/lake-pie-gc.chk" && [ "$gs" = 0 ] && cmp -s "$ld2/lake-pie-gc.out" <(printf '4\n'); then
          pass "lld: lake-pie-gc: the unit --gc-sections discarded whole is listed, the kept units pass, runs"
        else fail "lld: lake-pie-gc: record line $gw, check exit $gk, run exit $gs: $(head -3 "$ld2/lake-pie-gc.err") $(head -3 "$ld2/lake-pie-gc.chk")"; fi
      else fail "lld: lake-pie-gc: the link failed: $(head -3 "$ld2/lake-pie-gc.log")"; fi
    else fail "lld: lean-cc -c -fPIE gc-unused.c"; fi
    # The second unit's record is replayed: the same image with that
    # record's source path renamed (same length) is refused, naming it.
    if [ -f "$ld2/lake-np" ]; then
      perl -pe 's{/lld-b\.c\0}{/lld-q.c\0}g' "$ld2/lake-np" > "$ld2/lake-np-q" && chmod +x "$ld2/lake-np-q"
      if "$cc" --check-image="$ld2/lake-np-q" > "$ld2/lake-np-q.chk" 2>&1; then
        fail "lld: lake-np-q: an image whose second record names a missing source must be refused"
      elif has 'lld-q\.c' < "$ld2/lake-np-q.chk"; then pass "lld: lake-np-q: the second unit's record is replayed (a renamed source is refused, by name)"
      else fail "lld: lake-np-q: $(head -3 "$ld2/lake-np-q.chk")"; fi
      # Both records replayable, but the first byte of the second unit's
      # `sum` changed in the image: refused, so `sum` is compared as
      # lld-b's code, not taken for a foreign function.
      local_sum=$(nm "$ld2/lake-np" | awk '$3 == "sum" { print $1 }')
      local_tx=$(LC_ALL=C readelf -S -W "$ld2/lake-np" | sed -n 's/^ *\[ *[0-9]*\] //p' | awk '$1 == ".text" { print $3, $4 }')
      if [ -n "$local_sum" ] && [ -n "$local_tx" ]; then
        off=$(( 16#$local_sum - 16#${local_tx% *} + 16#${local_tx#* } ))
        if cp "$ld2/lake-np" "$ld2/lake-np-b" && b=$(od -An -tu1 -j "$off" -N1 "$ld2/lake-np-b" | tr -d ' ') && [ -n "$b" ] \
            && printf "\\$(printf '%03o' $(( (b + 1) % 256 )))" | dd of="$ld2/lake-np-b" bs=1 seek="$off" conv=notrunc status=none \
            && ! cmp -s "$ld2/lake-np" "$ld2/lake-np-b"; then
          if "$cc" --check-image="$ld2/lake-np-b" > "$ld2/lake-np-b.chk" 2>&1; then
            fail "lld: lake-np-b: an image whose second unit's code differs from its record must be refused"
          elif has -F "decoder at $(printf '0x%x' $(( 16#$local_sum )))" < "$ld2/lake-np-b.chk"; then
            pass "lld: lake-np-b: the second unit's code is compared with its record (a changed byte of sum is refused at sum)"
          else fail "lld: lake-np-b: refused, but not at sum: $(head -3 "$ld2/lake-np-b.chk")"; fi
        else fail "lld: lake-np-b: cannot prepare the changed image"; fi
      else fail "lld: lake-np-b: no sum or .text in lake-np"; fi
    fi
  else skip "lld: no Lean toolchain clang and ld.lld for the Lake profile"; fi
fi


# Foreign objects under PT_GNU_RELRO (issue #244, the foreign-RELRO PR),
# through the reader and the model, not the predicate alone: gcc's
# relro_tab (relro-tab.c), relocated pointers in a PIE's .data.rel.ro
# under PT_GNU_RELRO, linked by gcc -pie -z now -z relro (explicit, not
# GNU ld's configured default) with a lean-cc unit. In each image
# relro_tab is a defined global object of positive size inside the
# protected pages, and no executable segment meets them. One unit that
# does not mention it passes from its records and runs; one that reads
# it is refused (exit 1) for that range alone, the range meeting an
# object our units mention (`ImageCheck.dynamicProblemsWith`).
fr="$out/frelro"; mkdir -p "$fr"
# frelro_range IMAGE: prints the page-rounded protected range "LO HI"
# (decimal) when IMAGE has one PT_GNU_RELRO header, a nonempty range,
# relro_tab a GLOBAL or WEAK OBJECT of positive size in .data.rel.ro
# inside it, and no PF_X load meeting it; fails otherwise.
frelro_range() {
  local f=$1 fv fz fn sec rv rz lo hi
  LC_ALL=C readelf -lW "$f" > "$f.seg" 2>&1 && LC_ALL=C readelf -SW "$f" > "$f.sec" 2>&1 \
    && LC_ALL=C readelf -sW "$f" > "$f.sym" 2>&1 || return 1
  [ "$(awk '$1 == "GNU_RELRO"' "$f.seg" | wc -l)" -eq 1 ] || return 1
  read -r rv rz < <(awk '$1 == "GNU_RELRO" { print $3, $6 }' "$f.seg")
  lo=$(( rv & ~0xfff )); hi=$(( (rv + rz) & ~0xfff )); [ "$lo" -lt "$hi" ] || return 1
  read -r fv fz fn < <(awk '$8 == "relro_tab" && $4 == "OBJECT" && ($5 == "GLOBAL" || $5 == "WEAK") && $7 != "UND" { print $2, $3, $7 }' "$f.sym")
  [ -n "${fv:-}" ] && [ "${fz:-0}" -gt 0 ] || return 1
  sec=$(sed -n 's/^ *\[ *\([0-9]*\)\] \([^ ]*\) .*/\1 \2/p' "$f.sec" | awk -v n="$fn" '$1 == n { print $2 }')
  [ "$sec" = .data.rel.ro ] && [ $(( 16#$fv )) -ge "$lo" ] && [ $(( 16#$fv + fz )) -le "$hi" ] || return 1
  # No executable load segment meets [lo, hi).
  awk -v lo="$lo" -v hi="$hi" '
    function hx(s,  n, i) { sub(/^0x/, "", s); n = 0; for (i = 1; i <= length(s); i++) n = n * 16 + index("0123456789abcdef", substr(s, i, 1)) - 1; return n }
    $1 == "LOAD" && $0 ~ / R?W?E +0x/ { v = hx($3); m = hx($6); if (m > 0 && v < hi && v + m > lo) bad = 1 }
    END { exit bad }' "$f.seg" || return 1
  echo "$lo $hi"
}
if gcc -c -O2 -fPIE "$src/relro-tab.c" -o "$fr/tab.o" && "$cc" -c -fPIE "$src/relro-main.c" -o "$fr/main.o" \
   && "$cc" -c -fPIE "$src/relro-use.c" -o "$fr/use.o" \
   && gcc -pie -Wl,-z,now,-z,relro "$fr/main.o" "$fr/tab.o" -o "$fr/a" && gcc -pie -Wl,-z,now,-z,relro "$fr/use.o" "$fr/tab.o" -o "$fr/b"; then
  if ! ra=$(frelro_range "$fr/a"); then fail "foreign RELRO: a: relro_tab is not a global object inside the protected pages, apart from code"
  elif "$cc" --check-image="$fr/a" > "$fr/a.chk" 2>&1 && [ ! -s "$fr/a.chk" ] && "$fr/a"; then
    pass "foreign RELRO: a foreign object our unit does not mention under PT_GNU_RELRO passes from the records, runs"
  else fail "foreign RELRO: the unmentioned relro_tab: $(head -3 "$fr/a.chk")"; fi
  if ! rb=$(frelro_range "$fr/b"); then fail "foreign RELRO: b: relro_tab is not a global object inside the protected pages, apart from code"
  else
    "$cc" --check-image="$fr/b" > "$fr/b.chk" 2>&1; rc=$?
    want=$(printf 'the candidate range [0x%x, 0x%x) a header describes (PT_GNU_RELRO) meets our pieces, code or an object' ${rb% *} ${rb#* })
    if [ "$rc" = 1 ] && has -F "(1 problems)" < "$fr/b.chk" && has -F -- "$want" < "$fr/b.chk"; then
      pass "foreign RELRO: a foreign object our unit reads under PT_GNU_RELRO is refused, for that range alone"
    else fail "foreign RELRO: the mentioned relro_tab: exit $rc, want 1 and '$want': $(head -3 "$fr/b.chk")"; fi
  fi
else fail "foreign RELRO: cannot build the fixtures"; fi

# --gc-sections (issue #244): a recorded unit the link discarded whole is
# no unit of the checked link. The check names it by its record on
# standard output, and runs over the units the link kept. A unit the link
# kept part of is refused (after the units it discarded whole are
# listed), and so is a link whose units all seem discarded, and one whose
# local symbols were stripped (ld -x): the anchors are gone but either the
# units' names are not, or no kept unit witnesses the local symbols. The
# links are GNU ld's (-fuse-ld=bfd); lld's whole discard is lake-pie-gc above. The
# compiles leave CPATH and C_INCLUDE_PATH unset, so that each record's
# directory is / (absolute sources, no relative include path).
gc="$out/gc"; mkdir -p "$gc"
cp "$src/gc-used.c" "$gc/stale.c"
for u in gc-main gc-used gc-unused gc-partial gc-pmain gc-static gc-ucall gc-vmain gc-decl1 gc-decl2 gc-decl3 gc-dmain gc-donly; do
  env -u CPATH -u C_INCLUDE_PATH "$cc" -c -fno-pie "$src/$u.c" -o "$gc/$u.o" || fail "lean-cc -c $u.c"
done
for u in gc-main gc-used gc-unused; do
  env -u CPATH -u C_INCLUDE_PATH "$cc" -c -fPIE "$src/$u.c" -o "$gc/$u-pie.o" || fail "lean-cc -c -fPIE $u.c"
done
env -u CPATH -u C_INCLUDE_PATH "$cc" -c -fno-pie "$gc/stale.c" -o "$gc/stale.o" || fail "lean-cc -c stale.c"
env -u CPATH -u C_INCLUDE_PATH "$cc" -c -fno-pie -DLIVE "$src/gc-variant.c" -o "$gc/var-live.o" \
  && env -u CPATH -u C_INCLUDE_PATH "$cc" -c -fno-pie "$src/gc-variant.c" -o "$gc/var-dead.o" || fail "lean-cc -c gc-variant.c"
# A source whose path has a backslash, a line feed and a carriage return,
# for the listing's escaping.
weird="$gc/$(printf 'we\\ir\nd\rx').c"; cp "$src/gc-unused.c" "$weird"
env -u CPATH -u C_INCLUDE_PATH "$cc" -c -fno-pie "$weird" -o "$gc/weird.o" || fail "lean-cc -c (an escaped path)"
gcc -c -O2 "$src/gc-fext.c" -o "$gc/fext.o" || fail "gcc -c gc-fext.c"
# A unit whose source goes stale after the link, which the link discards.
cp "$src/gc-unused.c" "$gc/gone.c"
env -u CPATH -u C_INCLUDE_PATH "$cc" -c -fno-pie "$gc/gone.c" -o "$gc/gone.o" || fail "lean-cc -c gone.c"
# And one whose source is removed after the link.
cp "$src/gc-partial.c" "$gc/gone2.c"
env -u CPATH -u C_INCLUDE_PATH "$cc" -c -fno-pie "$gc/gone2.c" -o "$gc/gone2.o" || fail "lean-cc -c gone2.c"
for f in gc-foreign-dmain gc-foreign-umain gc-wrap gc-wrap2; do gcc -c -O2 "$src/$f.c" -o "$gc/$f.o" || fail "gcc -c $f.c"; done
for f in gc-fnote1 gc-fnote2 gc-fnote3; do gcc -c "$src/$f.s" -o "$gc/$f.o" || fail "gcc -c $f.s"; done
# A partial link that keeps two input sections .note.vcc.unit apart
# (--unique): each row of the map would count the aggregate's records
# once more, so the check refuses it (a recorded restriction,
# docs/COMPLETENESS.md).
ld -r --unique=.note.vcc.unit "$gc/gc-main.o" "$gc/gc-used.o" -o "$gc/aggu.o" || fail "ld -r --unique aggu.o"
# A relative source compiled in a directory whose name has a backslash,
# a line feed and a carriage return, for the escaping of the record's
# directory.
wdir="$gc/$(printf 'c\\w\nd\rx')"; mkdir -p "$wdir"; cp "$src/gc-unused.c" "$wdir/u.c"
(cd "$wdir" && env -u CPATH -u C_INCLUDE_PATH "$cc" -c -fno-pie u.c -o "$gc/wcwd.o") || fail "lean-cc -c u.c (an escaped directory)"
# A partial link (ld -r) of a copy of gc-static.o with a kept unit: one
# .text, which the final link keeps, so the aggregate's copy is kept and
# the separate copy discarded.
ld -r "$gc/gc-main.o" "$gc/gc-used.o" "$gc/gc-static.o" -o "$gc/agg.o" || fail "ld -r agg.o"
# Both copies alone in one aggregate, which nothing refers to: both
# discarded, two lines.
ld -r "$gc/gc-static.o" "$gc/gc-static.o" -o "$gc/agg3.o" || fail "ld -r agg3.o"
# Both copies in one live aggregate: both kept.
ld -r "$gc/gc-main.o" "$gc/gc-used.o" "$gc/gc-static.o" "$gc/gc-static.o" -o "$gc/agg2.o" || fail "ld -r agg2.o"
gcc -c -O2 "$src/gc-foreign-main.c" -o "$gc/fmain.o" || fail "gcc -c gc-foreign-main.c"
gcc -c -O2 "$src/gc-foreign-pmain.c" -o "$gc/fpmain.o" || fail "gcc -c gc-foreign-pmain.c"
bfd() { gcc -fuse-ld=bfd -Wl,-z,now,--gc-sections "$@"; }
bfd -no-pie "$gc/gc-main.o" "$gc/gc-used.o" "$gc/gc-unused.o" -o "$gc/np" \
  && bfd -pie "$gc/gc-main-pie.o" "$gc/gc-used-pie.o" "$gc/gc-unused-pie.o" -o "$gc/pie" \
  && bfd -no-pie "$gc/gc-pmain.o" "$gc/gc-partial.o" -o "$gc/partial" \
  && bfd -no-pie "$gc/gc-pmain.o" "$gc/gc-partial.o" "$gc/gc-unused.o" -o "$gc/partial2" \
  && bfd -no-pie "$gc/fpmain.o" "$gc/gc-partial.o" "$gc/gc-unused.o" -o "$gc/fpartial" \
  && bfd -no-pie "$gc/fmain.o" "$gc/gc-partial.o" "$gc/gc-unused.o" -o "$gc/allgone" \
  && bfd -no-pie "$gc/gc-main.o" "$gc/gc-used.o" "$gc/gc-static.o" "$gc/gc-static.o" -o "$gc/twice" \
  && bfd -no-pie "$gc/gc-main.o" "$gc/gc-used.o" "$gc/gc-ucall.o" "$gc/fext.o" -o "$gc/ucall" \
  && bfd -no-pie "$gc/gc-vmain.o" "$gc/var-live.o" "$gc/var-dead.o" -o "$gc/variants" \
  && bfd -no-pie "$gc/gc-main.o" "$gc/gc-used.o" "$gc/weird.o" -o "$gc/$(printf 'im\\a\ng\rx')" \
  && bfd -no-pie -Wl,-x "$gc/gc-main.o" "$gc/gc-used.o" "$gc/gc-unused.o" -o "$gc/stripx" \
  && bfd -no-pie -s "$gc/gc-main.o" "$gc/gc-used.o" "$gc/gc-unused.o" -o "$gc/strips" \
  && bfd -no-pie "$gc/gc-main.o" "$gc/gc-unused.o" "$gc/stale.o" -o "$gc/stale" \
  && bfd -no-pie "$gc/gc-main.o" "$gc/gc-used.o" "$gc/gc-static.o" "$gc/gone.o" -o "$gc/gone" \
  && bfd -no-pie "$gc/gc-main.o" "$gc/gc-used.o" "$gc/gc-static.o" "$gc/gone2.o" -o "$gc/gone2" \
  && bfd -no-pie "$gc/gc-vmain.o" "$gc/gc-static.o" "$gc/var-live.o" "$gc/var-dead.o" -o "$gc/variants2" \
  && bfd -no-pie "$gc/agg.o" "$gc/gc-static.o" -o "$gc/copies" \
  && bfd -no-pie "$gc/agg.o" "$gc/gc-static.o" "$gc/gc-unused.o" -o "$gc/copies3" \
  && bfd -no-pie "$gc/agg2.o" -o "$gc/copies2" \
  && bfd -no-pie "$gc/gc-main.o" "$gc/gc-used.o" "$gc/agg3.o" -o "$gc/agg3" \
  && bfd -no-pie "$gc/gc-dmain.o" "$gc/gc-decl1.o" "$gc/gc-decl2.o" "$gc/gc-unused.o" -o "$gc/decls" \
  && bfd -no-pie "$gc/gc-foreign-dmain.o" "$gc/gc-donly.o" "$gc/gc-unused.o" -o "$gc/donly" \
  && bfd -no-pie -Wl,--emit-relocs "$gc/gc-main.o" "$gc/gc-used.o" "$gc/gc-unused.o" -o "$gc/np-er" \
  && bfd -no-pie -Wl,-u,shared_v "$gc/gc-main.o" "$gc/gc-used.o" "$gc/gc-decl1.o" "$gc/gc-decl3.o" -o "$gc/decls-gone" \
  && bfd -no-pie "$gc/gc-main.o" "$gc/gc-used.o" "$gc/wcwd.o" -o "$gc/wcwd" \
  || fail "link the --gc-sections images"
# The listing: exactly the expected lines, each built from the record in
# the unit's object (record-line.py, which also requires the record's
# path to be the source and its canonical path the source resolved).
# listed OUT IMAGE SUFFIX UNIT...: OUT holds the lines for the UNITs'
# objects $gc/UNIT$SUFFIX.o, the image displayed as IMAGE.
listed() { local f=$1 img=$2 sfx=$3; shift 3; : > "$gc/want"
  for u; do python3 -I "$src/record-line.py" "$gc/$u$sfx.o" "$img" "$src/$u.c" >> "$gc/want" || return 1; done
  cmp -s "$gc/want" "$f"; }
for k in np pie; do
  [ $k = pie ] && sfx=-pie || sfx=
  if "$cc" --check-image="$gc/$k" > "$gc/$k.out" 2>"$out/err" && listed "$gc/$k.out" "$gc/$k" "$sfx" gc-unused \
     && { "$gc/$k"; [ $? = 6 ]; }; then
    pass "--gc-sections ($k): the unit discarded whole is listed on standard output, the kept units pass"
  else fail "--gc-sections ($k): $(head -3 "$out/err") $(head -3 "$gc/$k.out")"; fi
done
# The same with the relocations kept (--emit-relocs); and an incompatible
# declaration (C17 6.2.7p2) only in a unit the link discarded
# (gc-decl3.c; gc-decl1.c's shared_v kept by -u): not part of the
# checked link, so accepted.
for c in "np-er|6|gc-unused" "decls-gone|6|gc-decl3"; do
  IFS='|' read -r k st lst <<< "$c"
  if "$cc" --check-image="$gc/$k" > "$gc/$k.out" 2>"$out/err" && listed "$gc/$k.out" "$gc/$k" "" $lst \
     && { "$gc/$k"; [ $? = "$st" ]; }; then
    pass "--gc-sections ($k): listing $lst, the kept units pass, runs"
  else fail "--gc-sections ($k): $(head -3 "$out/err") $(head -3 "$gc/$k.out")"; fi
done
if readelf -S -W "$gc/np-er" | has -E '\] \.rela\.text +RELA '; then pass "--gc-sections (np-er): .rela.text kept"
else fail "--gc-sections (np-er): no .rela.text"; fi
# Two copies of one object, both discarded: a line for each; a discarded
# unit's call of a foreign function needs no contract of the kept link,
# and the label it mentions, which the link collects, needs no address
# (Open.declsFit (e) is over the pieces the link placed; decision 50, C2c).
for c in "twice|gc-static gc-static" "agg3|gc-static gc-static" "ucall|gc-ucall"; do
  IFS='|' read -r k lst <<< "$c"
  if "$cc" --check-image="$gc/$k" > "$gc/$k.out" 2>"$out/err" && listed "$gc/$k.out" "$gc/$k" "" $lst; then
    pass "--gc-sections ($k): passes, listing $lst"
  else fail "--gc-sections ($k): $(head -3 "$out/err") $(head -3 "$gc/$k.out")"; fi
done
# The foreign function the discarded caller called is collected too.
if nm "$gc/fext.o" > "$gc/nm1" && nm "$gc/ucall" > "$gc/nm2" && grep -qE ' T ext_f$' "$gc/nm1" \
   && ! grep -qE ' [TtWw] ext_f$' "$gc/nm2"; then
  pass "--gc-sections (ucall): the foreign ext_f is defined in its object and not in the image"
else fail "--gc-sections (ucall): ext_f is not collected"; fi
# The listing's escaping, of the image's name and the record's paths.
wimg="$gc/$(printf 'im\\a\ng\rx')"
if "$cc" --check-image="$wimg" > "$gc/w.out" 2>"$out/err" \
   && python3 -I "$src/record-line.py" "$gc/weird.o" "$wimg" "$weird" > "$gc/want" && cmp -s "$gc/want" "$gc/w.out" \
   && [ "$(grep -c '' "$gc/w.out")" = 1 ]; then
  pass "--gc-sections: a backslash, line feed and carriage return in the listing's fields are escaped, one line"
else fail "--gc-sections: the listing's escaping: $(head -3 "$out/err") $(od -c "$gc/w.out" | head -3)"; fi
if "$cc" --check-image="$gc/wcwd" > "$gc/wc.out" 2>"$out/err" \
   && python3 -I "$src/record-line.py" "$gc/wcwd.o" "$gc/wcwd" u.c > "$gc/want" && cmp -s "$gc/want" "$gc/wc.out" \
   && has -F 'compiled in ' < "$gc/wc.out" && [ "$(grep -c '' "$gc/wc.out")" = 1 ]; then
  pass "--gc-sections: the record's directory is escaped in the listing too, one line"
else fail "--gc-sections: the directory's escaping: $(head -3 "$out/err") $(od -c "$gc/wc.out" | head -3)"; fi
# The kept units are compared with the image after the discards are
# read: a wrong independent disassembler fails the check, the discarded
# unit still listed.
FAKE_OBJDUMP_SED='s/\tret *$/\tleave/' "$cc" --check-image="$gc/np" --objdump="$src/fake-objdump.sh" \
  > "$gc/fk.out" 2>"$out/err"; r=$?
if [ $r = 1 ] && grep -qF "independent disassembler at" "$out/err" && listed "$gc/fk.out" "$gc/np" "" gc-unused; then
  pass "--gc-sections: the kept units are compared with the image (a wrong disassembler is refused)"
else fail "--gc-sections: a wrong disassembler (status $r): $(head -3 "$out/err") $(head -3 "$gc/fk.out")"; fi
# One snapshot of the image: a gcc that replaces the image while the
# records are replayed (swap-gcc.sh) changes nothing the check sees, the
# discards, the comparison or the disassembler's view (the replacement,
# partial, is refused, and its listing differs).
cp "$gc/np" "$gc/snap"; mkdir -p "$gc/swapbin"; ln -sf "$src/swap-gcc.sh" "$gc/swapbin/gcc"; rm -f "$gc/swapped"
real_gcc=$(command -v gcc)
PATH="$gc/swapbin:$PATH" REAL_GCC=$real_gcc SWAP_FROM="$gc/partial" SWAP_TO="$gc/snap" SWAP_FLAG="$gc/swapped" \
  "$cc" --check-image="$gc/snap" > "$gc/snap.out" 2>"$out/err"; r=$?
if [ $r = 0 ] && [ -e "$gc/swapped" ] && cmp -s "$gc/snap" "$gc/partial" && listed "$gc/snap.out" "$gc/snap" "" gc-unused; then
  pass "--gc-sections: the image replaced during the replay: the check reads its first snapshot throughout"
else fail "--gc-sections: the image replaced during the replay (status $r): $(head -3 "$out/err") $(head -3 "$gc/snap.out")"; fi
# Every record is replayed before the discards are read, and a replay
# that fails refuses the check with nothing listed, though a unit before
# it (gc-unused, gc-static) is discarded whole: a stale kept unit, a
# stale discarded one, a removed source, and two compiles of one source
# under one tag.
printf 'int bias = 5;\nint used(int x) { return x + bias; }\n' > "$gc/stale.c"
printf 'int unused_counter = 8;\nint unused(int x) { return x; }\n' > "$gc/gone.c"
rm -f "$gc/gone2.c"
for c in "stale|rebuild" "gone|rebuild" "gone2|cannot be recompiled" "variants2|two lean-cc units with the tag"; do
  IFS='|' read -r img want <<< "$c"
  "$cc" --check-image="$gc/$img" > "$gc/st.out" 2>"$out/err"; r=$?
  if [ $r = 1 ] && grep -qF -- "$want" "$out/err" && [ ! -s "$gc/st.out" ]; then
    pass "--gc-sections: $img refused before the discards are read ($want), nothing listed"
  else fail "--gc-sections: $img (status $r): $(head -3 "$out/err") $(head -3 "$gc/st.out")"; fi
done
# Two identical records, one copy kept (in the ld -r aggregate) and the
# other discarded: which cannot be told from the symbols; refused. Both
# copies kept (one aggregate): the anchors are ambiguous; refused.
for c in "copies|unit $src/gc-static.c: the image carries 2 identical records of it but fewer copies" \
         "copies2|that places a piece names several symbols of the image"; do
  IFS='|' read -r img want <<< "$c"
  "$cc" --check-image="$gc/$img" > "$gc/cp.out" 2>"$out/err"; r=$?
  if [ $r = 1 ] && grep -qF -- "$want" "$out/err" && [ ! -s "$gc/cp.out" ]; then
    pass "--gc-sections: $img (two identical records): refused ($want), nothing listed"
  else fail "--gc-sections: $img (status $r): $(head -3 "$out/err") $(head -3 "$gc/cp.out")"; fi
done
# A copy-count refusal beside a discard established whole: listed.
"$cc" --check-image="$gc/copies3" > "$gc/cp.out" 2>"$out/err"; r=$?
if [ $r = 1 ] && grep -qF "the image carries 2 identical records of it but fewer copies" "$out/err" \
   && listed "$gc/cp.out" "$gc/copies3" "" gc-unused; then
  pass "--gc-sections: copies3 refused for its copies, gc-unused listed"
else fail "--gc-sections: copies3 (status $r): $(head -3 "$out/err") $(head -3 "$gc/cp.out")"; fi
# The kept units' data and source interface are checked after the
# discards are read: a changed initializer of a kept unit (bias), and
# two kept units whose declarations of one object do not agree (C17
# 6.2.7p2), each refused with the discarded unit listed. A unit of data
# alone, read by a foreign main, witnesses by its .data anchor.
python3 -I "$src/corrupt.py" "$gc/np" "$gc/npdata" code bias 0 || fail "corrupt npdata"
for c in "npdata|ImageError.data" "decls|the C units do not link: the declarations of 'shared_v' do not agree"; do
  IFS='|' read -r img want <<< "$c"
  "$cc" --check-image="$gc/$img" > "$gc/k.out" 2>"$out/err"; r=$?
  if [ $r = 1 ] && grep -qF -- "$want" "$out/err" && listed "$gc/k.out" "$gc/$img" "" gc-unused; then
    pass "--gc-sections: $img: the kept units are checked ($want), the discarded one listed"
  else fail "--gc-sections: $img (status $r): $(head -3 "$out/err") $(head -3 "$gc/k.out")"; fi
done
if "$cc" --check-image="$gc/donly" > "$gc/k.out" 2>"$out/err" && listed "$gc/k.out" "$gc/donly" "" gc-unused \
   && { "$gc/donly"; [ $? = 6 ]; }; then
  pass "--gc-sections: a kept unit of data alone witnesses by its .data anchor"
else fail "--gc-sections: donly: $(head -3 "$out/err") $(head -3 "$gc/k.out")"; fi
# The disassembler's private copy of the image follows the driver's
# TMPDIR fallback: a TMPDIR that does not exist is passed over.
if TMPDIR=/nonexistent/vcc-tmp "$cc" --check-image="$gc/np" > "$gc/t.out" 2>"$out/err" && listed "$gc/t.out" "$gc/np" "" gc-unused; then
  pass "--gc-sections: a TMPDIR that does not exist: the check runs (the image's copy in /tmp)"
else fail "--gc-sections: a missing TMPDIR: $(head -3 "$out/err")"; fi
# The listing is written, and flushed, before any diagnostic (one merged
# stream), and a listing that cannot be written fails the check.
"$cc" --check-image="$gc/partial2" > "$gc/m.out" 2>&1; r=$?
if [ $r = 1 ] && python3 -I "$src/record-line.py" "$gc/gc-unused.o" "$gc/partial2" "$src/gc-unused.c" > "$gc/want" \
   && [ "$(head -1 "$gc/m.out")" = "$(cat "$gc/want")" ] && tail -n +2 "$gc/m.out" | has -F "only a whole unit may be discarded"; then
  pass "--gc-sections: the listing comes before the refusal on one stream"
else fail "--gc-sections: listing order (status $r): $(head -3 "$gc/m.out")"; fi
"$cc" --check-image="$gc/np" > /dev/full 2>"$out/err"; r=$?
if [ $r = 1 ] && grep -qF "no space left on device" "$out/err"; then
  pass "--gc-sections: a listing that cannot be written (/dev/full) fails the check"
else fail "--gc-sections: /dev/full (status $r): $(head -3 "$out/err")"; fi
# The exit status, diagnostic and standard output of a refused check.
# A diagnostic with the checkout's path is @GONE@ in the rows (split at
# |), substituted after the split.
gone="no symbol of any lean-cc unit is in the image ($src/gc-partial.c, $src/gc-unused.c): the link discarded every unit (--gc-sections?) or its symbols were stripped"
refused() { local img=$1 want=$2; shift 2
  "$cc" --check-image="$img" > "$gc/r.out" 2>"$out/err"; local r=$?
  [ $r = 1 ] && grep -qF -- "$want" "$out/err" && listed "$gc/r.out" "$img" "" "$@"; }
for c in "partial|only a whole unit may be discarded" "partial2|only a whole unit may be discarded|gc-unused" \
         "fpartial|only a whole unit may be discarded|gc-unused" \
         "allgone|@GONE@" \
         "stripx|no symbol of the lean-cc units $src/gc-unused.c is in the image, and no unit's local anchor is retained in it" "strips|no symbol table"; do
  IFS='|' read -r img want lst <<< "$c"; want=${want//@GONE@/"$gone"}
  if refused "$gc/$img" "$want" $lst; then pass "--gc-sections: $img refused ($want), listing ${lst:-nothing}"
  else fail "--gc-sections: $img: $(head -3 "$out/err") $(head -3 "$gc/r.out")"; fi
done
# Every piece of a unit given explicitly (--c-unit) must be placed, and
# nothing is listed.
env -u CPATH -u C_INCLUDE_PATH "$cc" --check-image="$gc/np" --c-unit="$src/gc-main.c" --c-unit="$src/gc-used.c" --c-unit="$src/gc-unused.c" -fno-pie \
  > "$gc/cu.out" 2>"$out/err"; r=$?
if [ $r = 1 ] && grep -qF "that places a piece is not in the image's symbol table" "$out/err" && [ ! -s "$gc/cu.out" ]; then
  pass "--gc-sections: an explicit --c-unit the link discarded is refused, nothing listed"
else fail "--gc-sections: an explicit --c-unit the link discarded (status $r): $(head -3 "$out/err") $(head -3 "$gc/cu.out")"; fi
# Registered units (--unit) override the records too: the image's
# discarded C unit is neither replayed nor listed, and the registered
# units, not in this image, are refused.
"$cc" --check-image="$gc/np" --unit=demo --unit=aux --foreign=helper:1 > "$gc/cu2.out" 2>"$out/err"; r=$?
if [ $r = 1 ] && [ ! -s "$gc/cu2.out" ] && ! grep -qF "discarded unit" "$out/err"; then
  pass "--gc-sections: explicit --unit: the records are not read, nothing listed, the registered units refused"
else fail "--gc-sections: explicit --unit (status $r): $(head -3 "$out/err") $(head -3 "$gc/cu2.out")"; fi
# The driver's own link with -Wl,--gc-sections: the same accounting, and
# the kept units checked (-fvcc-require-image-check).
# The driver's links compile with the same environment as the objects
# above (records compiled in /), and pin the executable's kind: own's are
# ET_EXEC (-no-pie), ownpie's ET_DYN (-pie).
own() { env -u CPATH -u C_INCLUDE_PATH "$cc" -fno-pie -no-pie -fuse-ld=bfd -fvcc-require-image-check "$@" -Wl,--gc-sections; }
ownpie() { env -u CPATH -u C_INCLUDE_PATH "$cc" -fPIE -pie -fuse-ld=bfd -fvcc-require-image-check "$@" -Wl,--gc-sections; }
free() { env -u CPATH -u C_INCLUDE_PATH "$cc" -nostdlib -fno-pie -no-pie -fuse-ld=bfd "$@" -Wl,--gc-sections; }
freewrap() { free "$@" -Wl,--wrap=main; }
# A unit compiled in the invocation whose note a linker script drops:
# refused, not listed.
dropnote() { own "$src/gc-unused.c" "$@" "$src/gc-drop-note.ld"; }
# Two identical records, one of whose notes a linker script drops (the
# copy's name matches the script's pattern): the image carries fewer
# than the included inputs do; refused.
cp "$gc/gc-static.o" "$gc/gc-unused-copy.o"
dropcopy() { own "$@" "$src/gc-drop-note.ld"; }
# The same with the map's discarded inputs hidden: refused for that.
dropcopyx() { dropcopy "$@" -Wl,--no-print-map-discarded; }
# A C file compiled in the invocation (its object's name matches the
# script's pattern) whose record an earlier object of the same compile
# also carries: one note dropped, refused.
cp "$src/gc-static.c" "$gc/gc-unused-static.c"
env -u CPATH -u C_INCLUDE_PATH "$cc" -c -fno-pie "$gc/gc-unused-static.c" -o "$gc/saved.o" || fail "lean-cc -c gc-unused-static.c"
dropsaved() { own "$gc/gc-unused-static.c" "$@" "$src/gc-drop-note.ld"; }
# The same object given directly and from a thin archive, one copy's
# note dropped (the map names the object once).
rm -f "$gc/libthin.a"; (cd "$gc" && ar crT libthin.a "$gc/gc-static.o") || fail "ar crT libthin.a"
dropthin() { own "$@" -Wl,--whole-archive "$gc/libthin.a" -Wl,--no-whole-archive "$src/gc-drop-thin.ld"; }
movethin() { own "$@" -Wl,--whole-archive "$gc/libthin.a" -Wl,--no-whole-archive "$src/gc-move-thin.ld"; }
movethin2() { own "$@" -Wl,--whole-archive "$gc/libthin.a" -Wl,--no-whole-archive "$src/gc-move-thin2.ld"; }
# A foreign note section of another name (gc-fnote1), discarded or moved
# by a script: the records are intact, so the link is checked. One of the
# records' own name, even with another owner's note (gc-fnote2), is
# refused: only the map's shape the reader understands is accepted.
dropfnote() { own "$@" "$src/gc-drop-fnote.ld"; }
movefnote() { own "$@" "$src/gc-move-fnote.ld"; }
# The name with a trailing space is another section: gc-fnote3's note
# section, moved, is no record section (accepted); gc-fnote2's, moved
# into an output section of that name, is refused.
movefnotesp() { own "$@" "$src/gc-move-fnote-sp.ld"; }
# The same object given directly and as libthin.a's member, both notes
# kept: two rows, two copies, two lines.
thin() { own "$@" -Wl,--whole-archive "$gc/libthin.a" -Wl,--no-whole-archive; }
# A record of a kept unit (main, in aggu.o) under the root -u.
ownu() { own "$@" -Wl,-u,shared_v; }
# Stripped links: local symbols (-x) and the whole symbol table (-s).
ownx() { own "$@" -Wl,-x; }
owns() { own "$@" -s; }
# The last of --print-map-discarded and --no-print-map-discarded wins.
pmdlast() { own "$@" -Wl,--print-map-discarded,--no-print-map-discarded; }
if own "$gc/gc-main.o" "$gc/gc-used.o" "$gc/gc-unused.o" -o "$gc/own" > "$gc/own.out" 2>"$out/err" \
   && listed "$gc/own.out" "$gc/own" "" gc-unused && { "$gc/own"; [ $? = 6 ]; } \
   && readelf -h "$gc/own" | has -E 'Type: +EXEC'; then
  pass "lean-cc's link with -Wl,--gc-sections (ET_EXEC): the discarded unit is listed, the kept ones checked"
else fail "lean-cc's link with -Wl,--gc-sections: $(head -3 "$out/err") $(head -3 "$gc/own.out")"; fi
if ownpie "$gc/gc-main-pie.o" "$gc/gc-used-pie.o" "$gc/gc-unused-pie.o" -o "$gc/own-pie" > "$gc/r.out" 2>"$out/err" \
   && listed "$gc/r.out" "$gc/own-pie" -pie gc-unused && { "$gc/own-pie"; [ $? = 6 ]; } \
   && readelf -h "$gc/own-pie" | has -E 'Type: +DYN'; then
  pass "lean-cc's link with -Wl,--gc-sections (a PIE, ET_DYN): the discarded unit is listed, the kept ones checked"
else fail "lean-cc's link with -Wl,--gc-sections, a PIE: $(head -3 "$out/err") $(head -3 "$gc/r.out")"; fi
printf 'old\n' > "$gc/own-full"; cp "$gc/own-full" "$gc/seed"
own "$gc/gc-main.o" "$gc/gc-used.o" "$gc/gc-unused.o" -o "$gc/own-full" > /dev/full 2>"$out/err"; r=$?
if [ $r = 1 ] && grep -qF "no space left on device" "$out/err" && cmp -s "$gc/seed" "$gc/own-full"; then
  pass "lean-cc's link: a listing that cannot be written (/dev/full) fails the link, the old output kept"
else fail "lean-cc's link, /dev/full (status $r): $(head -3 "$out/err")"; fi
if own "$gc/gc-main.o" "$gc/gc-used.o" "$gc/gc-unused.o" -Wl,--no-print-map-discarded,--print-map-discarded -o "$gc/own-pmd" \
     > "$gc/r.out" 2>"$out/err" && listed "$gc/r.out" "$gc/own-pmd" "" gc-unused; then
  pass "lean-cc's link: --no-print-map-discarded then --print-map-discarded: the map lists the discards; checked"
else fail "lean-cc's link, own-pmd: $(head -3 "$out/err")"; fi
# A unit compiled in the invocation, and discarded: listed from the
# image's note of it.
# The expected line is built from an object compiled separately with
# the same options (gc-unused.o), and the image holds the record once.
if own "$src/gc-unused.c" "$gc/gc-main.o" "$gc/gc-used.o" -o "$gc/own-here" > "$gc/r.out" 2>"$out/err" \
   && python3 -I "$src/record-line.py" --once "$gc/own-here" "$gc/own-here" "$src/gc-unused.c" > /dev/null \
   && python3 -I "$src/record-line.py" "$gc/gc-unused.o" "$gc/own-here" "$src/gc-unused.c" > "$gc/want" \
   && cmp -s "$gc/want" "$gc/r.out" && { "$gc/own-here"; [ $? = 6 ]; }; then
  pass "lean-cc's link of a C file it compiles, which the link discards: listed by its record, the rest checked"
else fail "lean-cc's link, own-here: $(head -3 "$out/err") $(head -3 "$gc/r.out")"; fi
for c in "own|own-twice|6|gc-main gc-used gc-static gc-static|gc-static gc-static" \
         "own|own-ucall|6|gc-main gc-used gc-ucall fext|gc-ucall" \
         "own|own-agg3|6|gc-main gc-used agg3|gc-static gc-static" \
         "free|own-free|6|gc-main gc-used gc-unused|gc-unused" \
         "dropfnote|own-dropfnote|6|gc-main gc-used gc-unused gc-fnote1|gc-unused" \
         "movefnote|own-movefnote|6|gc-main gc-used gc-unused gc-fnote1|gc-unused" \
         "own|own-fnote2|6|gc-main gc-used gc-unused gc-fnote2|gc-unused" \
         "movefnote|own-movefnote3|6|gc-main gc-used gc-unused gc-fnote3|gc-unused" \
         "thin|own-thin|6|gc-main gc-used gc-static|gc-static gc-static" \
         "ownu|own-decls-gone|6|gc-main gc-used gc-decl1 gc-decl3|gc-decl3"; do
  IFS='|' read -r how img st ins lst <<< "$c"
  objs=(); for i in $ins; do objs+=("$gc/$i.o"); done
  if $how "${objs[@]}" -o "$gc/$img" > "$gc/r.out" 2>"$out/err" && listed "$gc/r.out" "$gc/$img" "" $lst \
     && { "$gc/$img"; [ $? = "$st" ]; }; then
    if [ "$img" = own-ucall ] && { ! nm "$gc/$img" > "$gc/nm3" || grep -qE ' [TtWw] ext_f$' "$gc/nm3"; }; then
      fail "lean-cc's link, own-ucall: ext_f is not collected"; continue; fi
    pass "lean-cc's link, $img: listing $lst, the kept units checked, runs"
  else fail "lean-cc's link, $img: $(head -3 "$out/err") $(head -3 "$gc/r.out")"; fi
done
# Refused links keep the old output: a unit kept in part, every unit gone
# (with and without -fvcc-require-image-check: the refusal is the
# driver's default), and a kept unit the image does not match (a wrong
# independent disassembler, after the discards are read).
nreq() { env -u CPATH -u C_INCLUDE_PATH "$cc" -fno-pie -no-pie -fuse-ld=bfd "$@" -Wl,--gc-sections; }
fk() { VCC_OBJDUMP="$src/fake-objdump.sh" FAKE_OBJDUMP_SED='s/\tret *$/\tleave/' own "$@"; }
for c in "own|own-partial|only a whole unit may be discarded|gc-pmain gc-partial gc-unused|gc-unused" \
         "own|own-allgone|@GONE@|fmain gc-partial gc-unused|" \
         "nreq|own-allgone2|@GONE@|fmain gc-partial gc-unused|" \
         "fk|own-fake|independent disassembler at|gc-main gc-used gc-unused|gc-unused" \
         "own|own-variants|two lean-cc units with the tag|gc-vmain var-live var-dead|" \
         "free|own-free-foreign|a freestanding link (-nostdlib) must define 'int main(void)'|fmain gc-unused|" \
         "own|own-copies|the image carries 2 identical records of it but fewer copies|agg gc-static|" \
         "own|own-copies2|that places a piece names several symbols of the image|agg2|" \
         "own|own-stale|rebuild|gc-main gc-unused stale|" \
         "own|own-gone|rebuild|gc-main gc-used gc-static gone|" \
         "own|own-gone2|cannot be recompiled|gc-main gc-used gc-static gone2|" \
         "own|own-variants2|two lean-cc units with the tag|gc-vmain gc-static var-live var-dead|" \
         "own|own-decls|the C units do not link: the declarations of 'shared_v' do not agree|gc-dmain gc-decl1 gc-decl2 gc-unused|gc-unused" \
         "free|own-free-witness|a freestanding link (-nostdlib) must define 'int main(void)'|gc-foreign-umain gc-used gc-unused|" \
         "freewrap|own-free-wrap|the startup code calls|gc-main gc-used gc-unused gc-wrap|gc-unused" \
         "freewrap|own-free-wrap2|the model has no main|gc-main gc-used gc-unused gc-wrap2|gc-main gc-unused" \
         "dropnote|own-dropnote|among its discarded input sections|gc-main gc-used|" \
         "dropcopy|own-dropcopy|among its discarded input sections|gc-main gc-used gc-static gc-unused-copy|" \
         "dropcopyx|own-dropcopyx|--no-print-map-discarded, which leaves them out, is not supported|gc-main gc-used gc-static gc-unused-copy|" \
         "dropsaved|own-dropsaved|among its discarded input sections|gc-main gc-used saved|" \
         "dropthin|own-dropthin|among its discarded input sections|gc-main gc-used gc-static|" \
         "movethin|own-movethin|placed in another output section (.notes.backup|gc-main gc-used gc-static|" \
         "dropfnote|own-dropfnote2|among its discarded input sections|gc-main gc-used gc-unused gc-fnote2|" \
         "movefnote|own-movefnote2|placed in another output section (.notes.backup|gc-main gc-used gc-unused gc-fnote2|" \
         "movethin2|own-movethin2|placed in another output section (.note.vcc.unit backup|gc-main gc-used gc-static|" \
         "movefnotesp|own-movefnotesp|placed in another output section (.note.vcc.unit ;|gc-main gc-used gc-unused gc-fnote2|" \
         "own|own-aggu|or a partial link, ld -r, left one object more than one input section|aggu gc-unused|" \
         "ownx|own-stripx|no unit's local anchor is retained in it|gc-main gc-used gc-unused|" \
         "owns|own-strips|whether the link discarded the unit cannot be told|gc-main gc-used gc-unused|" \
         "pmdlast|own-pmd-last|--no-print-map-discarded, which leaves them out, is not supported|gc-main gc-used gc-unused|" \
         "own|own-copies-listed|the image carries 2 identical records of it but fewer copies|agg gc-static gc-unused|gc-unused"; do
  IFS='|' read -r how img want ins lst <<< "$c"; want=${want//@GONE@/"$gone"}
  objs=(); for i in $ins; do objs+=("$gc/$i.o"); done
  printf 'old\n' > "$gc/$img"; cp "$gc/$img" "$gc/seed"
  $how "${objs[@]}" -o "$gc/$img" > "$gc/r.out" 2>"$out/err"; r=$?
  if [ $r = 1 ] && grep -qF -- "$want" "$out/err" && listed "$gc/r.out" "$gc/$img" "" $lst && cmp -s "$gc/seed" "$gc/$img"; then
    pass "lean-cc's link, $img: refused ($want), listing ${lst:-nothing}, the old output kept"
  else fail "lean-cc's link, $img: $(head -3 "$out/err") $(head -3 "$gc/r.out")"; fi
done

# --- Links with a common symbol of ours (tests/link-image/commons.sh,
#     docs/design/COMMON-EVIDENCE.md section 9): its result lines replayed
#     here, and a failure for an exit with no FAIL line or no trailer.
"$src/commons.sh" > "$out/commons.log" 2>&1; crc=$?
while IFS= read -r l; do
  case $l in
    "PASS commons: "*) pass "${l#PASS }" ;;
    "FAIL commons: "*) fail "${l#FAIL }" ;;
    "SKIP commons: "*) skip "${l#SKIP }" ;;
  esac
done < "$out/commons.log"
if ! tail -1 "$out/commons.log" | has -E '^commons: [1-9][0-9]* results$'; then
  fail "commons.sh did not finish: $(tail -3 "$out/commons.log")"
elif [ "$crc" != 0 ] && ! grep -q '^FAIL commons: ' "$out/commons.log"; then
  fail "commons.sh exited $crc with no FAIL line"
fi

echo "link-image: $(wc -c < "$results" | tr -d ' ') results"
[ "$nfail" -eq 0 ]
