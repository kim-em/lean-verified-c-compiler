#!/usr/bin/env bash
# Real links with a common symbol of ours (docs/design/COMMON-EVIDENCE.md,
# section 9; issue #1068), run by tests/link-image.sh in the link-image
# area. Our units are structural until the compiler emits commons (PR 4,
# #1077): hand-written `.comm` units assembled with GNU as, each with a
# lean-cc unit note, beside foreign C (gcc, -fcommon where a case says so)
# or assembly, linked by GNU ld with the repository's freestanding startup
# (start.s) or hosted. Each case runs the test tool vcc-common-evidence
# (tests/lean/CommonEvidenceTool.lean: the driver's input collection, its
# common-aware discard classification, then checkFileCommons) or the real
# CLI through it (--cli: CheckImage.runWith with a test registry), and
# asserts the exit status and the diagnostic. Prints PASS/FAIL/SKIP lines
# ("PASS commons: ..."), then "commons: N results".
set -uo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
src="$root/tests/link-image"
d="$root/tests/out/link-image-commons"
rm -rf "$d"; mkdir -p "$d" "$d/elsewhere"
n=0; nfail=0
pass() { n=$((n + 1)); printf 'PASS commons: %s\n' "${1//$'\n'/ }"; }
fail() { n=$((n + 1)); nfail=$((nfail + 1)); printf 'FAIL commons: %s\n' "${1//$'\n'/ }"; }
skip() { n=$((n + 1)); printf 'SKIP commons: %s\n' "${1//$'\n'/ }"; }
trailer() { echo "commons: $n results"; }
# has GREP-ARGS: grep -q of standard input that reads all of it (#58).
has() { local r; grep -q "$@"; r=$?; cat > /dev/null; return $r; }
T="$root/.lake/build/bin/vcc-common-evidence"
if ! (cd "$root" && lake build vcc-common-evidence > "$d/build.log" 2>&1) || [ ! -x "$T" ]; then
  fail "build vcc-common-evidence: $(tail -3 "$d/build.log")"; trailer; exit 1
fi
cd "$d" || exit 1

# unit NAME BODY: NAME.s, the assembly BODY followed by a lean-cc unit
# note ("commons-NAME"), and NAME.o, assembled by GNU as (AS_FLAGS).
unit() {
  local desc="commons-$1"
  { printf '%s\n' "$2"
    printf '\t.section .note.vcc.unit,"",@note\n\t.balign 4\n\t.long 4\n\t.long %d\n\t.long 1\n' "${#desc}"
    printf '\t.byte 86, 67, 67, 0\n\t.ascii "%s"\n\t.balign 4\n\t.section .note.GNU-stack,"",@progbits\n' "$desc"
  } > "$1.s"
  as ${AS_FLAGS:-} "$1.s" -o "$1.o"
}
# asm NAME BODY: a foreign assembly object, no note.
asm() { printf '%s\n\t.section .note.GNU-stack,"",@progbits\n' "$2" > "$1.s"; as ${AS_FLAGS:-} "$1.s" -o "$1.o"; }
# cc NAME C [GCC FLAGS]: a foreign C object.
cc() { printf '%s\n' "$2" > "$1.c"; gcc -c -O2 -fno-pic -fno-asynchronous-unwind-tables "${@:3}" "$1.c" -o "$1.o"; }
# lnk OUT LD-ARGS: a freestanding static link with its map (OUT.map).
lnk() { local o=$1; shift; ld -static --emit-relocs -Map="$o.map" "$@" -o "$o" > "$o.ld.log" 2>&1; }
# ck LABEL RC PATTERN TOOL-ARGS: the tool's exit status is RC and its
# output (both streams) has the fixed string PATTERN.
ck() {
  local label=$1 want=$2 pat=$3; shift 3
  "$T" "$@" > "$d/ck.out" 2>&1; local r=$?
  if [ "$r" = "$want" ] && grep -qF -- "$pat" "$d/ck.out"; then pass "$label"
  else fail "$label: exit $r (want $want, '$pat'): $(head -c 600 "$d/ck.out")"; fi
}
# The checks of an image OUT with its own map.
ev() { local o=$1; shift; echo --image="$o" --map="$o.map" "$@"; }

as "$src/start.s" -o start.o || { fail "assemble start.s"; trailer; exit 1; }
"$T" --print-startup > vstart.s && as vstart.s -o vstart.o || { fail "the driver's startup"; trailer; exit 1; }

A=a+common=x/4/4@a.s
unit a $'\t.comm x,4,4'
unit a32 $'\t.comm x,32,32'
unit a16 $'\t.comm x,16,16'
unit ah $'\t.hidden x\n\t.comm x,4,4'
MAINX=$'\t.text\n\t.type main, @function\n\t.globl main\nvcc_main_anchor:\nmain:\n\tmovq x(%rip), %rax\n\tret\n\t.size main, .-main'
unit am "$MAINX"$'\n\t.comm x,4,4'
AM=am+main=x+common=x/4/4@am.s
cc mainx 'extern int x; int main(void) { return x; }'
cc hmain 'extern int x; int main(void) { return x; }'
cc weakx '__attribute__((weak)) int x = 7; int main(void) { return x; }'
asm c32 $'\t.comm x,32,32'
asm c16 $'\t.comm x,16,16'

# --- 1. Common beats weak, both orders: accepted, commonStorage 4 4, exit 0.
for ord in "a.o weakx.o" "weakx.o a.o"; do
  lnk w1 start.o $ord
  ./w1; st=$?
  ck "1. common beats weak ($ord): accepted, commonStorage 4 4" 0 "commonStorage 4 4" $(ev w1 --unit=$A --print-resolution=x)
  [ $st = 0 ] && pass "1. common beats weak ($ord): the program exits with x, 0" || fail "1. ($ord): exit $st"
done

# --- 2. A sized regular winner (.size 8) with .comm x,32,32 before and
#     after it, beside ours; and a weak x before and after the winner.
asm s8 $'\t.data\n\t.globl x\n\t.type x, @object\n\t.size x, 8\nx:\n\t.quad 5'
asm wk $'\t.data\n\t.weak x\n\t.type x, @object\n\t.size x, 4\nx:\n\t.long 9'
# The weak loser beside the larger request too (c32.o), before and after
# the winner; the final row is the winner's, of its input size 8.
for ord in "c32.o s8.o" "s8.o c32.o" "wk.o s8.o c32.o" "c32.o s8.o wk.o"; do
  lnk r2 start.o mainx.o a.o $ord
  ck "2. a sized regular winner ($ord): its evidence holds, refused as a foreign override of our common" 1 "a foreign regular definition overrides a common of ours" $(ev r2 --unit=$A)
  row=$(readelf -sW r2 | awk '$8 == "x" { print $3, $4, $5 }')
  [ "$row" = "8 OBJECT GLOBAL" ] && pass "2. ($ord): the final row is the winner's (8 OBJECT GLOBAL)" || fail "2. ($ord): the final row is '$row'"
done
# Its final row's binding made weak, or its size changed: commonRow.
lnk r2 start.o mainx.o a.o s8.o
if python3 -I "$src/commons-patch.py" r2 r2w x bind 2 && cp r2.map r2w.map; then
  ck "2. the winner's final row made STB_WEAK: refused" 1 "the image's symbol row" $(ev r2w --unit=$A)
else fail "2. patching the winner's binding"; fi
if python3 -I "$src/commons-patch.py" r2 r2s x size 4 && cp r2.map r2s.map; then
  ck "2. the winner's final row's st_size changed: refused" 1 "its st_size is 4, not 8" $(ev r2s --unit=$A)
else fail "2. patching the winner's st_size"; fi

# --- 3. All-common, with a GCC -fcommon int x[8]: both orders.
cc fc8 'int x[8];' -fcommon
for ord in "a.o fc8.o" "fc8.o a.o"; do
  lnk r3 start.o mainx.o $ord
  ck "3. all-common with gcc -fcommon int x[8] ($ord): accepted, commonStorage 32" 0 "commonStorage 32" $(ev r3 --unit=$A --print-resolution=x)
done

# --- 4. An unsized winner crossed by two requests: commonProviderUnsized
#     in both orders, whose final st_size values differ (P3).
asm su $'\t.data\n\t.globl x\n\t.type x, @object\nx:\n\t.quad 5'
sizes=
for ord in "a.o su.o c32.o" "c32.o su.o a.o"; do
  lnk r4 start.o mainx.o $ord
  sizes="$sizes $(readelf -sW r4 | awk '$8 == "x" { print $3 }')"
  ck "4. an unsized winner ($ord): refused" 1 "has st_size 0 in its input" $(ev r4 --unit=$A)
done
# GNU ld 2.41 writes 4 (the first request's) and 32 (c32.o's): two
# distinct permutations.
[ "$sizes" = " 4 32" ] && pass "4. the two orders' final sizes are 4 and 32" || fail "4. final sizes:$sizes (want 4 32)"
[ "$(readelf -sW su.o | awk '$8 == "x" { print $3 }')" = 0 ] && pass "4. the winner's input st_size is 0" || fail "4. su.o's x is sized"

# --- 5. --gc-sections.
unit ac $'\t.text\n\t.globl cf\n\t.type cf, @function\ncf:\n\tret\n\t.size cf, 1\n\t.comm x,4,4'
AC=ac+fn=cf+common=x/4/4@ac.s
cc callcf 'void cf(void); int main(void) { cf(); return 0; }'
lnk r5a --gc-sections start.o callcf.o ac.o
ck "5. a retained unit whose COMMON is discarded: refused" 1 "is in the map's discarded list" $(ev r5a --unit=$AC)
lnk r5n --gc-sections --no-print-map-discarded start.o callcf.o ac.o
ck "5. the same under --no-print-map-discarded: commonMapIncomplete" 1 "has no row in the link map" $(ev r5n --unit=$AC)
cc main16 'extern int x; int main(void) { return x; }'
lnk r5b --gc-sections start.o am.o ac.o c16.o
ck "5. a unit discarded whole whose request merged: commonDiscardedUnit" 1 "discarded whole, and it has a common definition" \
  $(ev r5b --unit=$AM --unit=$AC)
asm c16f $'\t.text\n\t.globl g\n\t.type g, @function\ng:\n\tret\n\t.size g, 1\n\t.comm x,16,16'
unit amc $'\t.text\n\t.type main, @function\n\t.globl main\nvcc_main_anchor:\nmain:\n\tcall g\n\tmovq x(%rip), %rax\n\tret\n\t.size main, .-main\n\t.comm x,4,4'
AMC=amc+main=x/g+common=x/4/4@amc.s
lnk r5c --gc-sections start.o amc.o c16f.o
if awk '/^Discarded input sections/,/^Memory Configuration/' r5c.map | grep -A1 'COMMON' | has 'amc.o'; then
  pass "5. our merged request's zero-size COMMON row is in the discarded list"
else fail "5. no discarded COMMON row of amc.o: $(awk '/^Discarded input sections/,/^Memory Configuration/' r5c.map | grep -A1 COMMON | head -4)"; fi
ck "5. with a merged, discarded zero-size COMMON row, and a live foreign .text: accepted" 0 "accepted" $(ev r5c --unit=$AMC --foreign=g:0)

# --- 6. Visibility.
asm hwk $'\t.data\n\t.weak x\n\t.hidden x\n\t.type x, @object\n\t.size x, 4\nx:\n\t.long 9'
asm hs8 $'\t.data\n\t.globl x\n\t.hidden x\n\t.type x, @object\n\t.size x, 8\nx:\n\t.quad 5'
asm href $'\t.text\n\t.globl hr\n\t.type hr, @function\n\t.hidden x\nhr:\n\tmovl x(%rip), %eax\n\tret\n\t.size hr, .-hr'
for f in hwk hs8 href; do
  lnk r6 start.o mainx.o a.o $f.o
  ck "6. a hidden foreign $f beside our default common: refused (visibility)" 1 "visib" $(ev r6 --unit=$A)
done
lnk r6h start.o mainx.o ah.o
ck "6. a hidden common of ours: accepted" 0 "accepted" $(ev r6h --unit=ah+common=x/4/4+hidden=x@ah.s)
# A default common the image localises (a version script's local: rule
# in a dynamically linked executable under --export-dynamic).
printf '{ local: x; };\n' > loc.ver
gcc -no-pie -Wl,--export-dynamic -Wl,--version-script=loc.ver -Wl,-z,now -Wl,--emit-relocs -Wl,-Map=r6l.map \
  hmain.o a.o -o r6l 2> r6l.log
readelf -sW r6l | awk '$8 == "x"' | has LOCAL && pass "6. the version script makes our default x local" || fail "6. x is not local in r6l"
ck "6. a default common the image localises: refused (defaultLocalized)" 1 "by a local symbol only" $(ev r6l --unit=$A)

# --- 7. The STT_COMMON input encoding (--elf-stt-common=yes): a foreign
#     request so encoded is read as a common request, accepted. Ours so
#     encoded is not its replay's row: the driver's assembler (gcc -c -x
#     assembler, without the option; `.type x, @common` does not select it)
#     gives STT_OBJECT, so the check fails closed (UnitIdentity).
AS_FLAGS=--elf-stt-common=yes asm cs7 $'\t.comm x,16,16'
readelf -sW cs7.o | awk '$8 == "x"' | has COMMON && pass "7. the foreign input row is STT_COMMON" || fail "7. cs7.o's x is not STT_COMMON"
lnk r7 start.o mainx.o a.o cs7.o
ck "7. a foreign STT_COMMON request: accepted" 0 "commonStorage 16 16" $(ev r7 --unit=$A --print-resolution=x)
AS_FLAGS=--elf-stt-common=yes unit as7 $'\t.comm x,4,4'
lnk r7b start.o mainx.o as7.o c16.o
ck "7. ours assembled with --elf-stt-common=yes, replayed without it: refused (UnitIdentity)" 1 \
  "symbol table is not the replayed object's" $(ev r7b --unit=as7+common=x/4/4@as7.s)

# --- 8. SHN_X86_64_LCOMMON: a foreign .largecomm x,4,4 beside our .comm x,16,16.
asm lc $'\t.largecomm x,4,4'
lnk r8 start.o mainx.o a16.o lc.o
ck "8. a foreign .largecomm beside ours: accepted" 0 "accepted" $(ev r8 --unit=a16+common=x/16/16@a16.s)
ck "8. the witness has the large request" 0 "common 4 4 large" $(ev r8 --unit=a16+common=x/16/16@a16.s --print-witness)
ck "8. the large request removed from the witness side only, after the model: refused (commonContribution)" 1 \
  "the model's contributions are not the link's" $(ev r8 --unit=a16+common=x/16/16@a16.s --drop-large)
cc gl 'int x;' -fcommon -mcmodel=medium -mlarge-data-threshold=1
lnk r8g start.o mainx.o a16.o gl.o
ck "8. gcc -mcmodel=medium -mlarge-data-threshold=1 -fcommon: accepted, a large request" 0 "large" \
  $(ev r8g --unit=a16+common=x/16/16@a16.s --print-witness)
ck "8. gcc's large request removed from the witness side only: refused (commonContribution)" 1 \
  "the model's contributions are not the link's" $(ev r8g --unit=a16+common=x/16/16@a16.s --drop-large)

# --- 9. Archives.
rm -f l9a.a l9b.a l9t.a la.a
ar rcs l9a.a s8.o
lnk r9a start.o mainx.o a.o l9a.a
"$T" $(ev r9a --unit=$A --print-witness) > "$d/ck.out" 2>&1; r=$?
if [ "$r" = 1 ] && grep -qE '^input [0-9]+ [^ ]*l9a\.a\(s8\.o\) ' "$d/ck.out" \
   && grep -qF -- "a foreign regular definition overrides a common of ours" "$d/ck.out"; then
  pass "9. a member pulled by our pending common: in the witness, and refused as a foreign override of our common"
else fail "9. the member pulled by our pending common: exit $r: $(head -c 600 "$d/ck.out")"; fi
asm m9 $'\t.text\n\t.globl h9\n\t.type h9, @function\nh9:\n\tret\n\t.size h9, 1\n\t.comm x,16,16'
cc callh9 'void h9(void); extern int x; int main(void) { h9(); return x; }'
ar rcs l9b.a m9.o
lnk r9b start.o callh9.o a.o l9b.a
ck "9. a member pulled for another name, carrying a common: accepted" 0 "l9b.a(m9.o)" $(ev r9b --unit=$A --print-witness)
lnk r9c start.o mainx.o a.o --whole-archive l9b.a --no-whole-archive
ck "9. a --whole-archive member: accepted" 0 "accepted" $(ev r9c --unit=$A)
ar rcsT l9t.a m9.o
lnk r9d start.o callh9.o a.o l9t.a
ck "9. a thin archive's member: accepted" 0 "accepted" $(ev r9d --unit=$A)
asm s2 $'\t.text\n\t.globl s2f\n\t.type s2f, @function\ns2f:\n\tret\n\t.size s2f, 1'
cc b9 '__attribute__((weak)) int x = 3; void h9(void); int main(void) { h9(); return x; }'
ar rcs la.a m9.o
lnk r9e start.o a.o s2.o la.a b9.o la.a
ck "9. s2.o la.a b9.o la.a, the member pulled at the second listing: accepted" 0 "accepted" $(ev r9e --unit=$A)
ck "9. the established order puts b9.o before the member (P19)" 0 "order a.o b9.o la.a(m9.o)" $(ev r9e --unit=$A --print-order)

# --- 10. Partial links, each followed by a final link.
ld -r a.o -o p1.o && lnk r10a start.o mainx.o p1.o
ck "10. ld -r of our unit alone: accepted" 0 "accepted" $(ev r10a --unit=$A)
ld -r -d a.o -o p2.o && lnk r10b start.o mainx.o p2.o
ck "10. ld -r -d: refused" 1 "cannot be shown to be its object" $(ev r10b --unit=$A)
ld -r a.o s8.o -o p3.o 2> p3.log && lnk r10c start.o mainx.o p3.o
ck "10. ld -r with a foreign strong x: refused" 1 "cannot be shown to be its object" $(ev r10c --unit=$A)
asm foo $'\t.section .foo,"a"\n\t.byte 1'
ld -r a.o foo.o -o p4.o && lnk r10d start.o mainx.o p4.o
ck "10. ld -r with a foreign .foo section: refused" 1 "allocated sections are not the replayed object's" $(ev r10d --unit=$A)
ld -r a.o a16.o -o p5.o && lnk r10e start.o mainx.o p5.o
ck "10. ld -r of two units: refused" 1 "cannot be shown to be its object" $(ev r10e --unit=$A --unit=a16+common=x/16/16@a16.s)

# --- 11. Dynamic binding (hosted links with a shared object defining x).
gcc -shared -fPIC -o libx.so -x c - <<< 'int x = 5;' 2>/dev/null
unit amh $'\t.text\n\t.type main, @function\n\t.globl main\nvcc_main_anchor:\nmain:\n\tmovq x(%rip), %rax\n\tret\n\t.size main, .-main\n\t.comm x,4,4'
for pie in -no-pie -pie; do
  gcc $pie -Wl,-z,now -Wl,--emit-relocs -Wl,-Map=r11$pie.map amh.o -L. -lx -Wl,-rpath,"$d" -o r11$pie 2> r11.log
  ck "11. a shared object's x, COPY ($pie): commonCopy" 1 "R_X86_64_COPY" $(ev r11$pie --unit=amh+main=x+common=x/4/4@amh.s)
  ck "11. a shared object's x ($pie): commonDynamic too" 1 "dynamic symbol table" $(ev r11$pie --unit=amh+main=x+common=x/4/4@amh.s)
done
# A dynamic import of x without COPY: a foreign `.quad x` word in a PIE,
# our common unreferenced by code: R_X86_64_64 against the library's x.
asm qx $'\t.data\n\t.globl px\npx:\n\t.quad x'
cc m0 'int main(void) { return 0; }' -fPIE
gcc -pie -Wl,-z,now -Wl,--emit-relocs -Wl,-Map=r11q.map m0.o a.o qx.o -L. -lx -Wl,-rpath,"$d" -o r11q 2> r11q.log
readelf -rW r11q | has 'R_X86_64_64 .* x' && ! readelf -rW r11q | has R_X86_64_COPY \
  && pass "11. the .quad x link has a dynamic R_X86_64_64 against x and no COPY" || fail "11. r11q's relocations"
ck "11. a dynamic import of x without COPY: refused (commonDynamic)" 1 "dynamic symbol table" $(ev r11q --unit=$A)
# A regular winner of ours (a strong x in another unit of ours) exported
# in .dynsym (--export-dynamic); its control, not exported, accepted.
unit ad $'\t.globl x\n\t.type x, @object\n\t.section .data,"aw",@progbits\n\t.balign 4\nx:\n\t.zero 4\n\t.size x, 4'
gcc -no-pie -Wl,-z,now -Wl,--emit-relocs -Wl,-Map=r11r.map hmain.o a.o ad.o -o r11r 2> r11r.log
ck "11. our own regular winner, not exported: accepted" 0 "Resolution.regular" $(ev r11r --unit=$A --unit=ad+data=x/4@ad.s --print-resolution=x)
gcc -no-pie -Wl,--export-dynamic -Wl,-z,now -Wl,--emit-relocs -Wl,-Map=r11e.map hmain.o a.o ad.o -o r11e 2> r11e.log
ck "11. our own regular winner exported in .dynsym: refused (commonDynamic)" 1 "dynamic symbol table" \
  $(ev r11e --unit=$A --unit=ad+data=x/4@ad.s)
ld -shared -z now -Map=r11s.map a.o -o r11s.so
ck "11. a -shared link: commonShared" 1 "shared object (lib) check with our common" --image=r11s.so --map=r11s.map --start= --env-ret=x --unit=$A

# --- 12. Assignments.
printf 'x = 0x500000;\n' > as1.ld
lnk r12a start.o mainx.o a.o as1.ld
ck "12. a script assignment to x: refused (commonAssigned)" 1 "a script assignment of the link sets it" $(ev r12a --unit=$A)
printf 'PROVIDE (x = 0x500000);\n' > as2.ld
lnk r12b start.o mainx.o a.o as2.ld
grep -q '\[!provide\]' r12b.map && pass "12. the PROVIDE is printed [!provide]" || fail "12. no [!provide] row"
ck "12. an inactive [!provide] of x: accepted" 0 "accepted" $(ev r12b --unit=$A)
# The same at a regular winner's address: s8.o's x, where GNU ld places
# it, assigned by a script: refused (commonAssigned).
lnk r12c start.o mainx.o a.o s8.o
xa=$(readelf -sW r12c | awk '$8 == "x" { print "0x" $2 }')
if [ -n "$xa" ]; then
  printf 'x = %s;\n' "$xa" > as3.ld
  if lnk r12d start.o mainx.o a.o s8.o as3.ld && [ "$(readelf -sW r12d | awk '$8 == "x" { print "0x" $2 }')" = "$xa" ]; then
    ck "12. a script assignment of x at the regular winner's address ($xa): refused (commonAssigned)" 1 \
      "a script assignment of the link sets it" $(ev r12d --unit=$A)
  else fail "12. the assignment at the winner's address: $(head -2 r12d.ld.log)"; fi
else fail "12. s8.o's x has no address in r12c"; fi

# --- 13. --sort-common, our x before another allocation in its own
#     COMMON row: axy.o's requests x (16, aligned 16) and y (4), in one
#     map row of 0x14 bytes, y right after x.
unit axy $'\t.comm x,16,16\n\t.comm y,4,4'
lnk r13 --sort-common start.o mainx.o axy.o
ck "13. --sort-common: accepted" 0 "accepted" $(ev r13 --unit=axy+common=x/16/16+common=y/4/4@axy.s)
xy=$(readelf -sW r13 | awk '$8 == "x" || $8 == "y" { print $8, $2, $3 }' | sort | tr '\n' ' ')
# The addresses are subtracted by bash: mawk, the CI container's awk, has
# no strtonum.
read -r _ xa13 xs13 _ ya13 ys13 <<< "$xy"
if grep -q '^ COMMON  *0x[0-9a-f]*  *0x14 axy.o$' r13.map && [[ ${xa13:-} =~ ^[0-9a-f]+$ && ${ya13:-} =~ ^[0-9a-f]+$ ]] \
   && [ "$((16#$ya13 - 16#$xa13)) ${xs13:-} ${ys13:-}" = "16 16 4" ]; then
  pass "13. x and y in axy.o's one COMMON row, y at x + 16"
else fail "13. the layout: $xy $(grep -F ' COMMON ' r13.map | head -2)"; fi

# --- 14. The PIE bias: foreign requests (8192 bytes, alignment 4) and
#     (4 bytes, alignment 8192) beside ours, a hosted PIE. GNU ld raises
#     the containing PT_LOAD's p_align to 0x2000 (P20): accepted. Its
#     twin, that p_align patched to 0x1000: refused (biasAlign), only
#     because of the foreign request's alignment (obligation (a)).
asm c14a $'\t.comm x,8192,4'
asm c14b $'\t.comm x,4,8192'
gcc -pie -fPIE -Wl,-z,now -Wl,--emit-relocs -Wl,-Map=r14.map hmain.o a.o c14a.o c14b.o -o r14 2> r14.log
ck "14. a hosted PIE with crossed foreign requests: accepted, commonStorage 8192 8192" 0 "commonStorage 8192 8192" \
  $(ev r14 --unit=$A --print-resolution=x)
xa=$(readelf -sW r14 | awk '$8 == "x" { print "0x" $2 }')
if [ -n "$xa" ] && readelf -lW r14 | awk '$1 == "LOAD"' | has '0x2000$'; then
  pass "14. a PT_LOAD has p_align 0x2000"; else fail "14. no PT_LOAD with p_align 0x2000"; fi
python3 -I "$src/commons-patch.py" r14 r14p - palign "$xa=0x1000" && cp r14.map r14p.map \
  && ck "14. its twin, p_align 0x1000: refused (biasAlign)" 1 "needs alignment 8192, which does not divide" $(ev r14p --unit=$A) \
  || fail "14. patching p_align"

# --- 15. Duplicate spelling.
lnk r15 start.o mainx.o a.o a.o
ck "15. a.o a.o: refused (commonInputAmbiguous)" 1 "two selected inputs are spelled" $(ev r15 --unit=$A)

# --- 16. --just-symbols.
lnk r16 start.o mainx.o a.o --just-symbols=c16.o
ck "16. --just-symbols with our name: refused (commonInputUnknown)" 1 "no section row in the map" $(ev r16 --unit=$A)

# --- 17. Map grammar: hosted maps (non-PIE, PIE) and a --cref map parse.
for pie in -no-pie -pie; do
  gcc $pie -Wl,-z,now -Wl,--emit-relocs -Wl,-Map=r17$pie.map hmain.o a.o -o r17$pie 2> r17.log
  ck "17. a hosted link ($pie): accepted, needed libc.so.6" 0 "needed [libc.so.6]" $(ev r17$pie --unit=$A --print-witness)
done
# With --as-needed (Ubuntu's gcc passes it by default), GNU ld's map has
# an as-needed table naming the library by its bare SONAME (libc.so.6),
# its file being a LOAD row of the same file name.
for pie in -no-pie -pie; do
  if ! LC_ALL=C gcc $pie -Wl,--as-needed -Wl,-z,now -Wl,--emit-relocs -Wl,-Map=r17n$pie.map hmain.o a.o -o r17n$pie 2> r17n.log; then
    fail "17. the --as-needed link ($pie): $(head -c 300 r17n.log)"; continue
  fi
  # The as-needed table's entries, from its heading to the next blank line
  # after the first entry.
  asn=$(awk '/^As-needed library included to satisfy reference by file \(symbol\)$/ { t = 1; next }
             t && /^$/ { if (seen) exit; next } t { seen = 1; print }' r17n$pie.map)
  # No libc.so.6 in the link's directory: the entry is identified by its LOAD row.
  if printf '%s\n' "$asn" | has -E '^libc\.so\.6 ' && grep -qE '^LOAD .*/libc\.so\.6$' r17n$pie.map && [ ! -e libc.so.6 ]; then
    ck "17. a hosted link with --as-needed ($pie): its bare-SONAME as-needed entry is its LOAD row's file, accepted" 0 "needed [libc.so.6]" $(ev r17n$pie --unit=$A --print-witness)
  else fail "17. the --as-needed link ($pie): its map has no as-needed entry libc.so.6 with a LOAD row of that file name, or the link's directory has a libc.so.6"; fi
done
grep -q 'libgcc_s' r17-no-pie.map && ! readelf -dW r17-no-pie | has libgcc_s \
  && pass "17. the hosted map loads libgcc_s, which DT_NEEDED does not name" || skip "17. this host's hosted map has no libgcc_s LOAD row"
lnk r17c --cref start.o mainx.o a.o
ck "17. a --cref map: accepted" 0 "accepted" $(ev r17c --unit=$A)
printf 'x = x + 0;\n' > as3.ld
lnk r17d start.o mainx.o a.o as3.ld
ck "17. an active [0x...] assignment x = x + 0: commonAssigned" 1 "a script assignment of the link sets it" $(ev r17d --unit=$A)

# --- 18. Forms.
cc st18 'static int x; int *px(void) { return &x; }'
lnk r18a start.o mainx.o a.o st18.o
ck "18. a foreign static int x: filtered out, accepted" 0 "accepted" $(ev r18a --unit=$A)
asm tref $'\t.text\n\t.globl tr\n\t.type tr, @function\n\t.type x, @object\ntr:\n\tmovl x(%rip), %eax\n\tret\n\t.size tr, .-tr'
lnk r18b start.o mainx.o a.o tref.o
ck "18. a typed undefined reference (STT_OBJECT): admitted" 0 "accepted" $(ev r18b --unit=$A)
asm mrg $'\t.section .rodata.x,"aM",@progbits,4\n\t.globl x\n\t.type x, @object\n\t.size x, 4\nx:\n\t.long 1'
if lnk r18c start.o mainx.o a.o mrg.o; then
  ck "18. a regular x in an SHF_MERGE section: refused (commonInputForm)" 1 "does not admit" $(ev r18c --unit=$A)
else fail "18. the SHF_MERGE link: $(head -2 r18c.ld.log)"; fi
lnk r18d start.o mainx.o a.o
if python3 -I "$src/commons-patch.py" r18d r18e x type 5 && cp r18d.map r18e.map; then
  ck "18. a final STT_COMMON row of x: an object's (#1102), accepted" 0 "accepted" $(ev r18e --unit=$A)
else fail "18. patching x's type"; fi
asm tls $'\t.text\n\t.globl tt\n\t.type tt, @function\n\t.type x, @tls_object\ntt:\n\tmovl %fs:x@tpoff, %eax\n\tret\n\t.size tt, .-tt'
if lnk r18f start.o mainx.o a.o tls.o; then
  ck "18. an undefined STT_TLS reference: refused (commonInputForm)" 1 "does not admit" $(ev r18f --unit=$A)
else pass "18. an undefined STT_TLS reference beside our common: GNU ld refuses the link itself ($(head -1 r18f.ld.log | cut -c1-80))"; fi

# --- 19. Discards: a common-only unit is kept and checked under --gc-sections.
lnk r19 --gc-sections start.o mainx.o a.o
ck "19. a common-only unit under --gc-sections: kept and checked" 0 "commonStorage 4 4" $(ev r19 --unit=$A --print-resolution=x)

# --- 20. ABI checks on the common path.
cc get20 'int get(void) { return 1; } double g9(void) { return 0; }'
lnk r20 start.o mainx.o a.o get20.o
ck "20. --foreign=get:1 against the prototype get:0: refused (arity)" 1 "but our units' declarations give get:0" \
  $(ev r20 --unit=$A --foreign=get:1 --proto=get:0)
ck "20. a contract with nine SSE arguments: refused" 1 "more than the" $(ev r20 --unit=$A --foreign=g9:0+9)

# --- 21. A hidden common of ours, localised in the output (a dynamically
#     linked executable under --export-dynamic: GNU ld makes a hidden
#     definition local there).
gcc -no-pie -Wl,--export-dynamic -Wl,-z,now -Wl,--emit-relocs -Wl,-Map=r21.map hmain.o ah.o -o r21 2> r21.log
readelf -sW r21 | awk '$8 == "x"' | has LOCAL && pass "21. the output localises the hidden x" || fail "21. x is not local in the output"
ck "21. unpatched: accepted" 0 "accepted" $(ev r21 --unit=ah+common=x/4/4+hidden=x@ah.s)
if python3 -I "$src/commons-patch.py" r21 r21p x type 5 && cp r21.map r21p.map; then
  ck "21. its final row patched to STT_COMMON: an object's (#1102), accepted" 0 "accepted" $(ev r21p --unit=ah+common=x/4/4+hidden=x@ah.s)
else fail "21. patching x's type"; fi

# --- 24. Unassociated inputs: a group rescan extracts a member for an
#     unrelated helper, under another selector (.text.unlikely).
asm hl $'\t.section .text.unlikely,"ax",@progbits\n\t.globl hlp\n\t.type hlp, @function\nhlp:\n\tret\n\t.size hlp, 1'
cc callhl 'void hlp(void); extern int x; int main(void) { hlp(); return x; }'
rm -f lh.a; ar rcs lh.a hl.o
lnk r24a start.o a.o --start-group lh.a callhl.o --end-group
"$T" $(ev r24a --unit=$A --print-resolution=x) > r24a.out 2>&1; r1=$?
lnk r24b start.o a.o hl.o callhl.o
"$T" $(ev r24b --unit=$A --print-resolution=x) > r24b.out 2>&1; r2=$?
if [ $r1 = 0 ] && [ $r2 = 0 ] && grep -q 'lh.a(hl.o)' r24a.map && cmp -s <(grep resolution r24a.out) <(grep resolution r24b.out); then
  pass "24. a member extracted for an unrelated helper: accepted, the same resolution as with the helper direct"
else fail "24. $r1 $r2: $(head -c 300 r24a.out) | $(head -c 300 r24b.out)"; fi

# --- 25. A sorted map (P21): --sort-section=alignment refused, without it accepted.
asm b64 $'\t.text\n\t.balign 64\n\t.globl bf\n\t.type bf, @function\nbf:\n\tret\n\t.size bf, 1\n\t.comm x,16,16'
lnk r25 --sort-section=alignment start.o mainx.o a.o b64.o
ck "25. --sort-section=alignment: refused (commonOrderUnknown)" 1 "the input order cannot be identified" $(ev r25 --unit=$A)
lnk r25u start.o mainx.o a.o b64.o
ck "25. the same link unsorted: accepted" 0 "accepted" $(ev r25u --unit=$A)
"$T" --cli --inject=$A -- --check-image=r25 --link-map=r25.map > ck.out 2>&1; r=$?
[ $r = 1 ] && grep -qF 'the input order cannot be identified' ck.out \
  && pass "25. --sort-section=alignment through lean-cc --check-image: refused" || fail "25. CLI: exit $r $(head -c 300 ck.out)"

# --- 26. An untyped sized winner (P23): a strong .globl x with .size 4 and
#     no .type (STT_NOTYPE) in .data preempts ours; GNU ld writes the final
#     row STT_OBJECT, in both orders: the evidence holds, and the check
#     refuses the foreign override of our common. Its final row
#     patched back to STT_NOTYPE: refused (commonRow).
asm nt4 $'\t.data\n\t.globl x\n\t.size x, 4\nx:\n\t.long 5'
readelf -sW nt4.o | awk '$8 == "x"' | has NOTYPE && pass "26. the winner's input row is STT_NOTYPE" || fail "26. nt4.o's x is not STT_NOTYPE"
for ord in "a.o nt4.o" "nt4.o a.o"; do
  lnk r26 start.o mainx.o $ord
  readelf -sW r26 | awk '$8 == "x"' | has OBJECT && pass "26. ($ord) GNU ld writes the final x STT_OBJECT" || fail "26. ($ord) the final x is not STT_OBJECT"
  ck "26. an untyped sized winner ($ord): its evidence holds, refused as a foreign override of our common" 1 "a foreign regular definition overrides a common of ours" $(ev r26 --unit=$A)
done
if python3 -I "$src/commons-patch.py" r26 r26n x type 0 && cp r26.map r26n.map; then
  ck "26. its final row patched to STT_NOTYPE: refused (commonRow)" 1 "its type is 0" $(ev r26n --unit=$A)
else fail "26. the STT_NOTYPE patch of r26"; fi

# --- 27. The dynamic refusals before map and replay intake (section 6):
#     a -shared link whose map names a missing object, and a COPY link
#     whose unit's replay cannot be assembled, each still report the
#     dynamic refusal, not commonInputUnknown or commonUnitInput.
sed 's#\ba\.o\b#missing27.o#g' r11s.map > r27s.map
grep -q 'missing27\.o' r27s.map && pass "27. the -shared link's map names a missing object" || fail "27. r27s.map does not name missing27.o"
ck "27. a -shared link, its map naming a missing object: commonShared" 1 "shared object (lib) check with our common" \
  --image=r11s.so --map=r27s.map --start= --env-ret=x --unit=$A
printf '\tnot an instruction\n' > bad27.s
cp r11-no-pie r27c && cp r11-no-pie.map r27c.map
ck "27. a COPY link whose replay cannot be assembled: commonCopy" 1 "R_X86_64_COPY" $(ev r27c --unit=amh+main=x+common=x/4/4@bad27.s)

# --- Another link's genuine map: the allocation's address differs.
lnk r26 start.o mainx.o a.o c16.o
lnk r26o -Tbss=0x700000 start.o mainx.o a.o c16.o
ck "a genuine map of another link of the same inputs: refused (commonAllocation)" 1 "its allocation is not witnessed" \
  --image=r26 --map=r26o.map --unit=$A

# --- The CLI and driver-boundary cases (CheckImage.runWith).
lnk rc start.o mainx.o a.o
cli() { local label=$1 want=$2 pat=$3; shift 3
  "$T" --cli "$@" > "$d/ck.out" 2>&1; local r=$?
  if [ "$r" = "$want" ] && { [ -z "$pat" ] || grep -qF -- "$pat" "$d/ck.out"; }; then pass "$label"
  else fail "$label: exit $r (want $want, '$pat'): $(head -c 600 "$d/ck.out")"; fi; }
cli "CLI: --unit=commonUnit with the link's map: commonRegistered" 1 "includes the registered unit commonUnit" \
  -- --check-image=rc --unit=commonUnit --link-map=rc.map
cli "CLI: --unit=commonUnit without --link-map: commonRegistered" 1 "includes the registered unit commonUnit" \
  -- --check-image=rc --unit=commonUnit
cli "CLI: a registered unit beside a replayed unit with a common: commonRegistered (22)" 1 "includes the registered unit aux" \
  --inject=$A -- --check-image=rc --unit=aux --link-map=rc.map
cli "CLI: injected units with the map: accepted" 0 "" --inject=$A -- --check-image=rc --link-map=rc.map
cli "CLI: injected units without --link-map: commonNoMap" 1 "has no link map (--link-map)" --inject=$A -- --check-image=rc
# The loader (--loader=, MUSL-SH-3) reaches the commons route: a PIE
# naming musl's interpreter with our common passes under --loader=musl
# and is refused under the default.
if cc mainxp 'extern int x; int main(void) { return x; }' -fPIE > rmusl.ld.log 2>&1 \
    && ld -pie -z now -z relro --emit-relocs -Map=rmusl.map --dynamic-linker=/lib/ld-musl-x86_64.so.1 start.o mainxp.o a.o -o rmusl >> rmusl.ld.log 2>&1; then
  cli "CLI: a musl-interpreter PIE with our common, --loader=musl: accepted" 0 "" --inject=$A -- --check-image=rmusl --link-map=rmusl.map --loader=musl
  cli "CLI: a musl-interpreter PIE with our common, the default loader: refused" 1 "the program interpreter is not /lib64/ld-linux-x86-64.so.2" \
    --inject=$A -- --check-image=rmusl --link-map=rmusl.map
else fail "CLI: build the musl-interpreter PIE with our common: $(head -c 400 rmusl.ld.log)"; fi
ck "the tool's no-map entry: commonNoMap" 1 "has no link map (--link-map)" --image=rc --no-map --unit=$A
# --link-dir: run from another directory, the map's relative paths read against it.
( cd elsewhere && "$T" --cli --inject=a+common=x/4/4@../a.s -- --check-image=../rc --link-map=../rc.map --link-dir="$d" ) > ck.out 2>&1
[ $? = 0 ] && pass "CLI: --link-dir from another directory: accepted" || fail "CLI --link-dir: $(head -c 400 ck.out)"
( cd elsewhere && "$T" --cli --inject=a+common=x/4/4@../a.s -- --check-image=../rc --link-map=../rc.map ) > ck.out 2>&1; r=$?
[ $r = 1 ] && grep -qF 'link with our commons: start.o: cannot be read' ck.out \
  && pass "CLI: without --link-dir from another directory: commonInputUnknown" || fail "CLI no --link-dir: exit $r $(head -c 400 ck.out)"
( cd elsewhere && "$T" --image=../rc --map=../rc.map --link-dir="$d" --unit=a+common=x/4/4@../a.s ) > ck.out 2>&1
[ $? = 0 ] && pass "the tool's --link-dir from another directory: accepted" || fail "tool --link-dir: $(head -c 400 ck.out)"

# --- The freestanding start-call plumbing (section 5.7): the driver's
#     startup, our main reading our common; the accepted pair's check.
lnk rs vstart.o am.o
ck "the start-call check on postLink's accepted image and model" 0 "start-call ok" $(ev rs --unit=$AM --start-call)
# The startup's call redirected (--wrap=main, a foreign __wrap_main):
# the image is accepted, the start-call check refuses, exit 1.
asm wm $'\t.text\n\t.globl __wrap_main\n\t.type __wrap_main, @function\n__wrap_main:\n\tjmp __real_main\n\t.size __wrap_main, .-__wrap_main'
if lnk rsw --wrap=main vstart.o am.o wm.o; then
  ck "the start-call check, the startup's call redirected by --wrap=main: refused" 1 "start-call refused: the startup code calls" \
    $(ev rsw --unit=$AM --start-call)
else fail "the --wrap=main link: $(head -2 rsw.ld.log)"; fi

# --- Links outside the check's scope (settled items 22 and 23): lean-cc's
#     own links with lazy binding and with -static (against a stub C
#     library, fakelibc/libc.a, whose __libc_start_main calls main: the
#     host has no static glibc). A recorded unit that replays is noted (a
#     unit with a common would be refused: DriverTests'
#     CommonDriver.unchecked_common, since none can be made until PR 4).
#     One whose replay fails is judged by the object carrying its record:
#     a common row there refuses (commonUnchecked); none, the note; no
#     object (its note in assembly the link assembles), refused.
LCC="$root/.lake/build/bin/lean-cc"
mkdir -p drv/fakelibc
printf '\t.text\n\t.globl __libc_start_main\n__libc_start_main:\n\tcall *%%rdi\n\tmovl %%eax, %%edi\n\tmovl $231, %%eax\n\tsyscall\n\thlt\n\t.section .note.GNU-stack,"",@progbits\n' > drv/stub.s
as drv/stub.s -o drv/stub.o && ar rcs drv/fakelibc/libc.a drv/stub.o || fail "the stub C library"
printf 'int main(void) { return 3; }\n' > drv/u.c
printf 'int f(void) { return 5; }\n' > drv/f.c
"$LCC" -c drv/u.c -o drv/u.o && "$LCC" -S drv/u.c -o drv/u.s && "$LCC" -c drv/f.c -o drv/f.o || fail "lean-cc -c, -S"
# A hand-assembled object with `.comm x,4,4` carrying a copy of f.o's note.
objcopy --dump-section .note.vcc.unit=drv/f-note.bin drv/f.o drv/f-dump.o \
  && printf '\t.comm x,4,4\n\t.section .note.vcc.unit,"",@note\n\t.balign 4\n\t.incbin "%s"\n\t.section .note.GNU-stack,"",@progbits\n' "$d/drv/f-note.bin" > drv/fc.s \
  && as drv/fc.s -o drv/fc.o || fail "the common object with a copied note"
# unck LABEL WANT(note|refused) LINK-INPUTS: each link shape.
unck() {
  local label=$1 want=$2; shift 2
  for shape in "-Wl,-z,lazy" "-static -Ldrv/fakelibc"; do
    rm -f drv/app; "$LCC" $shape "$@" -o "${UO:-drv/app}" > drv/app.out 2>&1; local r=$?
    if [ "$want" = note ]; then
      if [ $r = 0 ] && grep -qF 'the linked-image check was not run' drv/app.out && ! grep -qF commonUnchecked drv/app.out; then
        pass "unchecked scope ($shape): $label: noted only"
      else fail "unchecked scope ($shape): $label: exit $r $(head -c 300 drv/app.out)"; fi
    else
      if [ $r = 1 ] && grep -qF "$want" drv/app.out && ! grep -qF 'was not run' drv/app.out && [ ! -e drv/app ]; then
        pass "unchecked scope ($shape): $label: refused (commonUnchecked), no output left"
      else fail "unchecked scope ($shape): $label: exit $r $(head -c 300 drv/app.out)"; fi
    fi
  done
}
unck "recorded units that replay, with no common" note drv/u.o drv/f.o
printf 'int main(void) { return 4; }\n' > drv/u.c
printf 'int f(void) { return 6; }\n' > drv/f.c
unck "a stale record (its replay fails), its object with no common row" note drv/u.o drv/f.o
unck "a stale record carried by an object with a common row" "an object carrying its record has a common symbol" drv/u.o drv/fc.o
unck "a stale record whose note is in assembly this link assembles (no object)" "its record is in assembly this link assembles" drv/u.s drv/f.o
# An object with the record and no symbol table (objcopy --strip-all
# keeps the note): its table cannot be read, refused (P2-6).
objcopy --strip-all drv/f.o drv/fs.o || fail "objcopy --strip-all"
if readelf -S drv/fs.o | has -F .note.vcc.unit && ! readelf -S drv/fs.o | has -F .symtab; then
  unck "a stale record carried by an object with no symbol table" "the symbol table of an object carrying its record cannot be read" drv/u.o drv/fs.o
else fail "objcopy --strip-all did not keep the note and drop .symtab"; fi
# The records judged are the inputs' (settled item 25 of #1068, P2-4),
# not the output's: a link to /dev/null, and one whose script discards
# the notes, with the stale record in an object with a common row.
UO=/dev/null unck "a link to /dev/null, a stale record carried by an object with a common row" "an object carrying its record has a common symbol" drv/u.o drv/fc.o
UO=/dev/null unck "a link to /dev/null, a stale record, its object with no common row" note drv/u.o drv/f.o
printf 'SECTIONS { /DISCARD/ : { *(.note.vcc.unit) } } INSERT AFTER .text;\n' > drv/drop-notes.ld
unck "a script that discards the notes, a stale record carried by an object with a common row" "an object carrying its record has a common symbol" drv/u.o drv/fc.o -Wl,-T,drv/drop-notes.ld
# Only the occurrences the link included are judged (P2-5): fc.o, with
# f's record and a common, in an archive the link takes nothing from,
# beside the stale, common-free f.o, is not; taken (nx.o needs x), it is.
rm -f drv/libfc.a; ar rcs drv/libfc.a drv/fc.o || fail "ar libfc.a"
printf 'extern int x;\nint g(void) { return x; }\n' > drv/nx.c && gcc -c drv/nx.c -o drv/nx.o || fail "gcc nx.c"
unck "a stale f.o, and fc.o (its record, a common) in an archive the link takes nothing from" note drv/u.o drv/f.o drv/libfc.a
unck "fc.o (a stale record, a common) taken from an archive" "an object carrying its record has a common symbol" drv/u.o drv/nx.o drv/libfc.a
# A thin archive's member, which GNU ld spells by its path (P17; #1115's
# seventh review, P2-1): taken, refused, to a file and to /dev/null; not
# taken, the note.
rm -f drv/thinfc.a; ar rcT drv/thinfc.a drv/fc.o || fail "ar rcT thinfc.a"
unck "fc.o (a stale record, a common) taken from a thin archive" "an object carrying its record has a common symbol" drv/u.o drv/f.o drv/nx.o drv/thinfc.a
UO=/dev/null unck "a link to /dev/null, fc.o taken from a thin archive" "an object carrying its record has a common symbol" drv/u.o drv/f.o drv/nx.o drv/thinfc.a
unck "a stale f.o, and fc.o in a thin archive the link takes nothing from" note drv/u.o drv/f.o drv/thinfc.a
UO=/dev/null unck "a link to /dev/null, a stale f.o, and fc.o in a thin archive the link takes nothing from" note drv/u.o drv/f.o drv/thinfc.a
# A member without records the link takes does not mark the archive's
# others (P2-2): libmix.a = {h.o, taken for helper; fc.o, not taken},
# beside the stale f.o, the note, as on main; fc.o taken too, refused.
printf 'int helper(void) { return 1; }\n' > drv/h.c && gcc -c drv/h.c -o drv/h.o || fail "gcc h.c"
printf 'int helper(void);\nint k(void) { return helper(); }\n' > drv/nh.c && gcc -c drv/nh.c -o drv/nh.o || fail "gcc nh.c"
rm -f drv/libmix.a; ar rcs drv/libmix.a drv/h.o drv/fc.o || fail "ar libmix.a"
unck "a stale f.o, and libmix.a's recordless h.o taken, its fc.o (a common) not" note drv/u.o drv/f.o drv/nh.o drv/libmix.a
unck "libmix.a's h.o and fc.o (a stale record, a common) both taken" "an object carrying its record has a common symbol" drv/u.o drv/f.o drv/nh.o drv/nx.o drv/libmix.a
# Without a map the driver can read (-Map=-: on standard output), every
# member counts as possibly included, and the refusal says why.
unck "-Map=-, a stale f.o, and fc.o in an archive the link takes nothing from" "so every archive member carrying its record counts as possibly included" drv/u.o drv/f.o drv/libfc.a -Wl,-Map=-
# The user's -Map is the map ld writes for the link (the driver's private
# one, copied): the same bytes as the host gcc's link with that -Map.
for shape in "-Wl,-z,lazy" "-static -Ldrv/fakelibc"; do
  rm -f drv/user.map drv/ref.map
  if "$LCC" -v $shape drv/u.o drv/f.o drv/libfc.a -Wl,-Map=drv/user.map -o drv/app > drv/app.out 2>&1; then
    cmd=$(grep -F -- '-Map=' drv/app.out | grep -F '"-Xlinker"' | head -1 | sed -e 's/ "-Xlinker" "-Map=[^"]*"//' -e 's/"-Wl,-Map=drv\/user.map"/"-Wl,-Map=drv\/ref.map"/')
    if [ -n "$cmd" ] && eval "$cmd" > /dev/null 2>&1 && cmp -s drv/user.map drv/ref.map; then
      pass "unchecked scope ($shape): the user's -Map, with the driver's private map, is the host link's map"
    else fail "unchecked scope ($shape): the user's -Map: [$cmd] $(cmp drv/user.map drv/ref.map 2>&1 | head -c 200)"; fi
  else fail "unchecked scope ($shape): the link with -Map: $(head -c 300 drv/app.out)"; fi
done

# A user's -Map naming a directory (settled item 25 (e)): ld names the
# map after the output there, so the driver adds no private map and
# every archive member counts as possibly included; the verdict is no
# weaker than without -Map, and the map is the host link's.
mkdir -p drv/mapdir
unck "-Map=DIR, a stale f.o, and fc.o in an archive the link takes nothing from" "so every archive member carrying its record counts as possibly included" drv/u.o drv/f.o drv/libfc.a -Wl,-Map=drv/mapdir
unck "-Map=DIR, a stale record carried by an object with a common row" "an object carrying its record has a common symbol" drv/u.o drv/fc.o -Wl,-Map=drv/mapdir
unck "-Map=DIR, fc.o (a stale record, a common) taken from an archive" "an object carrying its record has a common symbol" drv/u.o drv/nx.o drv/libfc.a -Wl,-Map=drv/mapdir
unck "-Map=DIR, a stale record, its object with no common row" note drv/u.o drv/f.o -Wl,-Map=drv/mapdir
for shape in "-Wl,-z,lazy" "-static -Ldrv/fakelibc"; do
  rm -f drv/mapdir/app.map drv/dir-user.map
  "$LCC" -v $shape drv/u.o drv/f.o drv/libfc.a -Wl,-Map=drv/mapdir -o drv/app > drv/app.out 2>&1
  cmd=$(grep -F -- '"-Wl,-Map=drv/mapdir"' drv/app.out | grep -F '"gcc"' | head -1)
  if [ -f drv/mapdir/app.map ] && [ -n "$cmd" ] && ! printf '%s' "$cmd" | has -F '"-Xlinker" "-Map='; then
    mv drv/mapdir/app.map drv/dir-user.map
    if eval "$cmd" > /dev/null 2>&1 && cmp -s drv/dir-user.map drv/mapdir/app.map; then
      pass "unchecked scope ($shape): -Map=DIR: no private map, and the map ld writes there is the host link's"
    else fail "unchecked scope ($shape): -Map=DIR: [$cmd] $(cmp drv/dir-user.map drv/mapdir/app.map 2>&1 | head -c 200)"; fi
  else fail "unchecked scope ($shape): -Map=DIR: no map in the directory, or a private map: [$cmd] $(ls drv/mapdir)"; fi
done

trailer
[ "$nfail" -eq 0 ]
