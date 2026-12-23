#!/usr/bin/env bash
# Symbol visibility end to end (issue #245; docs/design/LINKING.md,
# *Symbol visibility*): -fvisibility=hidden and visibility("default")
# (Lean's LEAN_EXPORT) through the verified backend, the ELF visibility
# of every global symbol of lean-cc's objects compared with gcc's (a
# differential), checked links of hidden code with a foreign object that
# calls it, the visibility the image check compares, the replay from the
# unit records, and the refusals (protected, internal, a hidden
# reference no unit defines). Run by tests/run.sh --only visibility.
set -uo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
cc="$root/.lake/build/bin/lean-cc"
src="$root/tests/visibility"
out="$root/tests/out/visibility"
rm -rf "$out"; mkdir -p "$out"
nfail=0
# The completion trailer tests/run.sh checks (#773): each result line adds
# a byte to this file (from a subshell too), and the last line printed is
# "visibility: N results", N the number of result lines (each one line: a
# message's newlines become spaces).
results="$out/.results.count"; : > "$results" || { echo "FAIL visibility: cannot create $results"; exit 2; }
# tally: one byte for a result; a counter that cannot be written is a
# failure, reported (the trailer then disagrees with the result lines).
tally() { printf . >> "$results" || { nfail=$((nfail+1)); echo "FAIL visibility: the result counter $results cannot be written"; }; }
pass() { tally; printf 'PASS visibility: %s\n' "${1//$'\n'/ }"; }
fail() { tally; printf 'FAIL visibility: %s\n' "${1//$'\n'/ }"; nfail=$((nfail + 1)); }
skip() { tally; printf 'SKIP visibility: %s\n' "${1//$'\n'/ }"; }
has() { local r; grep -q "$@"; r=$?; cat > /dev/null; return $r; }
# The ELF type of a file (EXEC or DYN), empty if readelf fails.
etype() { local h; h=$(LC_ALL=C readelf -hW "$1" 2>/dev/null) || return 0; printf '%s\n' "$h" | awk '$1 == "Type:" { print $2 }'; }
# The global symbols of an object or image: "name binding visibility
# DEF|UND", sorted (readelf in the C locale: its output is parsed).
globals() {
  LC_ALL=C readelf -sW "$1" > "$out/syms.txt" || return 1
  awk '$5 == "GLOBAL" || $5 == "WEAK" { print $8, $5, $6, ($7 == "UND" ? "UND" : "DEF") }' "$out/syms.txt" | sort
}
# The exit status of running $1 (stdout ignored).
runrc() { "$1" > /dev/null; echo $?; }

gcc -O0 -c "$src/foreign.c" -o "$out/foreign.o" && gcc -O0 -c "$src/hider.c" -o "$out/hider.o" \
  || fail "compile the foreign objects"

# --- The reference: gcc throughout, -fvisibility=hidden.
gcc -O0 -fvisibility=hidden "$src/api.c" "$src/lib.c" "$src/foreign.c" -o "$out/gcc-ref" \
  && [ "$(runrc "$out/gcc-ref")" = 23 ] && pass "gcc -fvisibility=hidden reference exits 23" || fail "gcc reference"
# The host's default link kind (the CI's gcc links PIEs by default):
# GNU ld makes a called hidden definition local in a PIE, which the
# check reads as a localised definition and compares at its address
# (Elf.File.rawSymbols; #245): the positive links below ask for -no-pie
# where they check GLOBAL HIDDEN, and the default kind is checked too.
if LC_ALL=C readelf -hW "$out/gcc-ref" > "$out/ref.h"; then
  grep -qE 'Type:[[:space:]]+DYN' "$out/ref.h"; rc=$?
  if [ "$rc" = 0 ]; then pie_default=1; elif [ "$rc" = 1 ]; then pie_default=0
  else fail "grep of the gcc reference's header failed ($rc)"; pie_default=0; fi
else fail "readelf of the gcc reference"; pie_default=0; fi

# --- The differential: the binding and visibility of every global
#     symbol, defined or not, of lean-cc's object and gcc's, with and
#     without -fvisibility=hidden.
for vis in -fvisibility=hidden -fvisibility=default ""; do
  for f in api lib hidmain hobj hexp hexpd hinstr undef-hidden mixa mixb piehid; do
    gcc -O0 $vis -c "$src/$f.c" -o "$out/gcc-$f.o" && "$cc" $vis -c "$src/$f.c" -o "$out/lean-$f.o" \
      || { fail "$f.c ${vis:-(no flag)}: compile"; continue; }
    rm -f "$out/gcc-$f.g" "$out/lean-$f.g"
    if ! { globals "$out/gcc-$f.o" > "$out/gcc-$f.g" && globals "$out/lean-$f.o" > "$out/lean-$f.g" && [ -s "$out/gcc-$f.g" ]; }; then
      fail "$f.c ${vis:-(no flag)}: reading the symbol tables"
    elif cmp -s "$out/gcc-$f.g" "$out/lean-$f.g"; then
      pass "$f.c ${vis:-(no flag)}: every global symbol has gcc's binding and visibility"
    else fail "$f.c ${vis:-(no flag)}: symbol tables differ: $(diff "$out/gcc-$f.g" "$out/lean-$f.g" | head -4 | tr '\n' ' ')"; fi
  done
done
if "$cc" -fvisibility=hidden -c "$src/api.c" -o "$out/api.o" && globals "$out/api.o" > "$out/api.g"; then
  has -x "api GLOBAL DEFAULT DEF" < "$out/api.g" && has -x "helper GLOBAL DEFAULT UND" < "$out/api.g" \
    && has -x "main GLOBAL HIDDEN DEF" < "$out/api.g" && has -x "foreign_call GLOBAL DEFAULT UND" < "$out/api.g" \
    && pass "api.c: LEAN_EXPORT stays default, the flag's definitions are hidden, plain declarations are default" \
    || fail "api.c: the expected visibilities"
else fail "api.c: compile"; fi
if "$cc" -c "$src/undef-hidden.c" -o "$out/uhc.o" && globals "$out/uhc.o" > "$out/uhc.g"; then
  has -x "foreign_call GLOBAL HIDDEN UND" < "$out/uhc.g" \
    && pass "undef-hidden.c: a hidden function declaration the code calls is hidden and undefined" \
    || fail "undef-hidden.c: $(tr '\n' ' ' < "$out/uhc.g")"
else fail "undef-hidden.c: compile"; fi
# Explicit attributes on external definitions: hidden ones stay hidden
# and a default one default, whatever the flag; the flag decides only
# the unannotated ones (the differential above compares every symbol
# with gcc's; these name the expected visibilities).
for vis in -fvisibility=hidden ""; do
  if [ -n "$vis" ]; then pv=HIDDEN; else pv=DEFAULT; fi
  if "$cc" $vis -c "$src/hexp.c" -o "$out/hexp.o" && globals "$out/hexp.o" > "$out/hexp.g"; then
    printf '%s\n' "hfun GLOBAL HIDDEN DEF" "hvar GLOBAL HIDDEN DEF" "main GLOBAL $pv DEF" "pvar GLOBAL $pv DEF" > "$out/hexp.want"
    cmp -s "$out/hexp.want" "$out/hexp.g" \
      && pass "hexp.c ${vis:-(no flag)}: hidden attributes on a function and an object, the flag on the rest" \
      || fail "hexp.c ${vis:-(no flag)}: $(tr '\n' ' ' < "$out/hexp.g")"
  else fail "hexp.c ${vis:-(no flag)}: compile"; fi
  if "$cc" $vis -c "$src/hexpd.c" -o "$out/hexpd.o" && globals "$out/hexpd.o" > "$out/hexpd.g"; then
    printf '%s\n' "dvar GLOBAL DEFAULT DEF" "main GLOBAL $pv DEF" "pvar GLOBAL $pv DEF" > "$out/hexpd.want"
    cmp -s "$out/hexpd.want" "$out/hexpd.g" \
      && pass "hexpd.c ${vis:-(no flag)}: a default attribute on an object, the flag on the rest" \
      || fail "hexpd.c ${vis:-(no flag)}: $(tr '\n' ' ' < "$out/hexpd.g")"
  else fail "hexpd.c ${vis:-(no flag)}: compile"; fi
done
# Hidden declarations whose every use is discarded: no hidden undefined
# symbol (gcc emits none at all), so the object links with gcc; the
# lean-cc link refuses it (C.Linked.WF.visDef counts the source's use, a
# restriction).
if "$cc" -fvisibility=hidden -c "$src/discard.c" -o "$out/discard.o" && globals "$out/discard.o" > "$out/discard.g"; then
  grep -q "HIDDEN UND" "$out/discard.g"; rc=$?
  if [ "$rc" = 1 ]; then pass "discard.c: no hidden undefined symbol for a discarded address"
  elif [ "$rc" = 0 ]; then fail "discard.c: a hidden undefined symbol: $(tr '\n' ' ' < "$out/discard.g")"
  else fail "discard.c: grep failed ($rc)"; fi
  # No relocation of the object refers to x or y.
  if LC_ALL=C readelf -rW "$out/discard.o" > "$out/discard.r"; then
    if ! awk '$5 == "x" || $5 == "y" || $5 ~ /^(x|y)[+-]/' "$out/discard.r" > "$out/discard.rx"; then fail "discard.c: awk of the relocations"
    else [ ! -s "$out/discard.rx" ] && pass "discard.c: no relocation refers to x or y"       || fail "discard.c: relocations to x or y: $(head -2 "$out/discard.rx" | tr '\n' ' ')"; fi
  else fail "discard.c: readelf -r"; fi
  # A toolchain probe, not a C program (x and y are defined nowhere):
  # GNU ld accepts the default undefined symbols.
  gcc -no-pie "$out/discard.o" -o "$out/discard" 2>"$out/discard.err" && [ "$(runrc "$out/discard")" = 0 ] \
    && pass "discard.c: GNU ld links lean-cc's object with x and y defined nowhere" || fail "discard.c: gcc link: $(head -2 "$out/discard.err")"
else fail "discard.c: compile"; fi
# gcc's reference: no symbol for x or y at all, and none hidden undefined.
if gcc -fvisibility=hidden -c "$src/discard.c" -o "$out/gcc-discard.o" && globals "$out/gcc-discard.o" > "$out/gcc-discard.g"; then
  grep -q -e "^x " -e "^y " -e "HIDDEN UND" "$out/gcc-discard.g"; rc=$?
  if [ "$rc" = 0 ]; then fail "discard.c: gcc gave $(tr '\n' ' ' < "$out/gcc-discard.g")"
  elif [ "$rc" = 1 ]; then pass "discard.c: gcc emits no symbol for x or y, and none hidden undefined"
  else fail "discard.c: grep of gcc's symbols failed ($rc)"; fi
else fail "discard.c: gcc compile"; fi
if "$cc" -no-pie "$src/discard.c" -o "$out/discard2" 2>"$out/discard2.err"; then
  fail "discard.c: the lean-cc link must refuse a hidden declaration used and defined nowhere"
else has "is declared with hidden visibility and referred to, but no C unit compiled here defines it" < "$out/discard2.err" \
  && pass "discard.c: the lean-cc link refuses it (visDef counts the source's use)" || fail "discard2: $(head -3 "$out/discard2.err")"; fi
globals "$out/lean-hinstr.o" | has -x "hx GLOBAL HIDDEN UND" \
  && pass "hinstr.c: a hidden object referred to only by the code is hidden and undefined" \
  || fail "hinstr.c: hx"
"$cc" -fvcc-require-image-check -no-pie "$src/hinstr.c" "$src/hdef.c" -o "$out/hinstr" 2>"$out/hinstr.err" \
  && [ ! -s "$out/hinstr.err" ] && [ "$(runrc "$out/hinstr")" = 7 ] \
  && pass "hinstr.c: linked, checked, with its lean-cc definition (7)" || fail "hinstr: $(head -3 "$out/hinstr.err")"
# Two units, the definition default, the other unit's declaration
# hidden and its only use discarded (round 8): gcc emits no reference and
# its image keeps x default; lean-cc's reference would make it hidden, so
# the checked link is refused (ImageCheck.hiddenByReference). The live
# control: hinstr.c's read of hx, with hdef.c's hidden definition, is
# hidden in both images.
if gcc -O0 -no-pie "$src/dref.c" "$src/ddef.c" -o "$out/gcc-dref" && LC_ALL=C readelf -sW "$out/gcc-dref" > "$out/gcc-dref.s"; then
  awk '$8 == "x" { print $5, $6 }' "$out/gcc-dref.s" > "$out/gcc-dref.x"
  has -x "GLOBAL DEFAULT" < "$out/gcc-dref.x" && pass "dref.c+ddef.c: gcc's image keeps x default (it drops the discarded load)" \
    || fail "dref.c: gcc's x: $(tr '\n' ' ' < "$out/gcc-dref.x")"
else fail "dref.c: gcc link"; fi
if "$cc" -fvcc-require-image-check -no-pie "$src/dref.c" "$src/ddef.c" -o "$out/dref" 2>"$out/dref.err"; then
  fail "dref.c+ddef.c: a definition made hidden only by a reference must be refused"
else has "our units make x hidden only by a hidden declaration's reference" < "$out/dref.err" \
  && pass "dref.c+ddef.c: refused (hiddenByReference)" || fail "dref: $(head -3 "$out/dref.err")"; fi
if gcc -O0 -no-pie "$src/hinstr.c" "$src/hdef.c" -o "$out/gcc-hinstr" && LC_ALL=C readelf -sW "$out/gcc-hinstr" > "$out/gcc-hinstr.s" \
   && LC_ALL=C readelf -sW "$out/hinstr" > "$out/lean-hinstr.s"; then
  awk '$8 == "hx" { print $5, $6 }' "$out/gcc-hinstr.s" > "$out/gcc-hinstr.x"
  awk '$8 == "hx" { print $5, $6 }' "$out/lean-hinstr.s" > "$out/lean-hinstr.x"
  has -x "GLOBAL HIDDEN" < "$out/gcc-hinstr.x" && cmp -s "$out/gcc-hinstr.x" "$out/lean-hinstr.x" \
    && pass "hinstr.c+hdef.c: hx is hidden in gcc's image and in lean-cc's (live control)" \
    || fail "hinstr: gcc $(tr '\n' ' ' < "$out/gcc-hinstr.x"), lean-cc $(tr '\n' ' ' < "$out/lean-hinstr.x")"
else fail "hinstr: gcc link or readelf"; fi
globals "$out/lean-hobj.o" | has -x "hx GLOBAL HIDDEN UND" \
  && pass "hobj.c: a hidden object referred to only by an initialiser's address is hidden and undefined" \
  || fail "hobj.c: hx"
# A hidden reference only in an unused definition of a system header
# (round 9 of PR #469): gcc -O0 keeps the definition and emits x hidden
# and undefined, which would make the linked x hidden; lean-cc prunes it
# (Slice.prune) and so refuses the unit, for a function (pruned-f.c) and
# an object (pruned-g.c), also when main has a use emission discards
# (pruned-d.c, round 10). The control (pruned-k.c): no unused definition,
# main reads x, and lean-cc's object has gcc's hidden undefined x.
for f in pruned-f pruned-g pruned-d pruned-k; do
  if C_INCLUDE_PATH="$src/sys" gcc -O0 -fno-pie -c "$src/$f.c" -o "$out/gcc-$f.o" && globals "$out/gcc-$f.o" > "$out/gcc-$f.g"; then
    has -x "x GLOBAL HIDDEN UND" < "$out/gcc-$f.g" && pass "$f.c: gcc -O0 emits x hidden and undefined" \
      || fail "$f.c: gcc's symbols: $(tr '\n' ' ' < "$out/gcc-$f.g")"
  else fail "$f.c: gcc compile"; fi
  if [ "$f" = pruned-k ]; then
    C_INCLUDE_PATH="$src/sys" "$cc" -c "$src/$f.c" -o "$out/lean-$f.o" 2>"$out/$f.err" && globals "$out/lean-$f.o" > "$out/lean-$f.g" \
      && cmp -s "$out/gcc-$f.g" "$out/lean-$f.g" && pass "$f.c: accepted, every global symbol as gcc's (x hidden and undefined)" \
      || fail "$f.c: $(head -2 "$out/$f.err") $(tr '\n' ' ' < "$out/lean-$f.g" 2>/dev/null)"
  elif C_INCLUDE_PATH="$src/sys" "$cc" -c "$src/$f.c" -o "$out/lean-$f.o" 2>"$out/$f.err"; then
    fail "$f.c: a hidden reference the pruning removes must be refused"
  else has "an unused definition of a system header refers to x" < "$out/$f.err" \
    && pass "$f.c: refused (the pruning would remove the hidden reference)" || fail "$f.c: $(head -2 "$out/$f.err")"; fi
done
# An external reference in an unused system-header definition gcc -O0
# emits (round 11 of PR #469): gcc's PIE calls h through R_X86_64_PLT32
# from the static helper and GNU ld makes h LOCAL DEFAULT. lean-cc prunes
# the helper, so it refuses the unit (Driver.prunedEmittedRef). The cases:
# h declared hidden (pruned-c.c), a plain declaration under
# -fvisibility=hidden (pruned-p.c), h defined hidden in another unit
# (pruned-q.c, hdef-h.c), and a call gcc makes itself under an optimise
# pragma (pruned-u.c: printf_unlocked lowered to puts_unlocked; refused
# for the hidden puts_unlocked first), and, round 12, a static inline
# helper reached from an emitted function (pruned-b.c) or object
# (pruned-o.c, with hdef-h.c), and, round 13, assembly calling h in an
# emitted body: direct (pruned-a.c), in a static inline helper an
# emitted function calls (pruned-ab.c) or an emitted object holds
# (pruned-ao.c), each with hdef-h.c; and, round 14, a body defined
# before its first inline declaration (pruned-l.c, with assembly
# pruned-la.c). The controls, h GLOBAL HIDDEN in both PIEs: the inline
# declaration first (pruned-e.c), a block-scope static of an unused
# static inline function (pruned-s.c), and (pruned-i.c) a static inline
# helper nothing emitted reaches, h GLOBAL HIDDEN in both PIEs.
while IFS='|' read -r f flags extra sym; do
  if C_INCLUDE_PATH="$src/sys" gcc -O0 -fPIE -pie $flags "$src/$f.c" ${extra:+"$src/$extra.c"} -o "$out/gcc-$f" \
     && LC_ALL=C readelf -sW "$out/gcc-$f" > "$out/gcc-$f.s"; then
    awk -v s="$sym" '$8 == s { print $5, $6 }' "$out/gcc-$f.s" > "$out/gcc-$f.x"
    case $f in pruned-i|pruned-e|pruned-s) want="GLOBAL HIDDEN";; *) want="LOCAL DEFAULT";; esac
    has -x "$want" < "$out/gcc-$f.x" && pass "$f.c: gcc's PIE has $sym $want" \
      || fail "$f.c: gcc's $sym: $(tr '\n' ' ' < "$out/gcc-$f.x")"
  else fail "$f.c: gcc link"; fi
  if [ "$f" = pruned-u ]; then
    C_INCLUDE_PATH="$src/sys" gcc -O0 -fPIE -c "$src/$f.c" -o "$out/gcc-$f.o" && LC_ALL=C readelf -rW "$out/gcc-$f.o" > "$out/gcc-$f.r" \
      && awk '$3 == "R_X86_64_PLT32" && $5 == "puts_unlocked" { n++ } END { exit !n }' "$out/gcc-$f.r" \
      && pass "$f.c: gcc calls puts_unlocked through R_X86_64_PLT32" || fail "$f.c: gcc's relocations"
  fi
  if C_INCLUDE_PATH="$src/sys" "$cc" -fvcc-require-image-check -pie $flags "$src/$f.c" ${extra:+"$src/$extra.c"} -o "$out/lean-$f" 2>"$out/$f.err"; then
    if [ "$f" = pruned-i ] || [ "$f" = pruned-e ] || [ "$f" = pruned-s ]; then
      LC_ALL=C readelf -sW "$out/lean-$f" | awk '$8 == "h" { print $5, $6 }' | has -x "GLOBAL HIDDEN" \
        && pass "$f.c: accepted, h GLOBAL HIDDEN as gcc's" || fail "$f.c: lean-cc's h"
    else fail "$f.c: an external reference the pruning removes must be refused"; fi
  elif [ "$f" = pruned-i ] || [ "$f" = pruned-e ] || [ "$f" = pruned-s ]; then fail "$f.c: $(head -2 "$out/$f.err")"
  else
    case $f in pruned-u) msg='the visibility("hidden") of puts_unlocked is outside the verified subset';;
      pruned-a*|pruned-la) msg="that GCC at -O0 emits (dead, a static function that is not inline or one an emitted definition reaches) has assembly";;
      *) msg="an unused definition of a system header that GCC at -O0 emits (a static function that is not inline, or a static object) refers to h";; esac
    has "$msg" < "$out/$f.err" && pass "$f.c: refused" || fail "$f.c: $(head -2 "$out/$f.err")"
  fi
done <<'EOF2'
pruned-c|||h
pruned-p|-fvisibility=hidden||h
pruned-q||hdef-h|h
pruned-u|||puts_unlocked
pruned-b|-fvisibility=hidden||h
pruned-o||hdef-h|h
pruned-a||hdef-h|h
pruned-ab||hdef-h|h
pruned-ao||hdef-h|h
pruned-l||hdef-h|h
pruned-la||hdef-h|h
pruned-e||hdef-h|h
pruned-s||hdef-h|h
pruned-i|-fvisibility=hidden||h
EOF2
# -fkeep-inline-functions makes gcc emit the unused static inline helper
# of pruned-i.c (rounds 12 and 13 of PR #469): gcc's PIE has h LOCAL
# DEFAULT, and lean-cc refuses the flag; -fno-keep-inline-functions
# compiles. -fkeep-static-functions keeps only the static functions that
# are not inline (gcc's PIE keeps h GLOBAL HIDDEN: the inline helper is
# not emitted), which prunedEmittedRef counts already: accepted; at -O2
# it keeps a discarded non-inline helper, pinned below.
if C_INCLUDE_PATH="$src/sys" gcc -O0 -fPIE -pie -fvisibility=hidden -fkeep-inline-functions "$src/pruned-i.c" -o "$out/gcc-pki" \
   && LC_ALL=C readelf -sW "$out/gcc-pki" | awk '$8 == "h" { print $5, $6 }' | has -x "LOCAL DEFAULT"; then
  pass "pruned-i.c -fkeep-inline-functions: gcc's PIE has h LOCAL DEFAULT"
else fail "pruned-i.c -fkeep-inline-functions: gcc"; fi
if C_INCLUDE_PATH="$src/sys" gcc -O0 -fPIE -pie -fvisibility=hidden -fkeep-static-functions "$src/pruned-i.c" -o "$out/gcc-pks" \
   && LC_ALL=C readelf -sW "$out/gcc-pks" | awk '$8 == "h" { print $5, $6 }' | has -x "GLOBAL HIDDEN"; then
  pass "pruned-i.c -fkeep-static-functions: gcc's PIE keeps h GLOBAL HIDDEN (the inline helper is not emitted)"
else fail "pruned-i.c -fkeep-static-functions: gcc"; fi
if C_INCLUDE_PATH="$src/sys" gcc -O2 -fPIE -pie -fkeep-static-functions "$src/pruned-q.c" "$src/hdef-h.c" -o "$out/gcc-pks2" \
   && LC_ALL=C readelf -sW "$out/gcc-pks2" | awk '$8 == "h" { print $5, $6 }' | has -x "LOCAL DEFAULT" \
   && C_INCLUDE_PATH="$src/sys" gcc -O2 -fPIE -pie "$src/pruned-q.c" "$src/hdef-h.c" -o "$out/gcc-pks3" \
   && LC_ALL=C readelf -sW "$out/gcc-pks3" | awk '$8 == "h" { print $5, $6 }' | has -x "GLOBAL HIDDEN"; then
  pass "pruned-q.c+hdef-h.c -O2: gcc keeps the non-inline helper under -fkeep-static-functions (h LOCAL DEFAULT), discards it without (h GLOBAL HIDDEN)"
else fail "pruned-q.c+hdef-h.c -O2 -fkeep-static-functions: gcc"; fi
if C_INCLUDE_PATH="$src/sys" "$cc" -fkeep-inline-functions -c "$src/pruned-i.c" -o "$out/pki.o" 2>"$out/pki.err"; then fail "-fkeep-inline-functions must be refused"
else has "it makes GCC emit unused inline functions, static inline ones included" < "$out/pki.err" \
  && pass "-fkeep-inline-functions: refused" || fail "-fkeep-inline-functions: $(head -2 "$out/pki.err")"; fi
for fl in -fno-keep-inline-functions -fkeep-static-functions -fno-keep-static-functions; do
  C_INCLUDE_PATH="$src/sys" "$cc" -fvisibility=hidden $fl -c "$src/pruned-i.c" -o "$out/pki.o" 2>"$out/pki.err" \
    && pass "$fl: compiles" || fail "$fl: $(head -2 "$out/pki.err")"
done
# An internal function with a library name and a hidden attribute, which
# GCC ignores (round 12 of PR #469): accepted, one tagged fopen LOCAL
# DEFAULT, as gcc's fopen.
printf '%s\n' 'static __attribute__((visibility("hidden"))) int fopen(void) { return 3; }' 'int main(void) { return fopen(); }' > "$out/sfopen.c"
if "$cc" -c "$out/sfopen.c" -o "$out/sfopen.o" 2>"$out/sfopen.err" && LC_ALL=C readelf -sW "$out/sfopen.o" > "$out/sfopen.s" \
   && gcc -w -c "$out/sfopen.c" -o "$out/gcc-sfopen.o" && LC_ALL=C readelf -sW "$out/gcc-sfopen.o" > "$out/gcc-sfopen.s"; then
  # Every fopen entry, tagged (.fopen) or not, in one extraction.
  awk '$8 ~ /(^|\.)fopen$/ { print $8, $5, $6, ($7 == "UND" ? "UND" : "DEF") }' "$out/sfopen.s" > "$out/sfopen.x"
  awk '$8 == "fopen" { print $5, $6, ($7 == "UND" ? "UND" : "DEF") }' "$out/gcc-sfopen.s" > "$out/gcc-sfopen.x"
  [ "$(wc -l < "$out/sfopen.x")" -eq 1 ] && awk '$1 ~ /\.fopen$/ && $2 == "LOCAL" && $3 == "DEFAULT" && $4 == "DEF" { f = 1 } END { exit !f }' "$out/sfopen.x" \
    && [ "$(cat "$out/gcc-sfopen.x")" = "LOCAL DEFAULT DEF" ] \
    && pass "sfopen.c: an internal fopen with an ignored hidden attribute compiles, one tagged fopen LOCAL DEFAULT as gcc's" \
    || fail "sfopen.c: lean-cc $(tr '\n' ' ' < "$out/sfopen.x"), gcc $(tr '\n' ' ' < "$out/gcc-sfopen.x")"
else fail "sfopen.c: $(head -2 "$out/sfopen.err")"; fi
# pruned-u.c without the attribute, under -fvisibility=hidden: refused
# for the pruned helper's reference (printf_unlocked).
sed 's/__attribute__((visibility("hidden"))) //' "$src/pruned-u.c" > "$out/pruned-u2.c"
if C_INCLUDE_PATH="$src/sys" "$cc" -fvisibility=hidden -c "$out/pruned-u2.c" -o "$out/pruned-u2.o" 2>"$out/pruned-u2.err"; then
  fail "pruned-u2.c: must be refused"
else has "that GCC at -O0 emits (a static function that is not inline, or a static object) refers to printf_unlocked" < "$out/pruned-u2.err" \
  && pass "pruned-u2.c: refused (the pruned helper's printf_unlocked)" || fail "pruned-u2.c: $(head -2 "$out/pruned-u2.err")"; fi
# A hidden declaration of memset (round 9 of PR #469): gcc discards the
# written call and lowers the loop to a call of its own, whose undefined
# memset is default; lean-cc refuses the attribute on a name GCC may call
# on its own (ImageCheck.libraryName).
if gcc -c "$src/hid-memset.c" -o "$out/gcc-hm.o" && globals "$out/gcc-hm.o" > "$out/gcc-hm.g"; then
  has -x "memset GLOBAL DEFAULT UND" < "$out/gcc-hm.g" && pass "hid-memset.c: gcc's memset is default and undefined" \
    || fail "hid-memset.c: gcc's symbols: $(tr '\n' ' ' < "$out/gcc-hm.g")"
else fail "hid-memset.c: gcc compile"; fi
if "$cc" -c "$src/hid-memset.c" -o "$out/lean-hm.o" 2>"$out/hm.err"; then
  fail "hid-memset.c: a hidden memset must be refused"
else has 'the visibility("hidden") of memset is outside the verified subset' < "$out/hm.err" \
  && pass "hid-memset.c: refused (a name GCC may call on its own)" || fail "hid-memset.c: $(head -2 "$out/hm.err")"; fi
# The frontend's libc builtins (round 10 of PR #469): a hidden declaration
# of each, called through __builtin_NAME; gcc emits the undefined symbol
# default, so lean-cc refuses the attribute (libraryName).
while IFS='|' read -r name proto call; do
  printf '%s\n' "extern $proto __attribute__((visibility(\"hidden\")));" "long use(const char *p, const char *q) { return (long)$call; }" > "$out/hb-$name.c"
  if gcc -O0 -c "$out/hb-$name.c" -o "$out/gcc-hb.o" 2>"$out/hb.err" && globals "$out/gcc-hb.o" > "$out/gcc-hb.g"; then
    has -x "$name GLOBAL DEFAULT UND" < "$out/gcc-hb.g" && pass "__builtin_$name: gcc's $name is default and undefined" \
      || fail "__builtin_$name: gcc's symbols: $(tr '\n' ' ' < "$out/gcc-hb.g")"
  else fail "__builtin_$name: gcc compile: $(head -1 "$out/hb.err")"; fi
  if "$cc" -c "$out/hb-$name.c" -o "$out/lean-hb.o" 2>"$out/hb.err"; then fail "__builtin_$name: a hidden $name must be refused"
  else has "the visibility(\"hidden\") of $name is outside the verified subset" < "$out/hb.err" \
    && pass "__builtin_$name: refused" || fail "__builtin_$name: $(head -2 "$out/hb.err")"; fi
done <<'EOF2'
index|char *index(const char *, int)|__builtin_index(p, 'a')
memchr|void *memchr(const void *, int, unsigned long)|__builtin_memchr(p, 'a', 2)
rindex|char *rindex(const char *, int)|__builtin_rindex(p, 'a')
strcasecmp|int strcasecmp(const char *, const char *)|__builtin_strcasecmp(p, q)
strdup|char *strdup(const char *)|__builtin_strdup(p)
strncasecmp|int strncasecmp(const char *, const char *, unsigned long)|__builtin_strncasecmp(p, q, 2)
strndup|char *strndup(const char *, unsigned long)|__builtin_strndup(p, 2)
EOF2
# A definition of memset (an assembler name) hidden by the flag: in
# gcc's PIE, wipe.c's loop becomes a PLT32 call to it, and GNU ld makes
# it LOCAL DEFAULT; the image check refuses a hidden memset in any image
# (hiddenCallTarget, ImageTests); lean-cc refuses the compile first.
if gcc -O2 -fPIE -fvisibility=hidden -c "$src/wipe.c" -o "$out/gcc-wipe.o" \
   && gcc -O0 -fPIE -fvisibility=hidden -c "$src/rtfill.c" -o "$out/gcc-rtfill.o" \
   && gcc -pie "$out/gcc-wipe.o" "$out/gcc-rtfill.o" -o "$out/gcc-wr" && LC_ALL=C readelf -sW "$out/gcc-wr" > "$out/gcc-wr.s"; then
  awk '$8 == "memset" { print $5, $6 }' "$out/gcc-wr.s" > "$out/gcc-wr.x"
  has -x "LOCAL DEFAULT" < "$out/gcc-wr.x" && [ "$(runrc "$out/gcc-wr")" = 0 ] \
    && pass "wipe.c+rtfill.c: gcc's PIE calls memset and makes it LOCAL DEFAULT" \
    || fail "wipe.c+rtfill.c: gcc's memset: $(tr '\n' ' ' < "$out/gcc-wr.x")"
else fail "wipe.c+rtfill.c: gcc link"; fi
# lean-cc refuses the compile of rtfill.c already (CUnit.hiddenLibrarySymbol);
# the image check's own refusal is ImageTests' (visibility_checked).
if "$cc" -fvcc-require-image-check -fvisibility=hidden -no-pie "$src/wipe.c" "$src/rtfill.c" -o "$out/wr" 2>"$out/wr.err"; then
  fail "wipe.c+rtfill.c: a hidden memset must be refused"
else has "memset would be hidden (by -fvisibility=hidden or a visibility attribute), which is outside the verified subset" < "$out/wr.err" \
  && pass "wipe.c+rtfill.c: refused (a hidden library name)" || fail "wipe.c+rtfill.c: $(head -3 "$out/wr.err")"; fi
# The checkpoint ruling before round 11 of PR #469: no symbol of ours may
# be hidden under a library or reserved name (ImageCheck.libraryName),
# a definition hidden by -fvisibility=hidden included. Each family: a
# C17 library function, a math variant, a frontend builtin, a POSIX
# name, C17 7.1.3p1's names reserved for every use (a leading __, _ and
# an uppercase letter), and the library's names of _ and a lowercase
# letter (_exit, _setjmp). A default attribute on the definition, or no
# flag, compiles; a name outside them compiles.
for name in fopen floorf index posix_memalign __helper _Helper _exit _setjmp; do
  printf '%s\n' "int $name(void) { return 0; }" "int main(void) { return $name(); }" > "$out/ln-$name.c"
  if "$cc" -fvisibility=hidden -c "$out/ln-$name.c" -o "$out/ln.o" 2>"$out/ln.err"; then
    fail "-fvisibility=hidden: a hidden definition of $name must be refused"
  else has "$name would be hidden (by -fvisibility=hidden or a visibility attribute)" < "$out/ln.err" \
    && pass "-fvisibility=hidden: a definition of $name is refused" || fail "ln-$name.c: $(head -2 "$out/ln.err")"; fi
  "$cc" -c "$out/ln-$name.c" -o "$out/ln.o" 2>"$out/ln.err" \
    && pass "ln-$name.c: compiles without the flag" || fail "ln-$name.c without the flag: $(head -2 "$out/ln.err")"
  printf '%s\n' "__attribute__((visibility(\"default\"))) int $name(void) { return 0; }" "int main(void) { return $name(); }" > "$out/lnd-$name.c"
  "$cc" -fvisibility=hidden -c "$out/lnd-$name.c" -o "$out/ln.o" 2>"$out/ln.err" \
    && pass "lnd-$name.c: a default $name compiles under -fvisibility=hidden" || fail "lnd-$name.c: $(head -2 "$out/ln.err")"
done
# Accepted: names outside the families, the future directions' prefixes
# (C17 7.31: total, string, thrd_go, which GCC does not call), and _ and
# a lowercase letter: _lean_main, a Lean program's entry point under
# -fvisibility=hidden without LEAN_EXPORTING (#243).
for name in lean_total thrd to_x total string thrd_go _lean_main; do
  printf '%s\n' "int $name(void) { return 0; }" "int main(void) { return $name(); }" > "$out/ln-$name.c"
  "$cc" -fvisibility=hidden -c "$out/ln-$name.c" -o "$out/ln.o" 2>"$out/ln.err" \
    && pass "-fvisibility=hidden: a definition of $name compiles" || fail "ln-$name.c: $(head -2 "$out/ln.err")"
done
# A hidden declaration of memcpy and of fopen (an attribute): refused.
for name in memcpy fopen; do
  case $name in memcpy) proto="void *memcpy(void *, const void *, unsigned long)"; call="memcpy(p, p, 1)";;
    *) proto="void *fopen(const char *, const char *)"; call="fopen(\"x\", \"r\")";; esac
  printf '%s\n' "extern $proto __attribute__((visibility(\"hidden\")));" "long use(char *p) { return (long)$call; }" > "$out/hd-$name.c"
  if "$cc" -c "$out/hd-$name.c" -o "$out/hd.o" 2>"$out/hd.err"; then fail "hd-$name.c: a hidden $name must be refused"
  else has "the visibility(\"hidden\") of $name is outside the verified subset" < "$out/hd.err" \
    && pass "hd-$name.c: a hidden declaration of $name is refused" || fail "hd-$name.c: $(head -2 "$out/hd.err")"; fi
done
# A PIC unit calling its own hidden function (round 10 of PR #469):
# gcc's PIE localises inner (its call is R_X86_64_PLT32), lean-cc's calls
# the local alias, so GNU ld keeps lean-cc's inner GLOBAL HIDDEN in a
# PIE linked without --export-dynamic: both are hidden (not in .dynsym),
# and the image check passes lean-cc's PIE; without PIE both keep inner
# GLOBAL HIDDEN (--export-dynamic, as the foreign-static test below
# links, makes it local).
for pl in -fpic -fPIC; do
  if gcc -O0 $pl -fvisibility=hidden -c "$src/picinner.c" -o "$out/gcc-pi.o" \
     && gcc -pie -Wl,-z,now "$out/gcc-pi.o" -o "$out/gcc-pi" && LC_ALL=C readelf -sW "$out/gcc-pi" > "$out/gcc-pi.s" \
     && gcc -no-pie "$out/gcc-pi.o" -o "$out/gcc-pi-np" && LC_ALL=C readelf -sW "$out/gcc-pi-np" > "$out/gcc-pi-np.s"; then
    awk '$8 == "inner" { print $5, $6 }' "$out/gcc-pi.s" > "$out/gcc-pi.x"
    awk '$8 == "inner" { print $5, $6 }' "$out/gcc-pi-np.s" > "$out/gcc-pi-np.x"
    has -x "LOCAL DEFAULT" < "$out/gcc-pi.x" && has -x "GLOBAL HIDDEN" < "$out/gcc-pi-np.x" \
      && pass "picinner.c $pl: gcc's PIE makes inner LOCAL DEFAULT, its non-PIE GLOBAL HIDDEN" \
      || fail "picinner.c $pl: gcc's inner: $(tr '\n' ' ' < "$out/gcc-pi.x") / $(tr '\n' ' ' < "$out/gcc-pi-np.x")"
  else fail "picinner.c $pl: gcc"; fi
  if "$cc" -fvcc-require-image-check $pl -fvisibility=hidden -pie "$src/picinner.c" -o "$out/pi" 2>"$out/pi.err" \
     && [ ! -s "$out/pi.err" ] && [ "$(runrc "$out/pi")" = 23 ] && [ "$(etype "$out/pi")" = DYN ] \
     && LC_ALL=C readelf -sW "$out/pi" > "$out/pi.s"; then
    awk '$8 == "inner" { print $5, $6 }' "$out/pi.s" > "$out/pi.x"
    [ "$(cat "$out/pi.x")" = "GLOBAL HIDDEN" ] && pass "picinner.c $pl -pie: linked, checked, inner GLOBAL HIDDEN (23)" \
      || fail "picinner.c $pl -pie: inner $(tr '\n' ' ' < "$out/pi.x")"
  else fail "picinner.c $pl -pie: $(head -3 "$out/pi.err")"; fi
  if "$cc" -fvcc-require-image-check $pl -fvisibility=hidden -no-pie "$src/picinner.c" -o "$out/pi-np" 2>"$out/pi-np.err" \
     && [ "$(runrc "$out/pi-np")" = 23 ] && LC_ALL=C readelf -sW "$out/pi-np" > "$out/pi-np.s"; then
    awk '$8 == "inner" { print $5, $6 }' "$out/pi-np.s" > "$out/pi-np.x"
    has -x "GLOBAL HIDDEN" < "$out/pi-np.x" && pass "picinner.c $pl -no-pie: linked, checked, inner GLOBAL HIDDEN as gcc's (23)" \
      || fail "picinner.c $pl -no-pie: inner $(tr '\n' ' ' < "$out/pi-np.x")"
  else fail "picinner.c $pl -no-pie: $(head -3 "$out/pi-np.err")"; fi
done
# GCC -O2 lowers a discarded fputs_unlocked of a constant string to
# fwrite_unlocked (or fputc_unlocked for one character), round 10: a
# definition of either hidden by the flag is refused (at its compile,
# CUnit.hiddenLibrarySymbol; the image check's refusal is ImageTests').
for name in fwrite_unlocked fputc_unlocked; do
  printf '%s\n' "int $name(void) { return 0; }" "int main(void) { return $name(); }" > "$out/ul-$name.c"
  if "$cc" -fvcc-require-image-check -fvisibility=hidden -no-pie "$out/ul-$name.c" -o "$out/ul" 2>"$out/ul.err"; then
    fail "$name: a hidden $name must be refused"
  else has "$name would be hidden (by -fvisibility=hidden or a visibility attribute)" < "$out/ul.err" \
    && pass "$name hidden by the flag: refused (a hidden library name)" || fail "$name: $(head -3 "$out/ul.err")"; fi
done
# The internal symbols (tagged in lean-cc's objects): local and default,
# with and without the flag, also with a visibility attribute.
for vis in -fvisibility=hidden ""; do
  "$cc" $vis -c "$src/api.c" -o "$out/loc.o" && "$cc" $vis -c "$src/lib.c" -o "$out/loc2.o" \
    && LC_ALL=C readelf -sW "$out/loc.o" > "$out/loc.txt" && LC_ALL=C readelf -sW "$out/loc2.o" > "$out/loc2.txt" \
    || { fail "api.c, lib.c ${vis:-(no flag)}: the local symbols"; continue; }
  # Each table on its own: api.c's twice, lib.c's twice2.
  { awk '$8 ~ /\.twice$/ { print "twice", $5, $6 }' "$out/loc.txt"; awk '$8 ~ /\.twice2$/ { print "twice2", $5, $6 }' "$out/loc2.txt"; } > "$out/loc.g"
  [ "$(cat "$out/loc.g")" = "$(printf 'twice LOCAL DEFAULT\ntwice2 LOCAL DEFAULT')" ] \
    && pass "api.c, lib.c ${vis:-(no flag)}: the internal twice and twice2 (with a hidden attribute) are LOCAL DEFAULT" \
    || fail "api.c, lib.c ${vis:-(no flag)}: internal symbols: $(tr '\n' ' ' < "$out/loc.g")"
done

# --- No direct jmp to a global symbol (GNU as would resolve, and could
#     shorten, one to a hidden global of the same section, so the
#     model's size would be wrong): the emitted assembly at -O0 and -O2
#     has none (direct jumps to local labels and indirect jumps, as
#     `jmp *%r11`, are not what the assertion looks for), and the
#     checked links below compare every modelled byte of the checked C
#     units (foreign.o, gcc's, is opaque to the model).
for O in -O0 -O2; do
  "$cc" $O -fvisibility=hidden -S "$src/api.c" -o "$out/api$O.s" || { fail "-S $O"; continue; }
  grep -E '^[[:space:]]+jmp[[:space:]]+[^.*[:space:]]' "$out/api$O.s" > "$out/jmp.txt"; rc=$?
  if [ "$rc" = 0 ]; then fail "$O: a jmp to a global symbol: $(head -2 "$out/jmp.txt")"
  elif [ "$rc" = 1 ]; then pass "$O -fvisibility=hidden: no direct jmp to a global symbol"
  else fail "$O: grep failed ($rc)"; fi
  # The same code linked and checked byte for byte.
  if "$cc" -fvcc-require-image-check $O -fvisibility=hidden -no-pie "$src/api.c" "$src/lib.c" "$out/foreign.o" \
       -o "$out/exe$O" 2>"$out/exeO.err" && [ ! -s "$out/exeO.err" ] && [ "$(runrc "$out/exe$O")" = 23 ]; then
    pass "$O -fvisibility=hidden -no-pie: the checked link (every modelled byte of the C units compared) runs as gcc's (23)"
  else fail "$O checked link: $(head -3 "$out/exeO.err")"; fi
done

# --- Checked links by the driver, with the foreign object calling the
#     hidden helper, as -no-pie.
mk=-no-pie
if "$cc" -fvcc-require-image-check -fvisibility=hidden $mk "$src/api.c" "$src/lib.c" "$out/foreign.o" \
     -o "$out/exe$mk" 2>"$out/exe.err" && [ ! -s "$out/exe.err" ]; then
  [ "$(runrc "$out/exe$mk")" = 23 ] && pass "checked link $mk: runs as gcc's (23)" \
    || fail "checked link $mk: exit status"
  if globals "$out/exe$mk" > "$out/exe.g"; then
    has -x "helper GLOBAL HIDDEN DEF" < "$out/exe.g" && has -x "api GLOBAL DEFAULT DEF" < "$out/exe.g" \
      && has -x "counter GLOBAL HIDDEN DEF" < "$out/exe.g" && has -x "inner GLOBAL HIDDEN DEF" < "$out/exe.g" \
      && pass "checked link $mk: the image keeps the units' visibilities (GNU ld: GLOBAL HIDDEN)" \
      || fail "checked link $mk: the image's visibilities"
  else fail "checked link $mk: reading the symbol table"; fi
  if LC_ALL=C readelf --dyn-syms -W "$out/exe$mk" > "$out/dyn.txt" \
     && awk '$7 != "UND" { print $8 }' "$out/dyn.txt" > "$out/dyndefs.txt"; then
    # Every definition of the fixture's units, the default api too.
    grep -qxE 'api|helper|counter|tail|inner|outer|main' "$out/dyndefs.txt"; rc=$?
    if [ "$rc" = 1 ]; then pass "checked link $mk: no definition of our units in .dynsym"
    elif [ "$rc" = 0 ]; then fail "checked link $mk: a definition of ours exported"
    else fail "checked link $mk: grep of .dynsym failed ($rc)"; fi
  else fail "checked link $mk: reading .dynsym (readelf or awk)"; fi
else fail "checked link $mk: $(head -3 "$out/exe.err")"; fi
# The host's default kind, PIE or not: checked, and runs.
if "$cc" -fvcc-require-image-check -fvisibility=hidden "$src/api.c" "$src/lib.c" "$out/foreign.o" \
     -o "$out/exe-dk" 2>"$out/dk.err"; then
  dk_pie=x
  if LC_ALL=C readelf -hW "$out/exe-dk" > "$out/exe-dk.h" 2>/dev/null; then
    grep -qE 'Type:[[:space:]]+DYN' "$out/exe-dk.h"; rc=$?
    if [ "$rc" = 0 ]; then dk_pie=1; elif [ "$rc" = 1 ]; then dk_pie=0; fi
  fi
  [ "$(runrc "$out/exe-dk")" = 23 ] && [ "$dk_pie" = "$pie_default" ] \
    && pass "checked link of the host's default kind (PIE $pie_default): runs (23)" || fail "checked link of the default kind (PIE default $pie_default, linked PIE $dk_pie)"
else fail "checked link of the default kind (PIE default $pie_default): $(head -3 "$out/dk.err")"; fi
# As a PIE, GNU ld makes a hidden definition that a call refers to (an
# R_X86_64_PLT32, which gcc's code uses too) local, LOCAL DEFAULT: the
# check reads it as a localised definition and compares it at its
# address (#245); it runs.
if "$cc" -fvcc-require-image-check -fvisibility=hidden -pie "$src/api.c" "$src/lib.c" "$out/foreign.o" \
     -o "$out/exe-pie" 2>"$out/pie.err" && [ ! -s "$out/pie.err" ] && [ "$(runrc "$out/exe-pie")" = 23 ] \
     && LC_ALL=C readelf -sW "$out/exe-pie" > "$out/pie.s"; then
  awk '$8 == "helper" { print $5, $6 }' "$out/pie.s" > "$out/pie.x"
  [ "$(cat "$out/pie.x")" = "LOCAL DEFAULT" ] \
    && pass "checked link -pie: a hidden definition GNU ld made local (LOCAL DEFAULT) is checked, and runs (23)" \
    || fail "checked link -pie: helper $(tr '\n' ' ' < "$out/pie.x")"
else fail "checked link -pie: $(head -3 "$out/pie.err")"; fi
# A PIE whose hidden definitions no call refers to through the PLT:
# GNU ld keeps them GLOBAL HIDDEN, and the check passes.
if "$cc" -fvcc-require-image-check -fvisibility=hidden -pie "$src/piehid.c" -o "$out/piehid" 2>"$out/piehid.err" \
   && [ ! -s "$out/piehid.err" ] && [ "$(runrc "$out/piehid")" = 7 ]; then
  globals "$out/piehid" > "$out/piehid.g" && has -x "hv GLOBAL HIDDEN DEF" < "$out/piehid.g" \
    && has -x "hf GLOBAL HIDDEN DEF" < "$out/piehid.g" && has -x "main GLOBAL HIDDEN DEF" < "$out/piehid.g" \
    && pass "checked link -pie of hidden definitions GNU ld keeps global: runs (7), GLOBAL HIDDEN" \
    || fail "checked link -pie, piehid: the image's visibilities"
else fail "checked link -pie, piehid: $(head -3 "$out/piehid.err")"; fi
# Without the flag: helper hidden by its attribute only.
"$cc" -fvcc-require-image-check -no-pie "$src/api.c" "$src/lib.c" "$out/foreign.o" -o "$out/exe-nf" 2>"$out/nf.err" \
  && [ ! -s "$out/nf.err" ] && [ "$(runrc "$out/exe-nf")" = 23 ] \
  && globals "$out/exe-nf" > "$out/exe-nf.g" && has -x "main GLOBAL DEFAULT DEF" < "$out/exe-nf.g" \
  && has -x "helper GLOBAL HIDDEN DEF" < "$out/exe-nf.g" \
  && pass "checked link without the flag: main default, helper hidden, runs (23)" || fail "checked link without the flag: $(head -3 "$out/nf.err")"
# A hidden object referred to by an initialiser: linked with its lean-cc
# definition (7), and refused with only a foreign one (visDef).
"$cc" -fvcc-require-image-check -no-pie "$src/hobj.c" "$src/hdef.c" -o "$out/hobj" 2>"$out/hobj.err" \
  && [ ! -s "$out/hobj.err" ] && [ "$(runrc "$out/hobj")" = 7 ] \
  && pass "a hidden object reference with its lean-cc definition links, checked (7)" || fail "hobj: $(head -3 "$out/hobj.err")"
gcc -c "$src/hdef.c" -o "$out/hdef.o" || fail "compile hdef.c"
if "$cc" -no-pie "$src/hobj.c" "$out/hdef.o" -o "$out/hobj2" 2>"$out/hobj2.err"; then
  fail "a hidden object reference to a foreign definition must be refused"
else has "'hx' is declared with hidden visibility and referred to, but no C unit compiled here defines it" < "$out/hobj2.err" \
  && pass "a hidden object reference no lean-cc unit defines is refused (visDef)" || fail "hobj2: $(head -3 "$out/hobj2.err")"; fi
# Freestanding, static, by the driver.
"$cc" -nostdlib -fvcc-require-image-check -fvisibility=hidden "$src/hidmain.c" "$src/lib.c" -o "$out/free" 2>"$out/free.err" \
  && [ ! -s "$out/free.err" ] && [ "$(runrc "$out/free")" = 5 ] \
  && pass "a freestanding checked link of hidden units runs (5)" || fail "freestanding: $(head -3 "$out/free.err")"
# A static, freestanding link keeps hidden definitions GLOBAL HIDDEN under
# --export-dynamic too (no dynamic symbol table): checked, and runs.
"$cc" -nostdlib -fvcc-require-image-check -fvisibility=hidden -Wl,--export-dynamic "$src/hidmain.c" "$src/lib.c" -o "$out/freexd" 2>"$out/freexd.err" \
  && [ ! -s "$out/freexd.err" ] && [ "$(runrc "$out/freexd")" = 5 ] \
  && globals "$out/freexd" > "$out/freexd.g" && has -x "helper GLOBAL HIDDEN DEF" < "$out/freexd.g" \
  && has -x "main GLOBAL HIDDEN DEF" < "$out/freexd.g" \
  && pass "a freestanding static link with --export-dynamic keeps the hidden definitions global, checked (5)" \
  || fail "freestanding --export-dynamic: $(head -3 "$out/freexd.err")"
# --export-dynamic: GNU ld exports no hidden definition, and makes each
# local (checked as localised definitions, as for -pie); a default one
# is exported and refused (dynExport), as before.
"$cc" -fvcc-require-image-check -fvisibility=hidden -no-pie -Wl,--export-dynamic "$src/hidmain.c" "$src/lib.c" -o "$out/xd" 2>"$out/xd.err" \
  && [ ! -s "$out/xd.err" ] && [ "$(runrc "$out/xd")" = 5 ] && [ "$(etype "$out/xd")" = EXEC ] && LC_ALL=C readelf -sW "$out/xd" > "$out/xd.s" \
  && [ "$(awk '$8 == "main" || $8 == "helper" { print $8, $5, $6 }' "$out/xd.s" | sort)" = "$(printf 'helper LOCAL DEFAULT\nmain LOCAL DEFAULT')" ] \
  && LC_ALL=C readelf --dyn-syms -W "$out/xd" > "$out/xd.d" && awk '{ print $8 }' "$out/xd.d" > "$out/xd.dn" \
  && { grep -qxE 'main|helper' "$out/xd.dn"; [ $? = 1 ]; } \
  && pass "--export-dynamic, hidden: the definitions GNU ld made local (LOCAL DEFAULT, not in .dynsym) are checked, and it runs (5)" \
  || fail "--export-dynamic, hidden: $(head -3 "$out/xd.err")"
# A foreign file-scope static of the name of a hidden definition of ours
# GNU ld made local: two local symbols of the name, so which is ours
# cannot be told, and the link is refused (hiddenLocalUnwitnessed).
# The image is linked again without the check to show the two locals and
# no non-local inner.
gcc -O0 -c "$src/fstatic.c" -o "$out/fstatic.o" || fail "compile fstatic.c"
"$cc" -fPIC -fvisibility=hidden -c "$src/picinner.c" -o "$out/fsx-pi.o" \
  && gcc -no-pie -Wl,-z,now -Wl,--export-dynamic "$out/fsx-pi.o" "$out/fstatic.o" -o "$out/fsx-raw" \
  && LC_ALL=C readelf -sW "$out/fsx-raw" > "$out/fsx.s" || fail "fstatic: plain link or readelf"
fsx_inner=$(awk '$8 == "inner" { print $5 }' "$out/fsx.s" | sort | tr '\n' ' ')
if [ "$fsx_inner" != "LOCAL LOCAL " ]; then
  fail "fstatic: the image's inner symbols are not two locals: $fsx_inner"
elif "$cc" -fvcc-require-image-check -fPIC -fvisibility=hidden -no-pie -Wl,--export-dynamic "$src/picinner.c" "$out/fstatic.o" \
     -o "$out/fsx" 2>"$out/fsx.err"; then
  fail "a localised hidden definition beside a foreign static of its name must be refused"
else has "our units make inner hidden, and the image defines inner by a local symbol only" < "$out/fsx.err" \
  && has "which the check cannot show to be ours" < "$out/fsx.err" \
  && pass "a localised hidden definition beside a foreign static of its name is refused (hiddenLocalUnwitnessed)" \
  || fail "fstatic: $(head -3 "$out/fsx.err")"; fi
# A reference of ours never binds to a foreign static: refstatic.c reads
# the declared foo, and the image's only foo is sfoo.c's file-scope
# static (GNU ld, told to ignore the unresolved reference); refused.
gcc -O0 -c "$src/sfoo.c" -o "$out/sfoo.o" || fail "compile sfoo.c"
if "$cc" -c "$src/refstatic.c" -o "$out/refstatic.o" \
   && gcc -no-pie -Wl,-z,now -Wl,--unresolved-symbols=ignore-all "$out/refstatic.o" "$out/sfoo.o" -o "$out/rfs" \
   && LC_ALL=C readelf -sW "$out/rfs" > "$out/rfs.s"; then
  awk '$8 == "foo" { print $3, $4, $5, $7 }' "$out/rfs.s" > "$out/rfs.x"
  fdata=$(LC_ALL=C readelf -SW "$out/rfs" | sed -n 's/^ *\[ *\([0-9]*\)\] \.data .*/\1/p')
  if [ -z "$fdata" ] || [ "$(cat "$out/rfs.x")" != "4 OBJECT LOCAL $fdata" ]; then
    fail "refstatic: the image's foo is not one local object of size 4 in .data: $(tr '\n' ' ' < "$out/rfs.x")"
  elif "$cc" --check-image="$out/rfs" > "$out/rfs.err" 2>&1; then
    fail "a reference whose only symbol of its name is a foreign static must be refused"
  else has -F 'undefinedRef 0 "foo"' < "$out/rfs.err" \
    && pass "a reference whose only symbol of its name is a foreign static binds to nothing: refused" \
    || fail "refstatic: $(head -3 "$out/rfs.err")"; fi
else fail "refstatic: compile, link or readelf"; fi
# -x strips the input objects' local symbols, our units' anchors among
# them, but keeps the hidden definitions the linker made local: no
# localised definition witnesses the anchors' absence (localWitness), and
# the link is refused, as any link with -x of units with local anchors
# (every C unit's).
if "$cc" -fvisibility=hidden -c "$src/api.c" -o "$out/x-api.o" && "$cc" -fvisibility=hidden -c "$src/lib.c" -o "$out/x-lib.o" \
   && gcc -pie -Wl,-z,now -Wl,-x "$out/x-api.o" "$out/x-lib.o" "$out/foreign.o" -o "$out/exe-x" \
   && LC_ALL=C readelf -sW "$out/exe-x" > "$out/x.s"; then
  if [ "$(awk '$8 == "helper" { print $5 }' "$out/x.s")" != LOCAL ] || { grep -qE '__vcc_(text|rodata|data|bss)\.' "$out/x.s"; [ $? != 1 ]; }; then
    fail "-x: helper is not kept local, or a tagged anchor is left: $(grep -E -e helper -e '__vcc_(text|rodata|data|bss)\.' "$out/x.s" | head -3 | tr '\n' ' ')"
  elif "$cc" --check-image="$out/exe-x" > "$out/x.err" 2>&1; then fail "a link with -x must be refused"
  else has "units $src/lib.c " < "$out/x.err" && has "no unit's local anchor is retained in it, so whether the link discarded them" < "$out/x.err" \
    && pass "a link with -x (helper kept local, the anchors stripped) is refused" || fail "-x: $(head -3 "$out/x.err")"; fi
else fail "-x: compile, link or readelf"; fi
# lld makes every hidden definition local (LOCAL HIDDEN): lean-cc's
# objects linked on the host by the repository's Lean toolchain's clang
# with its lld (the linker Lake uses; the links here are host links, not
# Lake's own, which tests/run.sh's lake area checks), PIE and eager;
# --check-image reads them as localised definitions and passes, and the
# programs run (#245). With -x, lld too strips the anchors and keeps the
# localised definitions, and the link is refused.
lp=$(cd "$root" && lean --print-prefix 2>/dev/null || true)
if [ -z "$lp" ] || [ ! -x "$lp/bin/clang" ] || [ ! -x "$lp/bin/ld.lld" ]; then
  skip "lld links: no Lean toolchain clang and ld.lld (lean --print-prefix)"
else
  lldlink() { # OUT OBJ...: the toolchain clang's PIE link with lld, -z now
    local o=$1; shift
    "$lp/bin/clang" -fuse-ld=lld --ld-path="$lp/bin/ld.lld" -pie -Wl,-z,now "$@" -o "$o" > "$o.log" 2>&1; }
  for pl in -fpic -fPIC; do
    if "$cc" $pl -fvisibility=hidden -c "$src/picinner.c" -o "$out/lpi.o" && lldlink "$out/lpi" "$out/lpi.o" \
       && "$cc" --check-image="$out/lpi" > "$out/lpi.chk" 2>&1 && [ "$(runrc "$out/lpi")" = 23 ] && [ "$(etype "$out/lpi")" = DYN ] \
       && LC_ALL=C readelf -sW "$out/lpi" > "$out/lpi.s"; then
      awk '$8 == "inner" || $8 == "main" { print $8, $5, $6 }' "$out/lpi.s" | sort > "$out/lpi.x"
      [ "$(cat "$out/lpi.x")" = "$(printf 'inner LOCAL HIDDEN\nmain LOCAL HIDDEN')" ] \
        && pass "picinner.c $pl, lld PIE: inner and main LOCAL HIDDEN, checked, runs (23)" \
        || fail "picinner.c $pl, lld PIE: $(tr '\n' ' ' < "$out/lpi.x")"
    else fail "picinner.c $pl, lld PIE: $(head -3 "$out/lpi.chk" 2>/dev/null) $(head -3 "$out/lpi.log" 2>/dev/null)"; fi
  done
  if "$cc" -fPIC -fvisibility=hidden -c "$src/picinner.c" -o "$out/lnp.o" \
     && "$lp/bin/clang" -fuse-ld=lld --ld-path="$lp/bin/ld.lld" -no-pie -Wl,-z,now "$out/lnp.o" -o "$out/lnp" > "$out/lnp.log" 2>&1 \
     && "$cc" --check-image="$out/lnp" > "$out/lnp.chk" 2>&1 && [ "$(runrc "$out/lnp")" = 23 ] && [ "$(etype "$out/lnp")" = EXEC ] \
     && [ "$(LC_ALL=C readelf -sW "$out/lnp" | awk '$8 == "inner" { print $5, $6 }')" = "LOCAL HIDDEN" ]; then
    pass "picinner.c -fPIC, lld non-PIE: inner LOCAL HIDDEN, checked, runs (23)"
  else fail "picinner.c, lld non-PIE: $(head -3 "$out/lnp.chk" 2>/dev/null) $(head -3 "$out/lnp.log" 2>/dev/null)"; fi
  if "$cc" -fPIC -fvisibility=hidden -c "$src/api.c" -o "$out/lapi.o" && "$cc" -fPIC -fvisibility=hidden -c "$src/lib.c" -o "$out/llib.o" \
     && lldlink "$out/lapi" "$out/lapi.o" "$out/llib.o" "$out/foreign.o" \
     && "$cc" --check-image="$out/lapi" > "$out/lapi.chk" 2>&1 && [ "$(runrc "$out/lapi")" = 23 ] && [ "$(etype "$out/lapi")" = DYN ] \
     && "$cc" --check-image="$out/lapi" --c-unit="$src/api.c" --c-unit="$src/lib.c" --foreign=foreign_call:0 \
          -fPIC -fvisibility=hidden > "$out/lapi.chk2" 2>&1; then
    pass "api.c and lib.c with the foreign caller, lld PIE: checked from the records and from both C units, runs (23)"
  else fail "api.c and lib.c, lld PIE: $(head -3 "$out/lapi.chk" 2>/dev/null) $(head -3 "$out/lapi.chk2" 2>/dev/null) $(head -3 "$out/lapi.log" 2>/dev/null)"; fi
  if lldlink "$out/lx" -Wl,-x "$out/lapi.o" "$out/llib.o" "$out/foreign.o" && LC_ALL=C readelf -sW "$out/lx" > "$out/lx.s"; then
    if [ "$(awk '$8 == "helper" { print $5 }' "$out/lx.s")" != LOCAL ] || { grep -qE '__vcc_(text|rodata|data|bss)\.' "$out/lx.s"; [ $? != 1 ]; }; then
      fail "lld -x: helper is not kept local, or a tagged anchor is left"
    elif "$cc" --check-image="$out/lx" > "$out/lx.err" 2>&1; then fail "an lld link with -x must be refused"
    else has "units $src/lib.c " < "$out/lx.err" && has "no unit's local anchor is retained in it, so whether the link discarded them" < "$out/lx.err" \
      && pass "an lld link with -x (helper kept local, the anchors stripped) is refused" || fail "lld -x: $(head -3 "$out/lx.err")"; fi
  else fail "lld -x: link or readelf: $(head -3 "$out/lx.log" 2>/dev/null)"; fi
fi
if "$cc" -fvcc-require-image-check -no-pie -Wl,--export-dynamic "$src/hidmain.c" "$src/lib.c" -o "$out/xd2" 2>"$out/xd2.err"; then
  fail "--export-dynamic: a default definition exported must be refused"
else has "the dynamic symbol table defines main in our pieces" < "$out/xd2.err" \
  && pass "--export-dynamic: an exported default definition is refused (dynExport)" \
  || fail "--export-dynamic, default: $(head -3 "$out/xd2.err")"; fi

# --- A foreign object that makes our default api hidden: refused.
if "$cc" -fvcc-require-image-check -fvisibility=hidden -no-pie "$src/api.c" "$src/lib.c" "$out/foreign.o" "$out/hider.o" \
     -o "$out/hid" 2>"$out/hid.err"; then fail "a foreign hidden reference to our default api must be refused"
else has "our symbol api has visibility 2 in the image, not 0" < "$out/hid.err" \
  && pass "a foreign object that makes our default definition hidden is refused (visProblems)" \
  || fail "foreign hider: $(head -3 "$out/hid.err")"; fi
# As a PIE, GNU ld makes the merged-hidden api local (hider's call is an
# R_X86_64_PLT32): our default definition made local, refused
# (defaultLocalized).
if "$cc" -fvcc-require-image-check -pie "$src/api.c" "$src/lib.c" "$out/foreign.o" "$out/hider.o" \
     -o "$out/hidp" 2>"$out/hidp.err"; then fail "a foreign hidden reference that localises our default api must be refused"
else has "our units define api with the default visibility, and the executable defines api by a local symbol only" < "$out/hidp.err" \
  && pass "a foreign object that makes our default definition hidden and local in a PIE is refused (defaultLocalized)" \
  || fail "foreign hider, PIE: $(head -3 "$out/hidp.err")"; fi

# --- Separate compiles, linked by gcc, checked from the unit records
#     (which carry -fvisibility=hidden) and from the C units with and
#     without the flag.
"$cc" -fvisibility=hidden -c "$src/api.c" -o "$out/sep-api.o" && "$cc" -fvisibility=hidden -c "$src/lib.c" -o "$out/sep-lib.o" \
  && gcc -no-pie -Wl,-z,now "$out/sep-api.o" "$out/sep-lib.o" "$out/foreign.o" -o "$out/sep" || fail "separate compiles"
[ "$(runrc "$out/sep")" = 23 ] && pass "separately compiled, linked by gcc -no-pie, runs (23)" || fail "separate link: exit status"
"$cc" --check-image="$out/sep" 2>"$out/sep.err" \
  && pass "the gcc-linked image passes the check from its unit records (replayed under -fvisibility=hidden)" \
  || fail "--check-image from records: $(head -3 "$out/sep.err")"
"$cc" --check-image="$out/sep" --c-unit="$src/api.c" --c-unit="$src/lib.c" --foreign=foreign_call:0 -fvisibility=hidden 2>"$out/sepc.err" \
  && pass "--check-image --c-unit -fvisibility=hidden passes" || fail "--check-image --c-unit -fvisibility=hidden: $(head -3 "$out/sepc.err")"
if "$cc" --check-image="$out/sep" --c-unit="$src/api.c" --c-unit="$src/lib.c" --foreign=foreign_call:0 2>"$out/sepd.err"; then
  fail "--check-image --c-unit without the flag must refuse the hidden image"
else has "has visibility 2 in the image, not 0" < "$out/sepd.err" \
  && pass "--check-image --c-unit without the flag refuses the hidden image (visibility)" \
  || fail "--check-image --c-unit without the flag: $(head -3 "$out/sepd.err")"; fi
# The same, on an image whose hidden definitions GNU ld made local
# (--export-dynamic, a dynamically linked non-PIE): checked from the C
# units with the flag, and refused without it, where the localised main
# would stand for a default definition (defaultLocalized, round 1 of PR
# #677; only main depends on the flag, lib.c's helper is hidden in the
# source).
"$cc" -fvisibility=hidden -c "$src/hidmain.c" -o "$out/sxl-main.o" && "$cc" -fvisibility=hidden -c "$src/lib.c" -o "$out/sxl-lib.o" \
  && gcc -no-pie -Wl,-z,now -Wl,--export-dynamic "$out/sxl-main.o" "$out/sxl-lib.o" -o "$out/sxl" && [ "$(etype "$out/sxl")" = EXEC ] \
  && LC_ALL=C readelf -sW "$out/sxl" > "$out/sxl.s" || fail "localised separate link"
awk '$8 == "main" || $8 == "helper" { print $8, $5, $6 }' "$out/sxl.s" | sort > "$out/sxl.x"
if [ "$(cat "$out/sxl.x")" = "$(printf 'helper LOCAL DEFAULT\nmain LOCAL DEFAULT')" ]; then
  "$cc" --check-image="$out/sxl" --c-unit="$src/hidmain.c" --c-unit="$src/lib.c" -fvisibility=hidden 2>"$out/sxlh.err" \
    && pass "a localised image passes --check-image --c-unit -fvisibility=hidden" \
    || fail "localised --c-unit -fvisibility=hidden: $(head -3 "$out/sxlh.err")"
  if "$cc" --check-image="$out/sxl" --c-unit="$src/hidmain.c" --c-unit="$src/lib.c" 2>"$out/sxld.err"; then
    fail "a localised image replayed without the flag must be refused"
  else has "our units define main with the default visibility, and the executable defines main by a local symbol only" < "$out/sxld.err" \
    && pass "a localised image replayed without the flag is refused (defaultLocalized)" \
    || fail "localised --c-unit without the flag: $(head -3 "$out/sxld.err")"; fi
else fail "localised separate link: main and helper are not LOCAL DEFAULT: $(tr '\n' ' ' < "$out/sxl.x")"; fi

# Mixed visibilities: mixa.o compiled with -fvisibility=hidden and
# recorded, reused in a lean-cc link with mixb.c compiled now without the
# flag (the recorded object replayed after the link), and both objects
# linked by gcc and checked from their records. Each route keeps a_obj
# hidden and b_obj default.
"$cc" -fvisibility=hidden -c "$src/mixa.c" -o "$out/mixa.o" && "$cc" -c "$src/mixb.c" -o "$out/mixb.o" \
  || fail "mixed: compiles"
if "$cc" -fvcc-require-image-check -no-pie "$out/mixa.o" "$src/mixb.c" -o "$out/mix1" 2>"$out/mix1.err" \
   && [ ! -s "$out/mix1.err" ] && [ "$(runrc "$out/mix1")" = 3 ]; then
  globals "$out/mix1" > "$out/mix1.g" && has -x "a_obj GLOBAL HIDDEN DEF" < "$out/mix1.g" \
    && has -x "b_obj GLOBAL DEFAULT DEF" < "$out/mix1.g" \
    && pass "mixed: a hidden recorded object in a lean-cc link without the flag, checked, keeps both visibilities" \
    || fail "mixed lean-cc link: the image's visibilities"
else fail "mixed lean-cc link: $(head -3 "$out/mix1.err")"; fi
if gcc -no-pie -Wl,-z,now "$out/mixa.o" "$out/mixb.o" -o "$out/mix2" && [ "$(runrc "$out/mix2")" = 3 ]; then
  "$cc" --check-image="$out/mix2" 2>"$out/mix2.err" \
    && globals "$out/mix2" > "$out/mix2.g" && has -x "a_obj GLOBAL HIDDEN DEF" < "$out/mix2.g" \
    && has -x "b_obj GLOBAL DEFAULT DEF" < "$out/mix2.g" \
    && pass "mixed: the gcc-linked image passes the check from records of both visibilities" \
    || fail "mixed --check-image: $(head -3 "$out/mix2.err")"
else fail "mixed gcc link"; fi
# Standalone emission under each flag: the flag hides only pvar and main.
if "$cc" --emit-c-unit="$src/hexp.c" -fvisibility=hidden -o "$out/emh.s" \
   && "$cc" --emit-c-unit="$src/hexp.c" -fvisibility=default -o "$out/emd.s" \
   && "$cc" --emit-c-unit="$src/hexp.c" -o "$out/emn.s"; then
  for e in emh emd emn; do
    awk '$1 == ".hidden" { print $2 }' "$out/$e.s" | sort > "$out/$e.h"
  done
  printf '%s\n' hfun hvar main pvar > "$out/emh.want"; printf '%s\n' hfun hvar > "$out/emd.want"
  cmp -s "$out/emh.want" "$out/emh.h" && cmp -s "$out/emd.want" "$out/emd.h" && cmp -s "$out/emd.want" "$out/emn.h" \
    && pass "--emit-c-unit: -fvisibility=hidden hides the unannotated definitions; =default is the default" \
    || fail "--emit-c-unit: hidden: $(tr '\n' ' ' < "$out/emh.h") default: $(tr '\n' ' ' < "$out/emd.h")"
else fail "--emit-c-unit hexp.c"; fi
# The standalone modes refuse the visibilities the backend does not carry
# out (their own allowlist, visArgs), as -c does.
for v in protected internal; do
  if "$cc" --emit-c-unit="$src/hexp.c" -fvisibility=$v -o "$out/emv.s" 2>"$out/emv.err"; then fail "--emit-c-unit -fvisibility=$v must be refused"
  else has -F "=hidden or -fvisibility=default, -f[no-]stack-clash-protection, -fcommon or -fno-common, and an optimisation level" < "$out/emv.err" && has "takes only -o OUT, the code-model flags" < "$out/emv.err" \
    && pass "--emit-c-unit -fvisibility=$v is refused" || fail "--emit-c-unit -fvisibility=$v: $(head -2 "$out/emv.err")"; fi
  if "$cc" --check-image="$out/sep" --c-unit="$src/api.c" --c-unit="$src/lib.c" --foreign=foreign_call:0 -fvisibility=$v 2>"$out/civ.err"; then
    fail "--check-image --c-unit -fvisibility=$v must be refused"
  else has "'-fvisibility=$v' is not an option of --check-image" < "$out/civ.err" \
    && pass "--check-image --c-unit -fvisibility=$v is refused" || fail "--check-image -fvisibility=$v: $(head -2 "$out/civ.err")"; fi
done
# --check-image --c-unit with an explicit -fvisibility=default: refuses
# the hidden image, and passes the default one.
if "$cc" --check-image="$out/sep" --c-unit="$src/api.c" --c-unit="$src/lib.c" --foreign=foreign_call:0 -fvisibility=default 2>"$out/sepx.err"; then
  fail "--check-image --c-unit -fvisibility=default must refuse the hidden image"
else has "has visibility 2 in the image, not 0" < "$out/sepx.err" \
  && pass "--check-image --c-unit -fvisibility=default refuses the hidden image (visibility)" \
  || fail "--check-image --c-unit -fvisibility=default: $(head -3 "$out/sepx.err")"; fi
"$cc" -c "$src/api.c" -o "$out/sepd-api.o" && "$cc" -c "$src/lib.c" -o "$out/sepd-lib.o" \
  && gcc -no-pie -Wl,-z,now "$out/sepd-api.o" "$out/sepd-lib.o" "$out/foreign.o" -o "$out/sepd" \
  && "$cc" --check-image="$out/sepd" --c-unit="$src/api.c" --c-unit="$src/lib.c" --foreign=foreign_call:0 -fvisibility=default 2>"$out/sepdd.err" \
  && pass "--check-image --c-unit -fvisibility=default passes the default image" \
  || fail "--check-image --c-unit -fvisibility=default, default image: $(head -3 "$out/sepdd.err")"

# --- Refusals: protected and internal (flag and attribute), and a
#     hidden reference no lean-cc unit defines.
for v in protected internal; do
  if "$cc" -fvisibility=$v -c "$src/lib.c" -o "$out/v.o" 2>"$out/v.err"; then fail "-fvisibility=$v must be refused"
  else has "'-fvisibility=$v' is not supported" < "$out/v.err" && pass "-fvisibility=$v is refused" \
    || fail "-fvisibility=$v: $(head -2 "$out/v.err")"; fi
  if "$cc" -c "$src/$v.c" -o "$out/v.o" 2>"$out/va.err"; then fail "visibility(\"$v\") must be refused"
  else has "this visibility attribute is outside the verified subset" < "$out/va.err" \
    && pass "visibility(\"$v\") is refused (Driver.VisAttr; the intake's slice.attribute, IntakeTests)" \
    || fail "visibility(\"$v\"): $(head -2 "$out/va.err")"; fi
done
# Visibilities the elaborated unit would not show (Driver.VisAttr): two
# in one declaration (GCC refuses), a redeclaration with another (GCC
# keeps the first, the frontend the last), and protected on a declaration
# the unit does not use; the same visibility twice passes, and so does an
# ordinary function named visibility.
printf '%s\n' 'int __attribute__((visibility("protected"), visibility("hidden"))) f(void) { return 1; }' 'int main(void) { return f(); }' > "$out/c-ph.c"
printf '%s\n' 'int __attribute__((visibility("internal"), visibility("hidden"))) f(void) { return 1; }' 'int main(void) { return f(); }' > "$out/c-ih.c"
printf '%s\n' '__attribute__((visibility("hidden"))) int f(void);' '__attribute__((visibility("default"))) int f(void) { return 1; }' 'int main(void) { return f(); }' > "$out/c-hd.c"
printf '%s\n' '__attribute__((visibility("protected"))) int unused(void);' 'int main(void) { return 0; }' > "$out/c-pu.c"
printf '%s\n' '__attribute__((visibility("hidden"))) int f(void);' '__attribute__((visibility("hidden"))) int f(void) { return 1; }' 'int main(void) { return f(); }' > "$out/c-hh.c"
# Two explicit visibilities on different declarators: GCC compiles it;
# a restriction (one explicit visibility per unit).
printf '%s\n' 'int a __attribute__((visibility("hidden"))), b __attribute__((visibility("default")));' 'int main(void) { return a + b; }' > "$out/c-ab.c"
# A function named visibility, called: no attribute (with an int
# argument; DriverTests' visibility_attr_guard checks the call with a
# string).
printf '%s\n' 'int visibility(int s) { return s; }' 'int main(void) { return visibility(0); }' > "$out/c-fn.c"
for c in c-ph c-ih c-hd c-pu c-ab; do
  if "$cc" -c "$out/$c.c" -o "$out/$c.o" 2>"$out/$c.err"; then fail "$c.c must be refused"
  else has "this visibility attribute is outside the verified subset" < "$out/$c.err" \
    && pass "$c.c: refused (Driver.VisAttr)" || fail "$c.c: $(head -2 "$out/$c.err")"; fi
done
if "$cc" --emit-c-unit="$out/c-pu.c" -o "$out/c-pu.s" 2>"$out/c-pue.err"; then fail "--emit-c-unit c-pu.c must be refused"
else has "this visibility attribute is outside the verified subset" < "$out/c-pue.err" \
  && pass "--emit-c-unit c-pu.c: refused (Driver.VisAttr)" || fail "--emit-c-unit c-pu.c: $(head -2 "$out/c-pue.err")"; fi
"$cc" -c "$out/c-hh.c" -o "$out/c-hh.o" 2>"$out/c-hh.err" && pass "the same visibility on two declarations compiles" \
  || fail "c-hh.c: $(head -2 "$out/c-hh.err")"
"$cc" -c "$out/c-fn.c" -o "$out/c-fn.o" 2>"$out/c-fn.err" && pass "a function named visibility, called with an int, compiles" \
  || fail "c-fn.c: $(head -2 "$out/c-fn.err")"
# Type positions (round 4): GCC takes the attribute as the type's and
# ignores it (with a warning), while the frontend can give it to the
# entity (in a parenthesis: t-par.c, t-pard.c) or drop it (after a '*':
# t-ptr.c, which the placement scan refuses first); refused, in both
# flag directions. The gcc side is checked: x stays
# default (hidden under -fvisibility=hidden).
printf '%s\n' 'int (__attribute__((visibility("hidden"))) x);' 'int main(void) { return x; }' > "$out/t-par.c"
printf '%s\n' 'int (__attribute__((visibility("default"))) x);' 'int main(void) { return x; }' > "$out/t-pard.c"
printf '%s\n' 'int *__attribute__((visibility("hidden"))) p;' 'int main(void) { return p == 0; }' > "$out/t-ptr.c"
for c in t-par t-pard t-ptr; do
  case $c in t-pard) fl=-fvisibility=hidden; want="x GLOBAL HIDDEN DEF";; t-par) fl=; want="x GLOBAL DEFAULT DEF";; *) fl=; want="p GLOBAL DEFAULT DEF";; esac
  if gcc $fl -c "$out/$c.c" -o "$out/gcc-$c.o" 2>/dev/null && globals "$out/gcc-$c.o" > "$out/gcc-$c.g"; then
    has -x "$want" < "$out/gcc-$c.g" && pass "$c.c: gcc ignores the type-position attribute ($want)" \
      || fail "$c.c: gcc gave $(tr '\n' ' ' < "$out/gcc-$c.g")"
  else fail "$c.c: gcc"; fi
  if "$cc" $fl -c "$out/$c.c" -o "$out/$c.o" 2>"$out/$c.err"; then fail "$c.c must be refused"
  else
    # After a '*' the placement scan refuses it first (Driver.PlacementAttr).
    case $c in t-ptr) msg="the attribute 'visibility' is outside the slice"; by=Driver.PlacementAttr;;
      *) msg="this visibility attribute is outside the verified subset"; by=Driver.VisAttr;; esac
    has "$msg" < "$out/$c.err" \
    && pass "$c.c: a type-position attribute is refused ($by)" || fail "$c.c: $(head -2 "$out/$c.err")"; fi
done
# Pragmas inside a specifier (round 5): the parser lifts _Pragma("clang
# ...") out of the grammar, and the check reads the same tokens, so the
# default it hides is seen (and the conflict refused); one it keeps
# (GCC diagnostic) inside a specifier is refused.
printf '%s\n' 'int x __attribute__((_Pragma("clang diagnostic push") visibility("default")));' 'int x __attribute__((visibility("hidden"))) = 1;' 'int main(void) { return x; }' > "$out/p-hid.c"
printf '%s\n' 'int x __attribute__((visibility(_Pragma("clang diagnostic push") "hidden"))) = 1;' 'int main(void) { return x; }' > "$out/p-arg.c"
if "$cc" -c "$out/p-hid.c" -o "$out/p-hid.o" 2>"$out/p-hid.err"; then fail "p-hid.c must be refused"
else has "this visibility attribute is outside the verified subset" < "$out/p-hid.err" \
  && pass "p-hid.c: a pragma inside the specifier hides nothing (Driver.VisAttr)" || fail "p-hid.c: $(head -2 "$out/p-hid.err")"; fi
if "$cc" -c "$out/p-arg.c" -o "$out/p-arg.o" 2>"$out/p-arg.err" && globals "$out/p-arg.o" > "$out/p-arg.g" \
   && gcc -c "$out/p-arg.c" -o "$out/gcc-p-arg.o" 2>/dev/null && globals "$out/gcc-p-arg.o" > "$out/gcc-p-arg.g"; then
  has -x "x GLOBAL HIDDEN DEF" < "$out/p-arg.g" && cmp -s "$out/p-arg.g" "$out/gcc-p-arg.g" \
    && pass "p-arg.c: a lifted pragma in the argument is looked through, x hidden as under gcc" \
    || fail "p-arg.c: lean-cc $(tr '\n' ' ' < "$out/p-arg.g"), gcc $(tr '\n' ' ' < "$out/gcc-p-arg.g")"
else fail "p-arg.c: $(head -2 "$out/p-arg.err")"; fi
# An asm-named hidden declaration (round 6): GCC 11 emits its undefined
# symbol default, the backend would hide it; a unit with an explicit
# hidden and an assembler label is refused (Driver.VisAttr.asmLabels).
printf '%s\n' 'extern int api_value __asm__("real_value") __attribute__((visibility("hidden")));' 'int read_value(void) { return api_value; }' > "$out/asm-hid.c"
if gcc -c "$out/asm-hid.c" -o "$out/gcc-asm-hid.o" && globals "$out/gcc-asm-hid.o" > "$out/gcc-asm-hid.g"; then
  has -x "real_value GLOBAL DEFAULT UND" < "$out/gcc-asm-hid.g" && pass "asm-hid.c: gcc emits the asm-named hidden declaration default" \
    || fail "asm-hid.c: gcc gave $(tr '\n' ' ' < "$out/gcc-asm-hid.g")"
else fail "asm-hid.c: gcc"; fi
if "$cc" -c "$out/asm-hid.c" -o "$out/asm-hid.o" 2>"$out/asm-hid.err"; then fail "asm-hid.c must be refused"
else has "this visibility attribute is outside the verified subset" < "$out/asm-hid.err" \
  && pass "asm-hid.c: a hidden attribute in a unit with an assembler label is refused (Driver.VisAttr)" || fail "asm-hid.c: $(head -2 "$out/asm-hid.err")"; fi
# C23: lean-cc's semantic profiles are C99's and C17's (#473), so no C23 attribute
# reaches compilation: -std=c2x is refused before the unit is read.
# (Driver.VisAttr still reads [[gnu::visibility]] under a C23 dialect,
# DriverTests.visibility_attr_guard, for when C23 is admitted.) gcc's
# meaning of the type position is pinned for that day.
printf '%s\n' '[[gnu::visibility("hidden")]] int x = 3;' 'int main(void) { return x; }' > "$out/c23-h.c"
printf '%s\n' 'int [[gnu::visibility("hidden")]] x;' 'int main(void) { return x; }' > "$out/c23-t.c"
if "$cc" -std=c2x -c "$out/c23-h.c" -o "$out/c23-h.o" 2>"$out/c23-h.err"; then fail "-std=c2x must be refused"
else has "is not supported with C input" < "$out/c23-h.err" \
  && pass "C23: -std=c2x is refused, so no C23 attribute is compiled" || fail "c23-h.c: $(head -2 "$out/c23-h.err")"; fi
if gcc -std=c2x -c "$out/c23-t.c" -o "$out/gcc-c23-t.o" 2>/dev/null && globals "$out/gcc-c23-t.o" > "$out/gcc-c23-t.g"; then
  has -x "x GLOBAL DEFAULT DEF" < "$out/gcc-c23-t.g" && pass "C23: gcc ignores the type-position attribute" \
    || fail "c23-t.c: gcc gave $(tr '\n' ' ' < "$out/gcc-c23-t.g")"
else fail "c23-t.c: gcc"; fi
# typed-only.c: a hidden declaration whose only use is a typed
# initialiser (DriverTests.visibility_typed_only's source): refused by
# Driver.BoolInit.
if "$cc" -c "$src/typed-only.c" -o "$out/typed-only.o" 2>"$out/typed-only.err"; then fail "typed-only.c must be refused"
else has "could convert a pointer to _Bool" < "$out/typed-only.err" \
  && pass "typed-only.c: refused (Driver.BoolInit)" || fail "typed-only.c: $(head -2 "$out/typed-only.err")"; fi
if "$cc" "$src/undef-hidden.c" "$out/foreign.o" -o "$out/uh" 2>"$out/uh.err"; then
  fail "a hidden reference to a foreign definition must be refused"
else has "'foreign_call' is declared with hidden visibility and referred to, but no C unit compiled here defines it" < "$out/uh.err" \
  && pass "a hidden reference no lean-cc unit defines is refused (C.Linked.WF.visDef)" || fail "undef-hidden: $(head -3 "$out/uh.err")"; fi
wc -c < "$results" > /dev/null || { echo "FAIL visibility: the result counter $results cannot be read"; exit 2; }
echo "visibility: $(wc -c < "$results" | tr -d ' ') results"

[ "$nfail" = 0 ]
