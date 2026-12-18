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
pass() { echo "PASS visibility: $1"; }
fail() { echo "FAIL visibility: $1"; nfail=$((nfail + 1)); }
has() { local r; grep -q "$@"; r=$?; cat > /dev/null; return $r; }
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
gcc -O0 -fvisibility=hidden "$src/api.c" "$src/lib.c" "$src/foreign.c" -o "$out/gcc-ref"
[ "$(runrc "$out/gcc-ref")" = 23 ] && pass "gcc -fvisibility=hidden reference exits 23" || fail "gcc reference"
# The host's default link kind (the CI's gcc links PIEs by default):
# GNU ld makes a called hidden definition local in a PIE, which the
# check refuses for now (hiddenLocalized), so the positive links below
# ask for -no-pie, and the default kind is tested for its kind.
if LC_ALL=C readelf -hW "$out/gcc-ref" > "$out/ref.h"; then
  if has -E 'Type:[[:space:]]+DYN' < "$out/ref.h"; then pie_default=1; else pie_default=0; fi
else fail "readelf of the gcc reference"; pie_default=0; fi

# --- The differential: the binding and visibility of every global
#     symbol, defined or not, of lean-cc's object and gcc's, with and
#     without -fvisibility=hidden.
for vis in -fvisibility=hidden -fvisibility=default ""; do
  for f in api lib hidmain hobj; do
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
"$cc" -fvisibility=hidden -c "$src/api.c" -o "$out/api.o"
globals "$out/api.o" | has -x "api GLOBAL DEFAULT DEF" && globals "$out/api.o" | has -x "helper GLOBAL HIDDEN UND" \
  && globals "$out/api.o" | has -x "main GLOBAL HIDDEN DEF" && globals "$out/api.o" | has -x "foreign_call GLOBAL DEFAULT UND" \
  && pass "api.c: LEAN_EXPORT stays default, a hidden declaration and the flag's definitions are hidden, a plain declaration is default" \
  || fail "api.c: the expected visibilities"
globals "$out/lean-hobj.o" | has -x "hx GLOBAL HIDDEN UND" \
  && pass "hobj.c: a hidden object referred to only by an initialiser's address is hidden and undefined" \
  || fail "hobj.c: hx"
# The internal symbols (tagged in lean-cc's objects): local and default,
# with and without the flag, also with a visibility attribute.
for vis in -fvisibility=hidden ""; do
  "$cc" $vis -c "$src/api.c" -o "$out/loc.o" && LC_ALL=C readelf -sW "$out/loc.o" > "$out/loc.txt" \
    || { fail "api.c ${vis:-(no flag)}: the local symbols"; continue; }
  awk '$8 ~ /\.twice2?$/ { print $5, $6 }' "$out/loc.txt" > "$out/loc.g"
  [ "$(sort -u "$out/loc.g")" = "LOCAL DEFAULT" ] && [ "$(wc -l < "$out/loc.g")" = 2 ] \
    && pass "api.c ${vis:-(no flag)}: the internal twice and twice2 are LOCAL DEFAULT" \
    || fail "api.c ${vis:-(no flag)}: internal symbols: $(tr '\n' ' ' < "$out/loc.g")"
done

# --- No direct jmp to a global symbol (GNU as would resolve, and could
#     shorten, one to a hidden global of the same section, so the
#     model's size would be wrong): the emitted assembly at every -O
#     level has none, and the checked links below compare every byte.
for O in -O0 -O2; do
  "$cc" $O -fvisibility=hidden -S "$src/api.c" -o "$out/api$O.s" || { fail "-S $O"; continue; }
  grep -E '^[[:space:]]+jmp[[:space:]]+[^.*[:space:]]' "$out/api$O.s" > "$out/jmp.txt"; rc=$?
  if [ "$rc" = 0 ]; then fail "$O: a jmp to a global symbol: $(head -2 "$out/jmp.txt")"
  elif [ "$rc" = 1 ]; then pass "$O -fvisibility=hidden: no jmp to a global symbol (only to local labels)"
  else fail "$O: grep failed ($rc)"; fi
  # The same code linked and checked byte for byte.
  if "$cc" -fvcc-require-image-check $O -fvisibility=hidden -no-pie "$src/api.c" "$src/lib.c" "$out/foreign.o" \
       -o "$out/exe$O" 2>"$out/exeO.err" && [ ! -s "$out/exeO.err" ] && [ "$(runrc "$out/exe$O")" = 23 ]; then
    pass "$O -fvisibility=hidden -no-pie: the checked link (every byte compared) runs as gcc's (23)"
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
  if LC_ALL=C readelf --dyn-syms -W "$out/exe$mk" > "$out/dyn.txt"; then
    ! has -E ' (helper|counter|tail|inner|outer|main)$' < "$out/dyn.txt" \
      && pass "checked link $mk: no hidden definition in .dynsym" || fail "checked link $mk: a hidden symbol exported"
  else fail "checked link $mk: reading .dynsym"; fi
else fail "checked link $mk: $(head -3 "$out/exe.err")"; fi
# The host's default kind: as -no-pie, or refused as -pie below.
if "$cc" -fvcc-require-image-check -fvisibility=hidden "$src/api.c" "$src/lib.c" "$out/foreign.o" \
     -o "$out/exe-dk" 2>"$out/dk.err"; then
  [ "$pie_default" = 0 ] && [ "$(runrc "$out/exe-dk")" = 23 ] \
    && pass "checked link of the host's default kind (not PIE): runs (23)" || fail "checked link of the default kind (PIE default $pie_default)"
else [ "$pie_default" = 1 ] && has "our units make helper hidden, and the linker made its definition local" < "$out/dk.err" \
  && pass "checked link of the host's default kind (PIE): refused as -pie is" || fail "checked link of the default kind: $(head -3 "$out/dk.err")"; fi
# As a PIE, GNU ld makes a hidden definition that a call refers to (an
# R_X86_64_PLT32, which gcc's code uses too) local, LOCAL DEFAULT: the
# check does not support that yet (hiddenLocalized; issue #245's second
# part, with lld's LOCAL HIDDEN), and refuses the link by name.
if "$cc" -fvcc-require-image-check -fvisibility=hidden -pie "$src/api.c" "$src/lib.c" "$out/foreign.o" \
     -o "$out/exe-pie" 2>"$out/pie.err"; then
  fail "checked link -pie: a hidden definition GNU ld made local must be refused for now"
else has "our units make helper hidden, and the linker made its definition local" < "$out/pie.err" \
  && pass "checked link -pie: a hidden definition GNU ld made local is refused by name (not supported yet)" \
  || fail "checked link -pie: $(head -3 "$out/pie.err")"; fi
# Without the flag: helper hidden by its attribute only.
"$cc" -fvcc-require-image-check -no-pie "$src/api.c" "$src/lib.c" "$out/foreign.o" -o "$out/exe-nf" 2>"$out/nf.err" \
  && [ ! -s "$out/nf.err" ] && [ "$(runrc "$out/exe-nf")" = 23 ] \
  && globals "$out/exe-nf" | has -x "main GLOBAL DEFAULT DEF" \
  && pass "checked link without the flag: main default, runs (23)" || fail "checked link without the flag: $(head -3 "$out/nf.err")"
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
# --export-dynamic: GNU ld exports no hidden definition, and makes each
# local (refused for now, as for -pie); a default one is exported and
# refused (dynExport), as before.
if "$cc" -fvcc-require-image-check -fvisibility=hidden -no-pie -Wl,--export-dynamic "$src/hidmain.c" "$src/lib.c" -o "$out/xd" 2>"$out/xd.err"; then
  fail "--export-dynamic, hidden: a hidden definition GNU ld made local must be refused for now"
else has "our units make helper hidden, and the linker made its definition local" < "$out/xd.err" \
  && pass "--export-dynamic, hidden: the definitions GNU ld made local are refused by name" \
  || fail "--export-dynamic, hidden: $(head -3 "$out/xd.err")"; fi
if "$cc" -fvcc-require-image-check -no-pie -Wl,--export-dynamic "$src/hidmain.c" "$src/lib.c" -o "$out/xd2" 2>"$out/xd2.err"; then
  fail "--export-dynamic: a default definition exported must be refused"
else has "dynamic symbol table" < "$out/xd2.err" && pass "--export-dynamic: an exported default definition is refused" \
  || fail "--export-dynamic, default: $(head -3 "$out/xd2.err")"; fi

# --- A foreign object that makes our default api hidden: refused.
if "$cc" -fvcc-require-image-check -fvisibility=hidden -no-pie "$src/api.c" "$src/lib.c" "$out/foreign.o" "$out/hider.o" \
     -o "$out/hid" 2>"$out/hid.err"; then fail "a foreign hidden reference to our default api must be refused"
else has "our symbol api has visibility 2 in the image, not 0" < "$out/hid.err" \
  && pass "a foreign object that makes our default definition hidden is refused (visProblems)" \
  || fail "foreign hider: $(head -3 "$out/hid.err")"; fi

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

# --- Refusals: protected and internal (flag and attribute), and a
#     hidden reference no lean-cc unit defines.
for v in protected internal; do
  if "$cc" -fvisibility=$v -c "$src/lib.c" -o "$out/v.o" 2>"$out/v.err"; then fail "-fvisibility=$v must be refused"
  else has "'-fvisibility=$v' is not supported" < "$out/v.err" && pass "-fvisibility=$v is refused" \
    || fail "-fvisibility=$v: $(head -2 "$out/v.err")"; fi
  if "$cc" -c "$src/$v.c" -o "$out/v.o" 2>"$out/va.err"; then fail "visibility(\"$v\") must be refused"
  else has "a visibility other than default or hidden" < "$out/va.err" && pass "visibility(\"$v\") is refused (slice.attribute)" \
    || fail "visibility(\"$v\"): $(head -2 "$out/va.err")"; fi
done
if "$cc" "$src/undef-hidden.c" "$out/foreign.o" -o "$out/uh" 2>"$out/uh.err"; then
  fail "a hidden reference to a foreign definition must be refused"
else has "'foreign_call' is declared with hidden visibility and referred to, but no C unit compiled here defines it" < "$out/uh.err" \
  && pass "a hidden reference no lean-cc unit defines is refused (C.Linked.WF.visDef)" || fail "undef-hidden: $(head -3 "$out/uh.err")"; fi

[ "$nfail" = 0 ]
