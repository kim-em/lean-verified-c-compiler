#!/usr/bin/env bash
# Debug information in the driver (M11 D1b3a; docs/design/HARDENING.md,
# *D: debug information*; docs/DRIVER.md, *Line tables*): lean-cc -g.
#
# * levels and versions: each combination of -g, -gN, -ggdbN, -gdwarf
#   and -gdwarf-N (and -g0 among them, last or first) gives gcc's level
#   (gcc's DIEs; the unit record's debug field here) and gcc's DWARF
#   version in .debug_info and .debug_line, or, at level 0, no debug
#   section, as gcc does (readelf);
# * level 3 refused, also when a later bare -g, -ggdb or -gdwarf[-N]
#   leaves it 3 (macro information);
# * the -g modifiers at -g: each positive one refused, at -g0 accepted;
#   each negative one accepted with the assembly unchanged, and each
#   object, assembled under it, shown to lack every feature a negative
#   modifier turns off (readelf, the section headers); the last of a
#   family wins;
# * -fdebug-prefix-map= refused at -g (until D1b3b), accepted at -g0;
# * the records: a -g unit and a -g0 unit linked by a checked link and
#   checked again by --check-image; each refused when its record's
#   setting is switched between level 0 and a level above it (the only
#   change the replayed assembly shows: the level and the version within
#   one setting do not change it), and a debug word that is not one
#   refused at the decode;
# * glibc's backtrace() through -g frames (tests/unwind/chain.c);
# * gdb: a breakpoint by line and a backtrace naming file and line
#   through compiled frames, at -O0 (gcc -g's frames and lines) and -O1.
#   Without gdb these skip, with the reason, except under CI (CI set),
#   where they fail: the hosted workflow installs gdb.
#
# Run by tests/run.sh --only debug.
set -uo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
src="$root/tests/debug"
out="$root/tests/out/debug"
rm -rf "$out"; mkdir -p "$out"
nfail=0; nres=0
pass() { echo "PASS debug: $1"; nres=$((nres + 1)); }
fail() { echo "FAIL debug: $1"; nfail=$((nfail + 1)); nres=$((nres + 1)); }
# A SKIP is a result line too: tests/run.sh's sub_harness counts it.
skip() { echo "SKIP debug: $1"; nres=$((nres + 1)); }
trailer() { echo "debug: $nres results"; }
# has GREP-ARGS: grep -q of standard input that reads all of it (#58).
has() { local r; grep -q "$@"; r=$?; cat > /dev/null; return $r; }
cc="$root/.lake/build/bin/lean-cc"
[ -x "$cc" ] || { fail "no lean-cc at $cc (lake build first)"; trailer; exit 1; }
# The fixtures are compiled from a copy, by relative name, so that the
# file table and gdb name them as calls.c and main.c.
cp "$src/calls.c" "$src/main.c" "$src/glibc-bt.c" "$root/tests/unwind/chain.c" "$out/"
cd "$out" || exit 1

# secs OBJ: OBJ's sections, one "NAME FLAGS" per line (FLAGS the
# section's sh_flags in hex), read from its ELF section headers; fails
# unless OBJ is an ELF64 little-endian file whose headers it can read.
secs() {
  python3 -I -c 'import struct, sys
b = open(sys.argv[1], "rb").read()
assert b[:4] == b"\x7fELF" and b[4] == 2 and b[5] == 1
shoff, = struct.unpack_from("<Q", b, 0x28)
shentsize, shnum, shstrndx = struct.unpack_from("<HHH", b, 0x3a)
assert shoff and shnum and shoff + shnum * shentsize <= len(b)
sh = [struct.unpack_from("<IIQQQQ", b, shoff + k * shentsize) for k in range(shnum)]
strs = sh[shstrndx][4]
for h in sh:
    print(b[strs + h[0]:b.index(b"\0", strs + h[0])].decode(), "%x" % h[2])' "$1"
}
# dbgsecs OBJ: the number of OBJ's debug sections; fails as secs does.
dbgsecs() { local t; t=$(secs "$1") || return 1; grep -cE '^\.(z?debug|gnu_debug)' <<< "$t" || :; }
# The DWARF version of an object's first compilation unit, and of its
# first line program; empty when it has none.
# Each fails if readelf does.
civer() { local t; t=$(LC_ALL=C readelf --debug-dump=info "$1" 2>/dev/null) || return 1; awk '/^ +Version:/ { print $2; exit }' <<< "$t"; }
lnver() { local t; t=$(LC_ALL=C readelf --debug-dump=rawline "$1" 2>/dev/null) || return 1; awk '/^ +DWARF Version:/ { print $3; exit }' <<< "$t"; }
# crow OBJ: whether OBJ's decoded line table has a row of calls.c.
crow() { local t; t=$(LC_ALL=C readelf --debug-dump=decodedline "$1" 2>/dev/null) || return 1; grep -qE '^calls\.c +[0-9]+ ' <<< "$t"; }
# field12 OBJ: the debug field of OBJ's one unit record; fails without one.
field12() {
  python3 -I -c 'import sys
b = open(sys.argv[1], "rb").read()
assert b.count(b"vcc-unit-7\0") == 1
fs = b[b.index(b"vcc-unit-7\0"):].split(b"\0")
assert len(fs) > 16
print(fs[12].decode())' "$1"
}
# gcclevel OBJ: gcc's level for calls.c's object, 1 or 2: level 1 has no
# parameter DIEs (GCC 11.5's -g1 omits local variables and parameters).
gcclevel() {
  local t; t=$(LC_ALL=C readelf --debug-dump=info "$1") || return 1
  if grep -q DW_TAG_formal_parameter <<< "$t"; then echo 2; else echo 1; fi
}

# --- Levels and versions, against gcc 11.5. LEVEL is the level the row
#     gives (as gcc's DIEs show it, and as lean-cc's unit record names
#     it), VERSION the DWARF version, "-" for no debug information. The
#     first row has no flags (the default).
while IFS='|' read -r flags level want; do
  [ -n "$level" ] || continue
  read -r -a fl <<< "$flags"
  rm -f lv.o lv-gcc.o
  if ! "$cc" "${fl[@]}" -c calls.c -o lv.o 2> lv.err; then fail "levels: '$flags': lean-cc refused it: $(head -1 lv.err)"; continue; fi
  gcc "${fl[@]}" -c calls.c -o lv-gcc.o 2> lv.err || { fail "levels: '$flags': gcc: $(head -1 lv.err)"; continue; }
  if ! nl=$(dbgsecs lv.o) || ! ng=$(dbgsecs lv-gcc.o) || ! f12=$(field12 lv.o); then fail "levels: '$flags': an object or its record cannot be read"; continue; fi
  if [ "$want" = - ]; then
    if [ "$nl" = 0 ] && [ "$ng" = 0 ] && [ -z "$f12" ]; then pass "levels: '$flags': no debug section and no debug setting recorded, as gcc has none"
    else fail "levels: '$flags': debug sections ($nl here, $ng gcc's) or a debug field '$f12', expected none"; fi
    continue
  fi
  if ! l="$(civer lv.o)/$(lnver lv.o)" || ! g="$(civer lv-gcc.o)/$(lnver lv-gcc.o)" || ! gl=$(gcclevel lv-gcc.o); then
    fail "levels: '$flags': readelf cannot read an object"; continue
  fi
  if [ "$l" = "$want/$want" ] && [ "$g" = "$want/$want" ] && [ "$gl" = "$level" ] && [ "$f12" = "g$level:$want" ] && crow lv.o; then
    pass "levels: '$flags': level $level (gcc's DIEs, the record's g$level:$want), DWARF $want in .debug_info and .debug_line, as gcc's, with calls.c's rows"
  else fail "levels: '$flags': versions (info/line) $l here, $g gcc's, gcc's level $gl, record '$f12'; expected level $level, $want/$want"; fi
done <<'EOF'
|0|-
-g|2|5
-g1|1|5
-g2|2|5
-ggdb|2|5
-ggdb1|1|5
-ggdb2|2|5
-gdwarf|2|5
-gdwarf-2|2|2
-gdwarf-3|2|3
-gdwarf-4|2|4
-gdwarf-5|2|5
-g1 -g|2|5
-g1 -ggdb|2|5
-g2 -g1|1|5
-g1 -gdwarf-4|2|4
-gdwarf-4 -g0|0|-
-g0 -gdwarf-4|2|4
-gdwarf-4 -g0 -g|2|4
-gdwarf-4 -g0 -ggdb|2|4
-gdwarf-4 -gdwarf|2|4
-gdwarf-3 -g1|1|3
-gdwarf-2 -gdwarf-4|2|4
-gdwarf-4 -gdwarf-2|2|2
-g -g0|0|-
-g0|0|-
-ggdb0|0|-
EOF

# A unit without code (data alone) at -g records the setting and has no
# rows and no debug section; its pre-note assembly is -g0's.
printf 'int datum = 3;\nextern int other;\n' > data.c
if "$cc" -g -c data.c -o dg.o 2> lv.err && "$cc" -g -S data.c -o dg.s 2>> lv.err && "$cc" -g0 -S data.c -o d0.s 2>> lv.err \
   && f=$(field12 dg.o) && n=$(dbgsecs dg.o) && [ "$f" = g2:5 ] && [ "$n" = 0 ] \
   && has 'datum' < dg.s && has '.note.vcc.unit' < dg.s && has 'datum' < d0.s && has '.note.vcc.unit' < d0.s \
   && pg=$(sed '/\.note\.vcc\.unit/,$d' dg.s) && p0=$(sed '/\.note\.vcc\.unit/,$d' d0.s) && [ -n "$pg" ] && [ "$pg" = "$p0" ]; then
  pass "levels: a unit without code at -g records g2:5, has no debug section, and its assembly before the note is -g0's"
else fail "levels: the unit without code at -g: '${f:-?}', ${n:-?} debug sections: $(head -1 lv.err)"; fi

# --- Refused: level 3, which a later bare -g, -ggdb, -gdwarf or
#     -gdwarf-N does not lower (gcc keeps its macro information).
for flags in -g3 -ggdb3 "-g3 -g" "-g3 -ggdb" "-g3 -gdwarf" "-g3 -gdwarf-4" "-g1 -g3"; do
  rm -f rf.o
  read -r -a fl <<< "$flags"
  if "$cc" "${fl[@]}" -c calls.c -o rf.o 2> rf.err; then fail "refused: '$flags' was accepted"
  elif grep -qF "lean-cc: '-g3' is not supported" rf.err && [ ! -e rf.o ]; then pass "refused: '$flags' (level 3: macro information), no object"
  else fail "refused: '$flags': $(head -1 rf.err)"; fi
done

# --- The modifiers. Positive: refused at -g, by name; accepted at -g0.
for m in -gcolumn-info -gstrict-dwarf -grecord-gcc-switches -gstatement-frontiers -gvariable-location-views \
         -ginline-points -gas-locview-support -gz -gz=zlib; do
  rm -f md.o md1.o md0.o
  if "$cc" -g "$m" -c calls.c -o md.o 2> md.err || "$cc" -g1 "$m" -c calls.c -o md1.o 2> md1.err; then fail "modifiers: -g or -g1 $m was accepted"
  elif has "lean-cc: '$m' is not supported" < md.err && has "lean-cc: '$m' is not supported" < md1.err && [ ! -e md.o ] && [ ! -e md1.o ]; then
    if "$cc" -g0 "$m" -c calls.c -o md0.o 2> md.err && n=$(dbgsecs md0.o) && [ "$n" = 0 ]; then pass "modifiers: $m refused at -g and -g1, accepted at -g0 (no debug section)"
    else fail "modifiers: $m at -g0: $(head -1 md.err)"; fi
  else fail "modifiers: -g $m: $(head -1 md.err)"; fi
done
# lacks S OBJ: why the assembly S and its object OBJ are not free of every
# feature a negative modifier turns off (columns, views, inline points,
# pubnames, split units, recorded switches, compression); empty when
# they are. Fails if OBJ cannot be read.
lacks() {
  local s=$1 o=$2 why= sec info line
  sec=$(secs "$o") && info=$(LC_ALL=C readelf --debug-dump=info "$o") && line=$(LC_ALL=C readelf --debug-dump=rawline "$o") || return 1
  [ -n "$info" ] && [ -n "$line" ] || return 1
  { [ "$(grep -c '^\s*\.loc ' "$s")" -gt 0 ] && ! grep -E '^\s*\.loc ' "$s" | has -vE '^\s*\.loc [0-9]+ [0-9]+ 0$'; } || why="$why; a .loc with a column or view (or none)"
  ! grep -qE 'Set column to [1-9]' <<< "$line" || why="$why; a column in .debug_line"
  ! grep -qE '^\.debug_(loclists|loc|rnglists|ranges|pubnames|pubtypes|gnu_pubnames|gnu_pubtypes|names|macro|macinfo) ' <<< "$sec" || why="$why; a location, range, pubnames or macro section"
  ! grep -qE '\.dwo |^\.zdebug' <<< "$sec" || why="$why; a split or zlib-gnu section"
  # SHF_COMPRESSED is 0x800.
  local n f
  while read -r n f; do
    case $n in .debug*) (( 0x$f & 0x800 )) && why="$why; a compressed debug section ($n)" ;; esac
  done <<< "$sec"
  ! grep -qE 'DW_AT_dwo_name|DW_AT_GNU_dwo_name|DW_TAG_skeleton_unit|DW_TAG_inlined_subroutine|DW_AT_entry_pc|DW_AT_GNU_entry_view|DW_AT_call_' <<< "$info" || why="$why; split, inline-point or view attributes"
  { grep -E 'DW_AT_producer' <<< "$info" | has 'GNU AS' && ! grep -E 'DW_AT_producer' <<< "$info" | has -E ' -[a-zA-Z]'; } || why="$why; a producer with recorded switches"
  echo "${why#; }"
}
# Negative: accepted at -g, the assembly the plain -g assembly, and each
# object (assembled by the driver under the modifier) without the
# features, and with -gno-strict-dwarf and -gno-statement-frontiers the
# plain -g object itself.
if "$cc" -g -S calls.c -o plain.s 2> md.err && "$cc" -g -c calls.c -o plain.o 2>> md.err && pw=$(lacks plain.s plain.o) && [ -z "$pw" ]; then
  pass "modifiers: the plain -g output has no column, view, inline point, pubnames, split unit, recorded switch or compression"
  for m in -gno-column-info -gno-strict-dwarf -gno-record-gcc-switches -gno-statement-frontiers \
           -gno-variable-location-views -gno-inline-points -gno-as-locview-support -gno-pubnames -gno-gnu-pubnames \
           -gno-split-dwarf -gz=none; do
    rm -f neg.s neg.o ./*.dwo
    rm -f neg0.o
    if "$cc" -g "$m" -S calls.c -o neg.s 2> md.err && cmp -s neg.s plain.s && "$cc" -g "$m" -c calls.c -o neg.o 2>> md.err \
       && "$cc" -g0 "$m" -c calls.c -o neg0.o 2>> md.err && n0=$(dbgsecs neg0.o) && [ "$n0" = 0 ] \
       && w=$(lacks neg.s neg.o) && [ -z "$w" ] && ! ls ./*.dwo > /dev/null 2>&1 \
       && { case $m in -gno-strict-dwarf|-gno-statement-frontiers) cmp -s neg.o plain.o ;; *) true ;; esac; }; then
      pass "modifiers: -g $m accepted (and at -g0), the assembly -g's, its object without the features$(case $m in -gno-strict-dwarf|-gno-statement-frontiers) echo ", and the -g object itself" ;; esac)"
    else fail "modifiers: -g $m: $(head -1 md.err) ${w:-} $(cmp neg.s plain.s 2>&1 | head -1)"; fi
  done
else fail "modifiers: the plain -g compile, or its output has '${pw:-}': $(head -1 md.err)"; fi
# The last of a family wins.
if "$cc" -g -gcolumn-info -gno-column-info -c calls.c -o lw.o 2> lw.err && "$cc" -g -gz -gz=none -c calls.c -o lw.o 2>> lw.err; then
  pass "modifiers: a positive modifier undone by a later negative one is accepted"
else fail "modifiers: last wins: $(head -1 lw.err)"; fi
if ! "$cc" -g -gno-column-info -gcolumn-info -c calls.c -o lw.o 2> lw.err && grep -qF "'-gcolumn-info' is not supported" lw.err; then
  pass "modifiers: a negative modifier undone by a later positive one is refused"
else fail "modifiers: -gno-column-info -gcolumn-info was accepted or refused otherwise: $(head -1 lw.err)"; fi

# --- -fdebug-prefix-map=: refused at -g (the names are not mapped yet,
#     D1b3b), accepted at -g0.
rm -f pm.o
if ! "$cc" -g -fdebug-prefix-map="$out"=/src -c calls.c -o pm.o 2> pm.err && [ ! -e pm.o ] \
   && ! "$cc" -g1 -fdebug-prefix-map="$out"=/src -c calls.c -o pm.o 2> pm1.err && [ ! -e pm.o ] \
   && has "'-fdebug-prefix-map=$out=/src' is not supported" < pm.err && has "'-fdebug-prefix-map=$out=/src' is not supported" < pm1.err; then
  if "$cc" -g0 -fdebug-prefix-map="$out"=/src -c calls.c -o pm.o 2> pm.err; then pass "-fdebug-prefix-map=: refused at -g and -g1, accepted at -g0"
  else fail "-fdebug-prefix-map= at -g0: $(head -1 pm.err)"; fi
else fail "-fdebug-prefix-map= at -g: accepted or refused otherwise: $(head -1 pm.err)"; fi

# --- The entry points without line rows refuse -g (their option lists
#     have no debug setting); -fsyntax-only, which emits nothing, takes
#     -g and -fdebug-prefix-map= both.
# --emit-c-unit's control: the same arguments without -g succeed.
if "$cc" --emit-c-unit=calls.c -o ec.s 2> ep.err && [ -s ec.s ]; then pass "entry points: --emit-c-unit=calls.c -o ec.s (the control) is accepted"
else fail "entry points: the --emit-c-unit control: $(head -1 ep.err)"; fi
for c in "--emit-c-unit=calls.c -g -o ec.s|--emit-c-unit=FILE takes only" \
         "--compile-frozen -g --ast=x.json|'-g' is not an option of a frozen compile" \
         "--check-image=nosuch -g --c-unit=calls.c|'-g' is not an option of --check-image"; do
  IFS='|' read -r args msg <<< "$c"; read -r -a a <<< "$args"
  if "$cc" "${a[@]}" > ep.out 2> ep.err; then fail "entry points: '$args' was accepted"
  elif grep -qF -- "$msg" ep.err; then pass "entry points: '$args' is refused ($msg)"
  else fail "entry points: '$args': $(head -1 ep.err)"; fi
done
if "$cc" -fsyntax-only -g -fdebug-prefix-map=/a=/b calls.c 2> ep.err; then pass "entry points: -fsyntax-only -g -fdebug-prefix-map= is accepted (nothing is emitted)"
else fail "entry points: -fsyntax-only -g: $(head -1 ep.err)"; fi
if "$cc" -fsyntax-only -g -gcolumn-info calls.c 2> ep.err; then pass "entry points: -fsyntax-only -g -gcolumn-info is accepted (nothing is emitted)"
else fail "entry points: -fsyntax-only -g -gcolumn-info: $(head -1 ep.err)"; fi

# --- The records: a -g unit (calls.c, level 2 at DWARF 4) and a -g0 one
#     (main.c), linked with the image check required, run, and checked
#     again by --check-image.
# retag IN.s OUT.s WORD: IN.s's unit note with its debug field (field 12)
# WORD, the rest as it was (the hash too: it is of the text before the note).
retag() {
  python3 -I - "$1" "$2" "$3" <<'PY'
import re, sys
t = open(sys.argv[1]).read()
m = re.search(r"\n\t\.section \.note\.vcc\.unit,\"\",@note\n\t\.balign 4\n\t\.long 4\n\t\.long (\d+)\n\t\.long 1\n\t\.byte 86, 67, 67, 0\n((?:\t\.byte [0-9, ]+\n)+)\t\.balign 4\n", t)
assert m and t.count(".note.vcc.unit") == 1, "no single unit note"
d = bytes(int(x) for l in m.group(2).splitlines() for x in l.split(" ", 1)[1].split(", "))
assert len(d) == int(m.group(1))
fs = d.split(b"\0")
assert fs[0] == b"vcc-unit-7" and fs[-1] == b"" and len(fs) - 1 == 16 + int(fs[15]), fs[:16]
fs[12] = sys.argv[3].encode()
d = b"\0".join(fs)
rows = "".join("\t.byte " + ", ".join(str(x) for x in d[k:k + 16]) + "\n" for k in range(0, len(d), 16))
note = "\n\t.section .note.vcc.unit,\"\",@note\n\t.balign 4\n\t.long 4\n\t.long %d\n\t.long 1\n\t.byte 86, 67, 67, 0\n%s\t.balign 4\n" % (len(d), rows)
open(sys.argv[2], "w").write(t[:m.start()] + note + t[m.end():])
PY
}
if "$cc" -g -gdwarf-4 -c calls.c -o rc-g.o 2> rc.err && "$cc" -g0 -c main.c -o rc-0.o 2>> rc.err \
   && "$cc" -g -gdwarf-4 -S calls.c -o rc-g.s 2>> rc.err && "$cc" -g0 -S main.c -o rc-0.s 2>> rc.err; then
  if fg=$(field12 rc-g.o) && f0=$(field12 rc-0.o) && n0=$(dbgsecs rc-0.o) \
     && v=$(civer rc-g.o) && [ "$fg" = g2:4 ] && [ -z "$f0" ] && [ "$v" = 4 ] && [ "$n0" = 0 ]; then
    pass "records: the -g -gdwarf-4 unit records g2:4 and has DWARF 4; the -g0 unit records nothing and has no debug section"
  else fail "records: the debug fields are '${fg-?}' and '${f0-?}', or an object cannot be read"; fi
  rm -f rc-app
  if "$cc" -fvcc-require-image-check rc-g.o rc-0.o -o rc-app 2> rc.err && ./rc-app && "$cc" --check-image=rc-app 2>> rc.err; then
    pass "records: the -g and -g0 units replay in the checked link, run, and pass --check-image"
  else fail "records: the checked link or --check-image of the -g and -g0 units: $(head -2 rc.err)"; fi
  # The control: the note rewritten with its own field, then assembled
  # as the driver assembles each (--gdwarf-4 for the -g unit), is accepted.
  rm -f rc-app
  if retag rc-g.s rc-gc.s g2:4 && as --gdwarf-4 -o rc-gc.o rc-gc.s 2> rc.err && retag rc-0.s rc-0c.s "" && as -o rc-0c.o rc-0c.s 2>> rc.err \
     && "$cc" -fvcc-require-image-check rc-gc.o rc-0c.o -o rc-app 2>> rc.err && ./rc-app; then
    pass "records: the control (each note rewritten unchanged and assembled) links checked"
  else fail "records: the control: $(head -2 rc.err)"; fi
  # Each unit's setting changed: the replay compiles other assembly.
  for c in "rc-g.s|g2:4||--gdwarf-4|the -g unit recorded at level 0" "rc-0.s||g2:5||the -g0 unit recorded at -g"; do
    IFS='|' read -r s _ w aopt what <<< "$c"
    rm -f rc-app rc-t.o
    # shellcheck disable=SC2086
    if retag "$s" rc-t.s "$w" && as $aopt -o rc-t.o rc-t.s 2> rc.err; then
      if [ "$s" = rc-g.s ]; then set -- rc-t.o rc-0.o; else set -- rc-g.o rc-t.o; fi
      if "$cc" -fvcc-require-image-check "$@" -o rc-app 2> rc.err; then fail "records: $what: the checked link accepted it"
      elif grep -qF "recompiles to other assembly than its object's" rc.err && [ ! -e rc-app ]; then pass "records: $what: the checked link refuses it, nothing published"
      else fail "records: $what: refused otherwise: $(head -2 rc.err)"; fi
    else fail "records: $what: the rewrite: $(head -2 rc.err)"; fi
  done
  # A debug word that is not one (level 3) is refused at the decode.
  rm -f rc-app
  if retag rc-g.s rc-t.s g3:4 && as --gdwarf-4 -o rc-t.o rc-t.s 2> rc.err; then
    if ! "$cc" -fvcc-require-image-check rc-t.o rc-0.o -o rc-app 2> rc.err && grep -qF "debug field" rc.err && [ ! -e rc-app ]; then
      pass "records: a debug field g3:4 is refused as not a debug setting"
    else fail "records: the g3:4 record: $(head -2 rc.err)"; fi
  else fail "records: the g3:4 rewrite: $(head -2 rc.err)"; fi
else fail "records: the compiles: $(head -2 rc.err)"; fi

# --- glibc's backtrace() through -g frames: h g f top main, each
#     return address in the function the symbol table says.
if gcc -O0 -c glibc-bt.c -o glibc-bt.o 2> bt.err; then
  for lvl in -O0 -O1; do
    rm -f gbt
    if "$cc" $lvl -g -no-pie -fvcc-require-image-check chain.c glibc-bt.o -o gbt 2> bt.err && timeout 20 ./gbt > gbt.txt \
       && names=$(python3 -I - gbt gbt.txt <<'PY'
import subprocess, sys
syms = []
for l in subprocess.run(["nm", "-S", "--defined-only", sys.argv[1]], capture_output=True, text=True, check=True).stdout.splitlines():
    f = l.split()
    if len(f) == 4 and f[2] in "Tt": syms.append((int(f[0], 16), int(f[1], 16), f[3]))
out = []
for l in open(sys.argv[2]).read().split():
    a = int(l, 16) - 1
    n = [s[2] for s in syms if s[0] <= a < s[0] + s[1]]
    out.append(n[0] if len(n) == 1 else "?")
print(" ".join(out[:5]))
PY
       ) && [ "$names" = "h g f top main" ]; then
      pass "backtrace(): through lean-cc $lvl -g frames, h g f top main"
    else fail "backtrace(): $lvl -g: '${names:-}' $(head -2 bt.err)"; fi
  done
else fail "backtrace(): gcc: $(head -1 bt.err)"; fi

# --- gdb: a breakpoint by line in h (calls.c:6) and the backtrace from
#     it, through f and g, to main. Frames are compared as "NAME FILE:LINE"
#     ("?? ?" for a frame gdb names otherwise); the stop must be reported
#     at calls.c:6.
frames() {  # frames PROG: the backtrace at calls.c:6, one frame per line; fails if gdb does or the stop is elsewhere
  timeout 60 gdb -nx -batch -ex 'set debuginfod enabled off' -ex 'break calls.c:6' -ex run -ex bt "$1" > "$1.gdb" 2>&1 || return 1
  python3 -I - "$1.gdb" <<'PY'
import os, re, sys
t = open(sys.argv[1]).read().splitlines()
stop = [l for l in t if l.startswith("Breakpoint 1, ")]
assert len(stop) == 1 and re.search(r" at (\S*/)?calls\.c:6$", stop[0]), stop
n = 0
for l in t:
    f = re.match(r"#(\d+)\s", l)
    if not f: continue
    assert int(f.group(1)) == n, l
    n += 1
    m = re.match(r"#\d+\s+(?:0x[0-9a-f]+ in )?(\w+) \(.*\) at (\S+):(\d+)$", l)
    print((m.group(1) + " " + os.path.basename(m.group(2)) + ":" + m.group(3)) if m else "?? ?")
assert n > 0
PY
}
# The breakpoint's line, then each call's: g's of h on line 10, f's of g
# on 14, main's of f on line 4 of main.c.
want_frames="h calls.c:6,g calls.c:10,f calls.c:14,main main.c:4,"
if ! command -v gdb > /dev/null; then
  if [[ -v CI ]]; then fail "gdb: not installed, and CI is set (the hosted workflow installs it)"
  else skip "gdb: not installed (the hosted workflow installs it; under CI its absence fails)"; fi
else
  if gcc -g -O0 calls.c main.c -o gdb-gcc 2> gd.err && frames gdb-gcc > gdb-gcc.fr \
     && [ "$(tr '\n' ',' < gdb-gcc.fr)" = "$want_frames" ]; then
    for lvl in -O0 -O1; do
      rm -f "gdb$lvl"
      if "$cc" $lvl -g -fvcc-require-image-check calls.c main.c -o "gdb$lvl" 2> gd.err && frames "gdb$lvl" > "gdb$lvl.fr"; then
        if [ "$(tr '\n' ',' < "gdb$lvl.fr")" = "$want_frames" ]; then
          pass "gdb: $lvl: break calls.c:6 stops in h at calls.c:6, and bt names gcc -g -O0's frames and lines ($want_frames)"
        else fail "gdb: $lvl: frames '$(tr '\n' ',' < "gdb$lvl.fr")', expected '$want_frames': $(head -3 "gdb$lvl.gdb" | tr '\n' ' ')"; fi
      else fail "gdb: $lvl: the build, gdb, or the stop: $(head -2 gd.err) $(grep -m1 '^Breakpoint 1, ' "gdb$lvl.gdb" 2>/dev/null)"; fi
    done
  else fail "gdb: the gcc -g control: frames '$(tr '\n' ',' < gdb-gcc.fr 2>/dev/null)' $(head -3 gdb-gcc.gdb 2>/dev/null | tr '\n' ' ')"; fi
fi

trailer
[ "$nfail" -eq 0 ]
