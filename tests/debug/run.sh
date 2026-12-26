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
# * -fdebug-prefix-map= (D1b3b): one source in two roots under a map of
#   each gives byte-identical debug sections naming neither root, at
#   DWARF 5 and 4; overlapping, reversed and chained maps give gcc's names
#   and directory; the compilation directory is the mapped physical one
#   from a symbolic link and with PWD=$cwd/.; the refusals (a directory
#   with '=', a map to under itself, a mapped name under it); -S then the
#   documented assembly gives -c's sections, and the DWARF 5 .s's .file 0
#   line is what the replay of its record gives; a unit under a map links
#   checked, and its note without the maps is refused;
# * the records: a -g unit and a -g0 unit linked by a checked link and
#   checked again by --check-image; each refused when its record's
#   setting is switched between level 0 and a level above it (the only
#   change the replayed assembly shows: the level and the version within
#   one setting do not change it), and a debug word that is not one
#   refused at the decode;
# * the debug-section read-back (D1b3b-ii): each C input's compilation
#   unit and DWARF version against its record at the checked link (an
#   object, an ld -r object, an archive member) and the image's at
#   --check-image; refused: -S output assembled at another version or
#   with none given, a -g0 unit's .s assembled with --gdwarf-5, stripped
#   and compressed inputs, a compressed image; a --strip-debug link
#   reported as delivering none;
# * the line rows read back (D2e0): each unit's line program holds its
#   model rows, at the checked link and at --check-image; refused, in an
#   object and in an image: a row's line, a row's address, the code's
#   end, a file's name and default_is_stmt each changed; at -O0 and
#   -O2, DWARF 5 to 2, each object's rows are exactly its .loc lines
#   (GNU as adds none of its own), and the objects' checked link and the
#   image's --check-image pass, also when the first row's file is not 1;
#   the file entries and directory 0 the
#   check expects are GNU as's, over a table of path shapes;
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
# The replay tool of the .file 0 case (tests/lean/LineRows.lean), not a
# default target: built here, as tests/lines/run.sh builds it.
rows="$root/.lake/build/bin/vcc-line-rows"
if ! (cd "$root" && lake build vcc-line-rows > "$out/rows-build.log" 2>&1) || [ ! -x "$rows" ]; then
  fail "build vcc-line-rows: $(tail -3 "$out/rows-build.log")"; trailer; exit 1
fi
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
assert b.count(b"vcc-unit-10\0") == 1
fs = b[b.index(b"vcc-unit-10\0"):].split(b"\0")
assert len(fs) > 19
print(fs[13].decode())' "$1"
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

# --- -fdebug-prefix-map= (D1b3b): the compiler maps every name it
#     writes, as GCC 11.5 does, and the assembler gets one rule, for the
#     compilation directory, with PWD the physical working directory.
# dbgsums OBJ: "NAME SHA256" of each of OBJ's debug sections and their
# relocations (.debug_*, .rela.debug_*), by name; with a second argument
# STR, fails if any of them contains STR. Fails if OBJ cannot be read.
dbgsums() {
  python3 -I -c 'import hashlib, struct, sys
b = open(sys.argv[1], "rb").read()
assert b[:4] == b"\x7fELF" and b[4] == 2 and b[5] == 1
shoff, = struct.unpack_from("<Q", b, 0x28)
shentsize, shnum, shstrndx = struct.unpack_from("<HHH", b, 0x3a)
sh = [struct.unpack_from("<IIQQQQ", b, shoff + k * shentsize) for k in range(shnum)]
strs = sh[shstrndx][4]
out = []
for h in sh:
    n = b[strs + h[0]:b.index(b"\0", strs + h[0])].decode()
    if n.startswith(".debug") or n.startswith(".rela.debug"):
        d = b[h[4]:h[4] + h[5]] if h[1] != 8 else b""
        if len(sys.argv) > 2: assert sys.argv[2].encode() not in d, n
        out.append("%s %s" % (n, hashlib.sha256(d).hexdigest()))
assert out
print("\n".join(sorted(out)))' "$@"
}
# dwname OBJ: the first compilation unit's DW_AT_name and DW_AT_comp_dir,
# then (DWARF 5) the line table's directory 0, one per line.
dwname() {
  local t l; t=$(LC_ALL=C readelf --debug-dump=info "$1" 2>/dev/null) || return 1
  l=$(LC_ALL=C readelf --debug-dump=line "$1" 2>/dev/null) || return 1
  # Each value is what follows readelf's field and form prefix (up to the
  # first ': ' after the attribute name, or after "offset: N): " in
  # the directory table), kept whole even if it holds ': ' itself.
  awk '/DW_AT_name/ && !n { sub(/^[^:]*: (\(indirect [a-z ]*string, offset: (0x)?[0-9a-f]+\): )?/, ""); print; n = 1 }
       /DW_AT_comp_dir/ && !c { sub(/^[^:]*: (\(indirect [a-z ]*string, offset: (0x)?[0-9a-f]+\): )?/, ""); print; c = 1 }' <<< "$t"
  awk '/The Directory Table/ { d = 1; next } d && /^  0\t/ { sub(/^  0\t(\(indirect [a-z ]*string, offset: (0x)?[0-9a-f]+\): )?/, ""); print; exit }' <<< "$l"
}
phys=$(pwd -P)
[ -e /vcc-mapped ] && fail "maps: /vcc-mapped exists on this host (the destination must not)"
# Two roots, one source: under a map of each root, the debug sections are
# byte-identical and name neither root, at DWARF 5 and 4.
mkdir -p rootA/sub rootB/sub && cp calls.c rootA/sub/ && cp calls.c rootB/sub/
for dv in 5 4; do
  okr=1
  for r in rootA rootB; do
    rm -f "$r/c$dv.o"
    (cd "$r" && "$cc" -g -gdwarf-$dv -fdebug-prefix-map="$phys/$r"=/vcc-mapped -c "$phys/$r/sub/calls.c" -o "c$dv.o") 2> mp.err || okr=0
  done
  if [ "$okr" = 1 ] && a=$(dbgsums rootA/c$dv.o "$phys") && b=$(dbgsums rootB/c$dv.o "$phys") && [ "$a" = "$b" ] \
     && [ "$(civer rootA/c$dv.o)" = "$dv" ] && [ "$(lnver rootA/c$dv.o)" = "$dv" ] \
     && n=$(dwname rootA/c$dv.o) && [ "$(head -2 <<< "$n")" = "$(printf '/vcc-mapped/sub/calls.c\n/vcc-mapped')" ] \
     && { [ "$dv" = 4 ] || [ "$(sed -n 3p <<< "$n")" = /vcc-mapped ]; }; then
    pass "maps: one source in two roots under a map of each gives byte-identical DWARF $dv sections naming neither root (name, directory, line directory 0)"
  else fail "maps: the two roots at DWARF $dv: $(head -1 mp.err) '${n-}'"; fi
done
# The names and directory as gcc gives them, for overlapping maps (the last
# matching one wins), reversed, and chained (applied once). The line
# table's directory 0 is the compilation directory; for the chain gcc's
# is not (/vcc-final: gcc also passes its maps to as, which maps the
# directory it was given again), so there only the name and the
# compilation directory are gcc's.
for c in "o|$phys/rootA=/A|$phys/rootA/sub=/B" "r|$phys/rootA/sub=/B|$phys/rootA=/A" "c|$phys/rootA=/vcc-middle|/vcc-middle=/vcc-final"; do
  IFS='|' read -r k m1 m2 <<< "$c"
  rm -f "rootA/g$k.o" "rootA/l$k.o"
  if (cd rootA && gcc -g -c -fdebug-prefix-map="$m1" -fdebug-prefix-map="$m2" "$phys/rootA/sub/calls.c" -o "g$k.o" \
        && "$cc" -g -fdebug-prefix-map="$m1" -fdebug-prefix-map="$m2" -c "$phys/rootA/sub/calls.c" -o "l$k.o") 2> mp.err \
     && gn=$(dwname "rootA/g$k.o") && ln=$(dwname "rootA/l$k.o") && [ -n "$gn" ] \
     && { [ "$gn" = "$ln" ] || { [ "$k" = c ] && [ "$(head -2 <<< "$gn")" = "$(head -2 <<< "$ln")" ]; }; } \
     && [ "$(sed -n 2p <<< "$ln")" = "$(sed -n 3p <<< "$ln")" ]; then
    pass "maps: '$m1' then '$m2' give gcc's name, directory and line directory 0 ($(tr '\n' ' ' <<< "$ln"))"
  else fail "maps: '$m1' then '$m2': gcc '${gn-}', lean-cc '${ln-}' $(head -1 mp.err)"; fi
done
# A map to a directory ending in '/': GNU as 2.41 keeps the compilation
# directory's spelling and drops the slash from line directory 0, for
# gcc's object as for lean-cc's, which agree in all three.
rm -f rootA/gt.o rootA/lt.o
if (cd rootA && gcc -g -c -fdebug-prefix-map="$phys/rootA"=/vcc-mapped/ sub/calls.c -o gt.o \
      && "$cc" -g -fdebug-prefix-map="$phys/rootA"=/vcc-mapped/ -c sub/calls.c -o lt.o) 2> mp.err \
   && gn=$(dwname rootA/gt.o) && ln=$(dwname rootA/lt.o) && [ "$gn" = "$ln" ] \
   && [ "$ln" = "$(printf 'sub/calls.c\n/vcc-mapped/\n/vcc-mapped')" ]; then
  pass "maps: a map to '/vcc-mapped/' gives gcc's name, directory /vcc-mapped/ and line directory 0 /vcc-mapped"
else fail "maps: the map to '/vcc-mapped/': gcc '${gn-}', lean-cc '${ln-}' $(head -1 mp.err)"; fi
# The directory through another spelling of it: from a symbolic link, and
# with PWD=$phys/. (which as would write as given): the physical directory
# is mapped.
ln -sfn rootA rootL
for c in "link|rootL|$phys/rootL" "dot|rootA|$phys/rootA/."; do
  IFS='|' read -r k d pwd <<< "$c"
  rm -f "rootA/s$k.o"
  if (cd "$d" && PWD="$pwd" "$cc" -g -fdebug-prefix-map="$phys/rootA"=/vcc-mapped -c sub/calls.c -o "s$k.o") 2> mp.err \
     && n=$(dwname "rootA/s$k.o") && [ "$(sed -n 2,3p <<< "$n")" = "$(printf '/vcc-mapped\n/vcc-mapped')" ] \
     && dbgsums "rootA/s$k.o" "$phys" > /dev/null; then
    pass "maps: the compilation directory with PWD=$pwd is the mapped physical one"
  else fail "maps: PWD=$pwd: '${n-}' $(head -1 mp.err)"; fi
done
# The refusals, each by its reason, with no object: a working directory
# containing '=' when the rule is needed (not without one); a map of the
# directory to a name under it; a mapped name the rule would map again.
mkdir -p "e=q" && cp calls.c "e=q/"
rm -f "e=q/r.o"
if (cd "e=q" && ! "$cc" -g -fdebug-prefix-map="$phys/e=q"=/vcc-mapped -c calls.c -o r.o) 2> mp.err && [ ! -e "e=q/r.o" ] \
   && has "contains '='" < mp.err && (cd "e=q" && "$cc" -g -c calls.c -o r.o) 2>> mp.err && [ -s "e=q/r.o" ]; then
  pass "maps: a working directory with '=' is refused under a map of it, accepted without one"
else fail "maps: the working directory with '=': $(head -1 mp.err)"; fi
rm -f rootA/r.o
if (cd rootA && ! "$cc" -g -fdebug-prefix-map="$phys/rootA=$phys/rootA/logical" -c sub/calls.c -o r.o) 2> mp.err && [ ! -e rootA/r.o ] \
   && has "which still starts with it" < mp.err; then
  pass "maps: a map of the working directory to a name under it is refused"
else fail "maps: the directory mapped under itself: $(head -1 mp.err)"; fi
rm -f rootA/r.o
if (cd rootA && ! "$cc" -g -fdebug-prefix-map="$phys/rootA"=/vcc-mapped -fdebug-prefix-map="$phys/rootA/sub/calls.c=$phys/rootA/x.c" \
      -c "$phys/rootA/sub/calls.c" -o r.o) 2> mp.err && [ ! -e rootA/r.o ] && has -F "the line table names '$phys/rootA/x.c'" < mp.err; then
  pass "maps: a mapped name still under the working directory is refused"
else fail "maps: the mapped name under the directory: $(head -1 mp.err)"; fi
# The unit's name too (.file 0's, not in the file table when no row names
# the source): under -c and -S.
printf '#line 1 "other.c"\nint f(void) { return 1; }\n' > rootA/pn.c
rm -f rootA/r.o rootA/r.s
for k in c S; do
  if (cd rootA && ! "$cc" -g -fdebug-prefix-map="$phys/rootA"=/vcc-mapped -fdebug-prefix-map="$phys/rootA/pn.c=$phys/rootA/kept.c" \
        -$k "$phys/rootA/pn.c" -o "r.$(tr cS os <<< "$k")") 2> mp.err && [ ! -e rootA/r.o ] && [ ! -e rootA/r.s ] \
     && has -F "the line table names '$phys/rootA/kept.c'" < mp.err; then
    pass "maps: under -$k, a mapped unit name still under the working directory is refused"
  else fail "maps: the mapped unit name under the directory (-$k): $(head -1 mp.err)"; fi
done
rm -f rootA/r.o
if (cd rootA && "$cc" -g -fdebug-prefix-map="$phys/rootA=$phys/rootA" -c sub/calls.c -o r.o) 2> mp.err \
   && n=$(dwname rootA/r.o) && [ "$(sed -n 2p <<< "$n")" = "$phys/rootA" ] \
   && (cd rootA && "$cc" -### -g -fdebug-prefix-map="$phys/rootA=$phys/rootA" -c sub/calls.c -o r.o) 2> mp.plan \
   && has -- '--gdwarf-5' < mp.plan && ! has -- '--debug-prefix-map' < mp.plan \
   && (cd rootA && "$cc" -### -g -fdebug-prefix-map="$phys/rootA=/vcc-mapped" -c sub/calls.c -o r.o) 2> mp.plan \
   && has -F -- "-Xassembler\" \"--debug-prefix-map=$phys/rootA=/vcc-mapped" < mp.plan && has -F "PWD=\"$phys/rootA\"" < mp.plan; then
  pass "maps: a map of the directory to itself needs no rule (none planned), and the directory is its own; another map plans the rule as one -Xassembler operand, with PWD"
else fail "maps: the identity map: '${n-}' $(head -1 mp.err)"; fi
if "$cc" -g0 -fdebug-prefix-map="$out"=/vcc-mapped -c calls.c -o pm.o 2> mp.err && [ "$(dbgsecs pm.o)" = 0 ]; then
  pass "maps: at -g0 a map is accepted and there is no debug section"
else fail "maps: -g0 with a map: $(head -1 mp.err)"; fi
# -S, then the documented assembler invocation (docs/DRIVER.md, *Line
# tables*), gives -c's debug sections; under DWARF 5 the .s begins with
# the .file 0 line (then the printed program, then the note), which the
# replay of its unit record gives again.
for dv in 5 4; do
  rm -f rootA/S$dv.o rootA/C$dv.o
  if (cd rootA && "$cc" -g -gdwarf-$dv -fdebug-prefix-map="$phys/rootA"=/vcc-mapped -S sub/calls.c -o S$dv.s \
        && "$cc" -g -gdwarf-$dv -fdebug-prefix-map="$phys/rootA"=/vcc-mapped -c sub/calls.c -o C$dv.o \
        && PWD="$phys/rootA" gcc -c -Wa,--gdwarf-$dv -Xassembler --debug-prefix-map="$phys/rootA"=/vcc-mapped -x assembler S$dv.s -o S$dv.o) 2> mp.err \
     && cmp -s rootA/S$dv.o rootA/C$dv.o; then
    pass "maps: -S -gdwarf-$dv then the documented assembly gives -c's object"
  else fail "maps: -S -gdwarf-$dv and -c: $(head -1 mp.err)"; fi
done
f0=$(head -n 1 rootA/S5.s)
if [ -s rootA/S5.s ] && [ -s rootA/S4.s ] && [ "$f0" = $'\t.file 0 "/vcc-mapped" "sub/calls.c"' ] \
   && [ "$(grep -c $'^\t\.file 0 ' rootA/S5.s)" = 1 ] && [ "$(grep -c $'^\t\.file 0 ' rootA/S4.s)" = 0 ] \
   && (cd rootA && "$rows" --replay-file0 S5.s > r5.out 2> "$out/mp.err") && [ "$(cat rootA/r5.out; echo x)" = "$f0"$'\n'x ] \
   && (cd rootA && "$rows" --replay-file0 S4.s > r4.out 2>> "$out/mp.err") && [ -e rootA/r4.out ] && [ ! -s rootA/r4.out ]; then
  pass "maps: the DWARF 5 .s begins with its one .file 0, which the replay of its record gives again (exactly that line); the DWARF 4 one has none"
else fail "maps: the .file 0 line '$f0', the replay's '$(cat rootA/r5.out 2>/dev/null)' '$(cat rootA/r4.out 2>/dev/null)': $(head -1 mp.err)"; fi
# The numbered entries keep their directories with .file 0, and a
# relative unit name stays relative (directory 0): a unit whose code is
# under #line "inc/h.h", compiled as sub/a.c, and a unit a.c whose code
# is under #line of an absolute header in the mapped directory.
mkdir -p fz/sub fz/inc
printf '#line 1 "inc/h.h"\nint f(void) { return 1; }\n' > fz/sub/a.c
printf '#line 1 "%s/fz/h.h"\nint f(void) { return 1; }\n' "$phys" > fz/a.c
rm -f fz/s.o fz/r.o
if (cd fz && "$cc" -g -c sub/a.c -o s.o && "$cc" -g -fdebug-prefix-map="$phys/fz=/vcc-mapped" -c a.c -o r.o) 2> mp.err \
   && ls=$(LC_ALL=C readelf --debug-dump=line fz/s.o) && lr=$(LC_ALL=C readelf --debug-dump=line fz/r.o) \
   && python3 -I - "$ls" "$lr" "$(dwname fz/r.o | head -1)" <<'PY'
import re, sys
def table(t):
    dirs = dict(re.findall(r"^  (\d+)\t\(indirect line string, offset: [0-9a-fx]+\): (.*)$", t.split("The File Name Table")[0], re.M))
    files = re.findall(r"^  (\d+)\t(\d+)\t\(indirect line string, offset: [0-9a-fx]+\): (.*)$", t.split("The File Name Table")[1], re.M)
    return {int(e): (dirs[d], n) for e, d, n in files}
s, r = table(sys.argv[1]), table(sys.argv[2])
assert s[1] == ("inc", "h.h") and s[0][1] == "a.c" and s[0][0] in ("sub",), s
assert r[1] == ("/vcc-mapped", "h.h") and sys.argv[3] == "a.c", (r, sys.argv[3])
PY
then
  pass "maps: with .file 0 the numbered entries keep their directories (inc/h.h), and a relative unit name stays a.c"
else fail "maps: the file table under .file 0: $(head -1 mp.err)"; fi
# The records: a -g unit under a map links checked and passes
# --check-image; its note with the maps removed replays to other assembly.
rm -f rootA/mapp
if (cd rootA && "$cc" -g -fdebug-prefix-map="$phys/rootA"=/vcc-mapped -c "$phys/rootA/sub/calls.c" -o mc.o \
      && "$cc" -g0 -c ../main.c -o mm.o && "$cc" -fvcc-require-image-check mc.o mm.o -o mapp && ./mapp \
      && "$cc" --check-image=mapp) 2> mp.err; then
  pass "maps: a unit compiled under a map links checked, runs, and passes --check-image"
else fail "maps: the checked link under a map: $(head -2 mp.err)"; fi
# The same, compiled in the linking invocation itself.
rm -f rootA/mapq
if (cd rootA && "$cc" -g -fdebug-prefix-map="$phys/rootA"=/vcc-mapped -fvcc-require-image-check "$phys/rootA/sub/calls.c" mm.o -o mapq \
      && ./mapq && "$cc" --check-image=mapq) 2> mp.err; then
  pass "maps: a unit compiled under a map in the checked link itself runs and passes --check-image"
else fail "maps: the checked link compiling under a map: $(head -2 mp.err)"; fi
rm -f rootA/mapp
if (cd rootA && "$cc" -g -fdebug-prefix-map="$phys/rootA"=/vcc-mapped -S "$phys/rootA/sub/calls.c" -o A5.s) 2> mp.err \
   && python3 -I - rootA/A5.s rootA/nm.s <<'PY'
import re, sys
t = open(sys.argv[1]).read()
m = re.search(r"\n\t\.section \.note\.vcc\.unit,\"\",@note\n\t\.balign 4\n\t\.long 4\n\t\.long (\d+)\n\t\.long 1\n\t\.byte 86, 67, 67, 0\n((?:\t\.byte [0-9, ]+\n)+)\t\.balign 4\n", t)
d = bytes(int(x) for l in m.group(2).splitlines() for x in l.split(" ", 1)[1].split(", "))
fs = d.split(b"\0")
n = int(fs[19])
assert fs[20 + n] == b"1", fs[20 + n:]
fs[20 + n:-1] = [b"0"]
# The directory without maps: the working directory, where the record
# keeps it (a relative CPATH or C_INCLUDE_PATH makes it), else as it was
# (absolute), so the decode accepts the record and the replay judges it.
if fs[3] != b"/":
    fs[14] = fs[3]
d = b"\0".join(fs)
rows = "".join("\t.byte " + ", ".join(str(x) for x in d[k:k + 16]) + "\n" for k in range(0, len(d), 16))
note = "\n\t.section .note.vcc.unit,\"\",@note\n\t.balign 4\n\t.long 4\n\t.long %d\n\t.long 1\n\t.byte 86, 67, 67, 0\n%s\t.balign 4\n" % (len(d), rows)
open(sys.argv[2], "w").write(t[:m.start()] + note + t[m.end():])
PY
then
  if (cd rootA && PWD="$phys/rootA" gcc -c -Wa,--gdwarf-5 -Xassembler --debug-prefix-map="$phys/rootA"=/vcc-mapped -x assembler nm.s -o nm.o \
        && ! "$cc" -fvcc-require-image-check nm.o mm.o -o mapp) 2>> mp.err && [ ! -e rootA/mapp ] \
     && has "recompiles to other assembly than its object's" < mp.err; then
    pass "maps: the note with its maps removed is refused by the checked link (the replay compiles other names)"
  else fail "maps: the note without its maps: $(head -2 mp.err)"; fi
else fail "maps: the rewrite of the note's maps"; fi
# The raw-assembler controls (docs/design/HARDENING.md, D1b3b), on
# assembler input of their own, not the driver's: under --gdwarf-5 GNU as
# writes a compilation unit naming the assembly file for a bare ret with
# no .file, none for a .file with no usable row, and one named after
# .file 0's name when the rows are only a placeholder .file 1's.
printf '\t.text\nf:\n\tret\n' > rawa.s
printf '\t.file 1 "a.c"\n\t.text\nf:\n\tret\n' > rawb.s
printf '\t.file 0 "/vcc-mapped" "original.c"\n\t.file 1 "<unknown>"\n\t.text\nf:\n\t.loc 1 1\n\tret\n' > rawc.s
if as --gdwarf-5 rawa.s -o rawa.o && as --gdwarf-5 rawb.s -o rawb.o && as --gdwarf-5 rawc.s -o rawc.o \
   && [ "$(dwname rawa.o | head -1)" = rawa.s ] && rb=$(LC_ALL=C readelf -S --debug-dump=info rawb.o) && has -F '.text' <<< "$rb" && ! has 'Compilation Unit' <<< "$rb" \
   && [ "$(dwname rawc.o | head -1)" = original.c ]; then
  pass "maps: the raw-assembler controls: a bare ret's unit names the .s, a .file without rows has none, .file 0 names a placeholder-row unit"
else fail "maps: the raw-assembler controls: '$(dwname rawa.o | head -1)' '$(dwname rawc.o | head -1)'"; fi
# notefield OBJ K: field K of OBJ's unit record (its .note.vcc.unit
# descriptor, NUL-separated fields).
notefield() {
  python3 -I -c 'import struct, sys
b = open(sys.argv[1], "rb").read()
assert b[:4] == b"\x7fELF" and b[4] == 2 and b[5] == 1
shoff, = struct.unpack_from("<Q", b, 0x28)
shentsize, shnum, shstrndx = struct.unpack_from("<HHH", b, 0x3a)
sh = [struct.unpack_from("<IIQQQQ", b, shoff + k * shentsize) for k in range(shnum)]
strs = sh[shstrndx][4]
ds = [b[h[4]:h[4] + h[5]] for h in sh if b[strs + h[0]:b.index(b"\0", strs + h[0])] == b".note.vcc.unit"]
assert len(ds) == 1 and ds[0][12:16] == b"VCC\0"
print(ds[0][16:].split(b"\0")[int(sys.argv[2])].decode())' "$1" "$2"
}
# An absolute source with an absolute include path compiled under -g in
# rootA (with no include-path variables), then linked checked and checked
# by --check-image from rootB: the note's preprocessing directory is the
# sentinel / (field 3), but its compilation directory is rootA (field
# 14), which the debug sections name, and the replay from rootB gives the
# same .file 0 line as the -S output written in rootA.
rm -f rootB/abapp
if (cd rootA && env -u CPATH -u C_INCLUDE_PATH "$cc" -g -I"$phys/rootA/sub" -c "$phys/rootA/sub/calls.c" -o ab.o \
      && env -u CPATH -u C_INCLUDE_PATH "$cc" -g -I"$phys/rootA/sub" -S "$phys/rootA/sub/calls.c" -o ab.s) 2> mp.err \
   && n=$(dwname rootA/ab.o) && [ "$(sed -n 2,3p <<< "$n")" = "$(printf '%s\n%s' "$phys/rootA" "$phys/rootA")" ] \
   && [ "$(notefield rootA/ab.o 3)" = / ] && [ "$(notefield rootA/ab.o 14)" = "$phys/rootA" ] \
   && (cd rootB && "$rows" --replay-file0 ../rootA/ab.s > ab.f0) 2>> mp.err && [ "$(cat rootB/ab.f0)" = "$(head -n 1 rootA/ab.s)" ] && [ -s rootB/ab.f0 ] \
   && (cd rootB && "$cc" -g0 -c ../main.c -o abm.o && "$cc" -fvcc-require-image-check "$phys/rootA/ab.o" abm.o -o abapp && ./abapp \
         && "$cc" --check-image=abapp) 2>> mp.err; then
  pass "maps: an absolute unit compiled in one directory records / for its preprocessing and that directory for its debug information, replays its .file 0 from another, and links checked and passes --check-image there"
else fail "maps: compiled in rootA, linked from rootB: '${n-}' $(head -2 mp.err)"; fi
# The compilation unit's name is GCC's, the source path as given (under
# the maps), not the first file of the table nor a presumed name: with a
# header's static function used first, and after #line 1 "" (DWARF 5).
printf 'static int h(void) { return 2; }\n' > nm.h
printf '#include "nm.h"\nint g(void) { return h(); }\n' > nmh.c
printf '#line 1 ""\nint g(void) { return 1; }\n' > nml.c
for f in nmh nml; do
  rm -f "$f.o" "g$f.o"
  if "$cc" -g -c "$f.c" -o "$f.o" 2> mp.err && gcc -g -c "$f.c" -o "g$f.o" 2>> mp.err \
     && [ "$(dwname "$f.o" | head -1)" = "$f.c" ] && [ "$(dwname "g$f.o" | head -1)" = "$f.c" ]; then
    pass "maps: the compilation unit of $f.c is named $f.c, as gcc names it"
  else fail "maps: the name of $f.c's compilation unit: '$(dwname "$f.o" | head -1)' $(head -1 mp.err)"; fi
done
# A comma in the working directory and in the mapped directory: the rule
# reaches as whole (-Xassembler, not -Wa,).
mkdir -p "c,d" && cp calls.c "c,d/"
rm -f "c,d/cm.o"
if (cd "c,d" && "$cc" -g -fdebug-prefix-map="$phys/c,d=/vcc-m,apped" -c calls.c -o cm.o) 2> mp.err \
   && n=$(dwname "c,d/cm.o") && [ "$(sed -n 2,3p <<< "$n")" = "$(printf '/vcc-m,apped\n/vcc-m,apped')" ]; then
  pass "maps: commas in the working directory and its mapped name reach as in one rule"
else fail "maps: commas in the directories: '${n-}' $(head -2 mp.err)"; fi
# A map to the empty spelling: the compilation directory is empty, and
# the unit's record still decodes, so it links checked and passes
# --check-image.
rm -f rootA/emo.o rootA/emapp
if (cd rootA && "$cc" -g -fdebug-prefix-map="$phys/rootA"= -c "$phys/rootA/sub/calls.c" -o emo.o \
      && "$cc" -fvcc-require-image-check emo.o mm.o -o emapp && ./emapp && "$cc" --check-image=emapp) 2> mp.err \
   && f14=$(notefield rootA/emo.o 14) && [ -z "$f14" ] && [ "$(notefield rootA/emo.o 13)" = g2:5 ] \
   && ei=$(LC_ALL=C readelf --debug-dump=info,line rootA/emo.o) \
   && has -E 'DW_AT_comp_dir +: \(indirect (line )?string, offset: [0-9a-fx]+\): $' <<< "$ei" \
   && has -E '^  0'$'\t''\(indirect line string, offset: [0-9a-fx]+\): $' <<< "$ei"; then
  pass "maps: a map of the directory to the empty name records an empty compilation directory, links checked and passes --check-image"
else fail "maps: the empty compilation directory: $(head -2 mp.err)"; fi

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
# retag IN.s OUT.s WORD: IN.s's unit note with its debug field (field 13)
# WORD, its compilation directory and maps made consistent with it (none
# at level 0, above it the working directory, field 3, or / for the
# sentinel), the rest as it was (the hash too: it is of the printed
# program, between a DWARF 5 .file 0 line and the note).
retag() {
  python3 -I - "$1" "$2" "$3" <<'PY'
import re, sys
t = open(sys.argv[1]).read()
m = re.search(r"\n\t\.section \.note\.vcc\.unit,\"\",@note\n\t\.balign 4\n\t\.long 4\n\t\.long (\d+)\n\t\.long 1\n\t\.byte 86, 67, 67, 0\n((?:\t\.byte [0-9, ]+\n)+)\t\.balign 4\n", t)
assert m and t.count(".note.vcc.unit") == 1, "no single unit note"
d = bytes(int(x) for l in m.group(2).splitlines() for x in l.split(" ", 1)[1].split(", "))
assert len(d) == int(m.group(1))
fs = d.split(b"\0")
assert fs[0] == b"vcc-unit-10" and fs[-1] == b"" and len(fs) - 1 == 21 + int(fs[19]) + 2 * int(fs[20 + int(fs[19])]), fs[:20]
fs[13] = sys.argv[3].encode()
# A consistent record: no compilation directory or maps at level 0, a
# directory above it (vcc-unit-10: field 14, the maps after the arguments).
n = int(fs[19])
if not fs[13]:
    fs[14] = b""
    fs[20 + n:-1] = [b"0"]
elif not fs[14]:
    fs[14] = fs[3]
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

# --- The debug-section read-back (D1b3b-ii; docs/design/HARDENING.md,
#     D1b3b): the DWARF version is an assembler option outside the unit
#     record's hash, so the checked link reads each C input's debug
#     sections and --check-image the image's, against the records. Each
#     refusal's object is one the replay alone accepts (its printed
#     assembly is the driver's; its debug bytes, as assembled or processed
#     after, differ).
rb=readback; rm -rf "$rb"; mkdir -p "$rb"
cp calls.c main.c "$rb/"
printf 'int dd = 3;\n' > "$rb/d.c"
# rbref WHAT ERRFILE TEXT CMD...: CMD fails, names TEXT in ERRFILE, and
# leaves no rb-app.
rbref() {
  local what=$1 err=$2 text=$3; shift 3
  rm -f rb-app
  if "$@" 2> "$err"; then fail "readback: $what: accepted"
  elif grep -qF -- "$text" "$err" && [ ! -e rb-app ]; then pass "readback: $what: refused ($text)"
  else fail "readback: $what: refused otherwise: $(head -2 "$err")"; fi
}
(
cd -P "$rb" || exit 1
"$cc" -g -gdwarf-4 -S calls.c -o c4.s 2> rb.err && "$cc" -g -gdwarf-4 -c calls.c -o c4.o 2>> rb.err \
  && "$cc" -g -gdwarf-4 -c main.c -o m4.o 2>> rb.err && "$cc" -g0 -S calls.c -o c0.s 2>> rb.err \
  && "$cc" -g0 -c calls.c -o c0.o 2>> rb.err \
  && as --gdwarf-4 c4.s -o c4as.o 2>> rb.err && as --gdwarf-3 c4.s -o c4v3.o 2>> rb.err && as c4.s -o c4n.o 2>> rb.err \
  && as --gdwarf-5 c0.s -o c0v5.o 2>> rb.err && strip --strip-debug c4.o -o c4s.o 2>> rb.err \
  && objcopy --compress-debug-sections=zlib c4.o c4z.o 2>> rb.err \
  && objcopy --add-section .debug_line=/dev/null c0.o c0l.o 2>> rb.err \
  && ld -r c4.o m4.o -o r4.o 2>> rb.err && ld -r c4v3.o m4.o -o r3.o 2>> rb.err \
  && ld -r -S c4.o m4.o -o rS.o 2>> rb.err && ld -r --unique=.debug_info c4.o m4.o -o rU.o 2>> rb.err \
  && ld -r --unique=.text c4.o m4.o -o rUt.o 2>> rb.err \
  && rm -f lg.a l3.a && ar rcs lg.a c4.o 2>> rb.err && ar rcs l3.a c4v3.o 2>> rb.err \
  || { echo "SETUP $(head -2 rb.err)"; exit 1; }
# Foreign objects beside lean-cc units, from gcc: a thread-local variable
# (a TLS relocation in a child entry, which is not read) and 64-bit DWARF 3
# (DW_AT_stmt_list as data8), each in an ld -r object with two records.
printf '__thread int tv;\nint gt(void) { return tv; }\n' > tls.c
printf 'int g64(void) { return 1; }\n' > g64.c
printf 'int unused(void) { return 7; }\n' > u.c
gcc -g -c tls.c -o tls.o 2>> rb.err && gcc -gdwarf64 -gdwarf-3 -c g64.c -o g64.o 2>> rb.err \
  && ld -r tls.o c4.o m4.o -o rT.o 2>> rb.err && ld -r g64.o c4.o m4.o -o rG.o 2>> rb.err \
  && ld -r g64.o c4.o -o rG1.o 2>> rb.err && "$cc" -g -c u.c -o u.o 2>> rb.err \
  && objcopy --rename-section .debug_info=.gnu.linkonce.wi.g64 g64.o g64w.o 2>> rb.err \
  && ld -r g64w.o c4.o -o rW.o 2>> rb.err \
  || { echo "SETUP $(head -2 rb.err)"; exit 1; }
# ctl WHAT ARGS...: a control, which links checked, runs and passes
# --check-image without a debug note.
ctl() {
  local what=$1; shift
  rm -f rb-app
  if "$cc" -fvcc-require-image-check "$@" -o rb-app > rb.std 2> rb.err && ./rb-app && "$cc" --check-image=rb-app >> rb.std 2>> rb.err \
     && ! grep -qE "debug information|no \.debug_info or \.debug_line section" rb.err; then echo "PASS readback: $what: links checked, runs and passes --check-image"
  else echo "FAIL readback: $what: $(head -2 rb.err)"; fi
}
# The controls: the driver's own object, the -S output assembled as
# docs/DRIVER.md documents (--gdwarf-4), an ld -r of them, an archive
# member, a data-only unit (no file table, so no compilation unit), a
# unit under a map ending in '/' (GNU as keeps DW_AT_comp_dir's spelling,
# as with GCC), the two ld -r objects with gcc's units, and a
# --gc-sections link that discards a -g unit's code (the test checks the
# discarded-unit listing: only kept units are checked), and a unit named
# ZLIB.c, whose .debug_str begins with the bytes "ZLIB" (not compressed).
ctl "own" c4.o m4.o
ctl "-S then as --gdwarf-4" c4as.o m4.o
ctl "ld -r" r4.o
ctl "archive member" m4.o lg.a
ctl "data-only -g unit" d.c c4.o m4.o -g
ctl "a map to a directory ending in '/'" -g "-fdebug-prefix-map=$(pwd -P)=/rbmap/" calls.c main.c
ctl "ld -r with gcc's thread-local unit" rT.o
# A source named by its absolute path in the working directory: GNU as
# writes it as a name in directory 0 under DWARF 5 and split into its
# directory and name under DWARF 4 (D2e0's file comparison, the entry
# `DebugRead.asFileEnt` gives).
ctl "an absolute source path, DWARF 5" -g "$(pwd -P)/calls.c" main.c
ctl "an absolute source path, DWARF 4" -g -gdwarf-4 "$(pwd -P)/calls.c" main.c
ctl "ld -r with gcc's 64-bit DWARF 3 unit" rG.o
ctl "a --gc-sections link discarding a -g unit" -Wl,--gc-sections c4.o m4.o u.o
grep -q "^lean-cc: rb-app: discarded unit u.c " rb.std rb.err \
  && echo "PASS readback: the --gc-sections control's u.c is listed as discarded" \
  || echo "FAIL readback: the --gc-sections control did not discard u.c"
cp calls.c ZLIB.c && ctl "a unit named ZLIB.c (its .debug_str begins \"ZLIB\")" -gdwarf-4 ZLIB.c main.c
# A foreign unit whose name is not UTF-8 (GNU as writes the bytes as
# given): no lean-cc unit's name, so not a match, and not a reason to
# refuse, beside the units or in an ld -r object of two records.
printf '\t.file 1 "caf\\351.c"\n\t.text\n\t.globl lat\nlat:\n\t.loc 1 1 0\n\tret\n' > lat.s
if as --gdwarf-4 lat.s -o lat.o 2> rb.err && ld -r lat.o c4.o m4.o -o rL.o 2>> rb.err; then
  ctl "a foreign unit named in Latin-1" c4.o m4.o lat.o
  ctl "an ld -r object with a foreign unit named in Latin-1" rL.o
else echo "FAIL readback: the Latin-1 unit's setup: $(head -2 rb.err)"; fi
if command -v clang > /dev/null; then
  # A foreign clang -g -gdwarf-5 object, whose root has forms the reader
  # does not read (DW_FORM_strx1): not read at the checked link, whose
  # output is probed by section headers only; --check-image of the image,
  # which reads every root, refuses it.
  rm -f rb-app
  if clang -g -gdwarf-5 -c g64.c -o gcl.o 2> rb.err && "$cc" -fvcc-require-image-check c4.o m4.o gcl.o -o rb-app 2>> rb.err && ./rb-app; then
    echo "PASS readback: a checked link with a clang -g -gdwarf-5 object"
    if ! "$cc" --check-image=rb-app 2> rb.err && grep -qF "has an attribute of form" rb.err; then
      echo "PASS readback: --check-image of that image refuses the clang root's form"
    else echo "FAIL readback: --check-image of the clang image: $(head -2 rb.err)"; fi
  else echo "FAIL readback: a checked link with a clang -g -gdwarf-5 object: $(head -2 rb.err)"; fi
else echo "SKIP readback: a checked link with a clang -g object: clang not installed"; fi
) > rb.out 2>&1
rbs=$?
[ "$rbs" = 0 ] || echo "FAIL readback: the controls' subshell exited $rbs" >> rb.out
while IFS= read -r l; do
  case $l in
    "PASS "*) pass "${l#PASS }" ;;
    "FAIL "*) fail "${l#FAIL }" ;;
    "SKIP "*) skip "${l#SKIP }" ;;
    *) fail "readback: setup: $l" ;;
  esac
done < rb.out
cd -P "$rb" || exit 1
v4msg="records DWARF version 4, but"
rbref "the -S output assembled with --gdwarf-3, at the checked link" rb.err "$v4msg c4v3.o has a compilation unit named \"calls.c\" in \"$(pwd -P)\" of version 3, with a line table of version 3" \
  "$cc" -fvcc-require-image-check c4v3.o m4.o -o rb-app
rbref "the -S output assembled with no --gdwarf (as picks the version)" rb.err "$v4msg c4n.o has a compilation unit named" \
  "$cc" -fvcc-require-image-check c4n.o m4.o -o rb-app
rbref "the --gdwarf-3 object in an ld -r object" rb.err "$v4msg r3.o has a compilation unit named \"calls.c\" in \"$(pwd -P)\" of version 3, with a line table of version 3" \
  "$cc" -fvcc-require-image-check r3.o -o rb-app
rbref "the --gdwarf-3 object as an archive member" rb.err "$v4msg l3.a(c4v3.o) has a compilation unit named \"calls.c\" in \"$(pwd -P)\" of version 3, with a line table of version 3" \
  "$cc" -fvcc-require-image-check m4.o l3.a -o rb-app
rbref "the -g0 -S output assembled with --gdwarf-5 (debug sections the record has none of)" rb.err \
  "has a .debug_info or .debug_line section, but its one unit calls.c records no debug information" "$cc" -fvcc-require-image-check c0v5.o m4.o -o rb-app
rbref "the -g object with its debug sections stripped" rb.err "has no .debug_info or .debug_line section" \
  "$cc" -fvcc-require-image-check c4s.o m4.o -o rb-app
rbref "the -g object with compressed debug sections" rb.err "its debug sections are compressed" \
  "$cc" -fvcc-require-image-check c4z.o m4.o -o rb-app
rbref "a stripped ld -r object of two -g units (ld -r -S)" rb.err "rS.o has no .debug_info or .debug_line section" \
  "$cc" -fvcc-require-image-check rS.o -o rb-app
rbref "an ld -r object with two .debug_info sections (ld -r --unique)" rb.err "two sections named .debug_info" \
  "$cc" -fvcc-require-image-check rU.o -o rb-app
rbref "an ld -r object with two .text sections (ld -r --unique=.text)" rb.err "sections named .text (\`ld -r --unique\`), which the line-row check does not tell apart" \
  "$cc" -fvcc-require-image-check rUt.o -o rb-app
rbref "a -g0 object given a .debug_line section" rb.err "has a .debug_info or .debug_line section, but its one unit calls.c records no debug information" \
  "$cc" -fvcc-require-image-check c0l.o m4.o -o rb-app
# An offset a relocatable object's root entry gives into another debug
# section without its relocation (issue #1662): read as the input has it,
# it names the object's own line program, abbreviations or name, but the
# link would leave it as it is while moving those sections behind main.c's
# (calls.c's unit would then name main.c's line program): each is refused
# at the checked link. dropreloc OBJ OUT SECTION writes OBJ without the
# first .rela.debug_info entry against SECTION's symbol.
dropreloc() {
  python3 -I -c 'import struct, sys
src, dst, want = sys.argv[1:4]
b = bytearray(open(src, "rb").read())
shoff, = struct.unpack_from("<Q", b, 0x28); esz, num, sx = struct.unpack_from("<HHH", b, 0x3a)
def hdr(i): return struct.unpack_from("<IIQQQQIIQQ", b, shoff + i * esz)
so = hdr(sx)[4]
def nm(i): n = hdr(i)[0]; return b[so + n:b.index(0, so + n)].decode()
for i in range(num):
    if nm(i) != ".rela.debug_info": continue
    h = hdr(i); o, size, sym = h[4], h[5], hdr(h[6])
    for k in range(0, size, 24):
        info, = struct.unpack_from("<Q", b, o + k + 8)
        st = sym[4] + (info >> 32) * 24
        if nm(struct.unpack_from("<H", b, st + 6)[0]) == want:
            b[o + k:o + size] = b[o + k + 24:o + size] + bytes(24)
            struct.pack_into("<Q", b, shoff + i * esz + 0x20, size - 24)
            open(dst, "wb").write(b); sys.exit(0)
sys.exit("no relocation against " + want)' "$@"
}
for t in .debug_line .debug_abbrev .debug_str; do
  if dropreloc c4.o "c4nr$t.o" "$t" 2> rb.err; then
    rbref "an unrelocated offset into $t in an object's root entry, linked after main.c's" rb.err \
      "an unrelocated offset into $t in a relocatable object's .debug_info" "$cc" -fvcc-require-image-check m4.o "c4nr$t.o" -o rb-app
  else fail "readback: an unrelocated offset into $t: $(head -2 rb.err)"; fi
done
# An ld -r object of one lean-cc unit and a foreign unit: its one record
# makes its debug sections the unit's, so the foreign compilation unit is
# refused (docs/DRIVER.md, *The debug-section read-back*).
rbref "an ld -r object of one -g unit and gcc's" rb.err "rG1.o: it has a compilation unit that is not its lean-cc unit's" \
  "$cc" -fvcc-require-image-check rG1.o m4.o -o rb-app
rbref "an ld -r object of one -g unit and a GNU link-once debug contribution (.gnu.linkonce.wi.*)" rb.err \
  "a debug section \".gnu.linkonce.wi.g64\" that this reader does not read" "$cc" -fvcc-require-image-check rW.o m4.o -o rb-app
# GNU as writes the zlib-gnu envelope (`ZLIB`, the 8-byte size, a zlib
# stream: here as's for 200 bytes of A) into a link-once section it does
# not rename, which ld -r and the final link decompress: an object
# carrying it is refused as unsupported, noting it may be compressed.
# Plain text that begins "ZLIB" there (GNU ld itself takes it for an
# envelope, so it is added to an image after the link) is refused
# without that note.
printf 'ZLIB\0\0\0\0\0\0\0\310\170\234\163\164\34\36\0\0\361\151\62\311' > lz.bin
printf 'ZLIB-build-directory' > lt.bin
rm -f rb-zt rb-zi
if objcopy --add-section .gnu.linkonce.wi.z=lz.bin c4.o rZ.o 2> rb.err \
   && "$cc" -fvcc-require-image-check c4.o m4.o -o rb-zi > /dev/null 2>> rb.err \
   && objcopy --add-section .gnu.linkonce.wi.t=lt.bin rb-zi rb-zt 2>> rb.err; then
  rbref "an object with a link-once section in the zlib-gnu envelope" rb.err \
    "a debug section \".gnu.linkonce.wi.z\" that this reader does not read (it enumerates compilation units in .debug_info alone, following their statement lists into .debug_line); it may be compressed in the zlib-gnu envelope" \
    "$cc" -fvcc-require-image-check rZ.o m4.o -o rb-app
  rbref "--check-image of an image with a link-once section of plain text beginning ZLIB" rb.err \
    "a debug section \".gnu.linkonce.wi.t\" that this reader does not read" "$cc" --check-image=rb-zt
  if grep -qF "may be compressed" rb.err; then fail "readback: plain text beginning ZLIB is called possibly compressed"; fi
else fail "readback: zlib-gnu link-once setup: $(head -2 rb.err)"; fi
# --check-image of an image linked otherwise: the --gdwarf-3 unit's.
rm -f rb-v3; gcc c4v3.o m4.o -o rb-v3 2> rb.err
rbref "--check-image of an image of the --gdwarf-3 object" rb.err "$v4msg rb-v3 has a compilation unit named \"calls.c\" in \"$(pwd -P)\" of version 3, with a line table of version 3" "$cc" --check-image=rb-v3
# A link that strips the debug sections (allowed): checked in its inputs
# and reported as delivering none; --check-image notes that the image
# has no .debug_info or .debug_line section and gives no verdict.
rm -f rb-st
if "$cc" -fvcc-require-image-check -Wl,--strip-debug c4.o m4.o -o rb-st 2> rb.err && ./rb-st \
   && grep -qF "the image has no .debug_info or .debug_line section (the link removed them); its units' were checked in the link's inputs" rb.err \
   && [ "$(dbgsecs rb-st)" = 0 ] && "$cc" --check-image=rb-st 2> rb.err && grep -qF "rb-st: no .debug_info or .debug_line section, though the unit" rb.err \
   && grep -qF "debug information, so no DWARF version is checked" rb.err; then
  pass "readback: a link under -Wl,--strip-debug links checked with a note, and --check-image notes that no DWARF version is checked"
else fail "readback: -Wl,--strip-debug: $(head -2 rb.err)"; fi
# A link that compresses them (allowed, inputs uncompressed): the link
# passes; --check-image refuses with the compressed verdict, in each zlib
# encoding.
for z in zlib-gnu zlib-gabi; do
  rm -f rb-z
  if "$cc" -fvcc-require-image-check -Wl,--compress-debug-sections=$z c4.o m4.o -o rb-z 2> rb.err && ./rb-z; then
    rbref "--check-image of a link under --compress-debug-sections=$z" rb.err "its debug sections are compressed" \
      "$cc" --check-image=rb-z
  else fail "readback: the link under --compress-debug-sections=$z: $(head -2 rb.err)"; fi
done
# --- The line rows read back (D2e0; docs/TRUST.md, *The line rows read
#     back*): each unit's line program must hold exactly its model rows
#     (VerifiedCCSpec/Target/X64/LineRows.lean), at the checked link (in
#     the object, at .text offsets) and at --check-image (in the image, at
#     the unit's code). lnpatch IN OUT KIND copies IN with one byte of its
#     first DWARF 4 line program changed: the first special opcode that
#     moves the line (line), the first advance_pc's operand (addr: every
#     later row moves), the last advance_pc's before the end_sequence
#     (end), the file table's calls.c (file), default_is_stmt (stmt).
lnpatch() {
  python3 -I - "$@" <<'PY'
import subprocess, sys
src, dst, kind = sys.argv[1:4]
b = bytearray(open(src, 'rb').read())
hdrs = subprocess.run(['readelf', '-SW', src], capture_output=True, text=True, check=True).stdout
off = next(int(l.split(']', 1)[1].split()[3], 16) for l in hdrs.splitlines() if ' .debug_line ' in l)
d = off
ulen = int.from_bytes(b[d:d + 4], 'little'); ver = int.from_bytes(b[d + 4:d + 6], 'little')
assert ver == 4, ver
hl = int.from_bytes(b[d + 6:d + 10], 'little')
start, end = d + 10 + hl, d + 4 + ulen
lrange, opbase = b[d + 14], b[d + 15]
lens = list(b[d + 16:d + 16 + opbase - 1])
def uleb(i):
    while b[i] & 0x80: i += 1
    return i + 1
i, special, advs = start, None, []
while i < end:
    op = b[i]
    if op >= opbase:
        if special is None and (op - opbase) % lrange != lrange - 1: special = i
        i += 1
    elif op == 0:
        n = b[i + 1]; i += 2 + n
    elif op == 2:
        advs.append(i + 1); i = uleb(i + 1)
    elif op == 9: i += 3
    else:
        i += 1
        for _ in range(lens[op - 1]): i = uleb(i)
if kind == 'line': b[special] += 1
elif kind == 'addr': b[advs[0]] += 1
elif kind == 'end': b[advs[-1]] += 1
elif kind == 'file':
    k = b.index(b'calls.c\0', d, start); b[k] = ord('C')
elif kind == 'stmt': b[d + 12] = 0
open(dst, 'wb').write(b)
PY
}
rm -f rb-ln
if "$cc" -fvcc-require-image-check c4.o m4.o -o rb-ln 2> rb.err; then
  lnin=(line "does not hold its line rows: its row at"
        addr "does not hold its line rows: its row at"
        end "does not hold its line rows: its sequence ends at"
        file "does not hold its line rows: its file 1 is directory 0, name some \"Calls.c\", not directory 0, name some \"calls.c\""
        stmt "a line program whose default_is_stmt is 0, not 1")
  for ((k = 0; k < ${#lnin[@]}; k += 2)); do
    kind=${lnin[k]} text=${lnin[k + 1]}
    if lnpatch c4.o "c4$kind.o" "$kind" 2> rb.err && lnpatch rb-ln "rb-ln$kind" "$kind" 2>> rb.err; then
      rbref "the line rows: the object's line program with its $kind changed, at the checked link" rb.err "$text" \
        "$cc" -fvcc-require-image-check "c4$kind.o" m4.o -o rb-app
      rbref "the line rows: the image's line program with its $kind changed, at --check-image" rb.err "$text" \
        "$cc" --check-image="rb-ln$kind"
    else fail "readback: the line rows' $kind patch: $(head -2 rb.err)"; fi
  done
else fail "readback: the line rows' link: $(head -2 rb.err)"; fi
# GNU as adds no row of its own (none for the end of the code, none for
# the CFI directives): at -O0 and -O2, DWARF 5 to 2, each object's line
# program has exactly as many rows (every row but the end markers, of
# any file) as its assembly has .loc lines, and the objects' checked link
# and --check-image pass (the verdict, linesProblem, refuses a program
# whose rows are not the model's, an extra one among them:
# tests/lean/DriverTests.lean, linerows_verdict).
# rowcount OBJ: the rows of OBJ's line programs, end markers aside (a
# file name may hold spaces: the line number, the address and readelf's
# optional view and statement columns end the row, which a heading's
# text does not).
rowcount() {
  local t
  t=$(LC_ALL=C readelf --debug-dump=decodedline "$1") || return 1
  printf '%s\n' "$t" | grep -cE '^.*[^ ] +[0-9]+ +(0x[0-9a-f]+|0)( +[0-9]+)?( +x)?$'
}
for o in 0 2; do
  for v in 5 4 3 2; do
    rm -f rb-lo
    if "$cc" -g -gdwarf-$v -O$o -S calls.c -o lo-c.s 2> rb.err && "$cc" -g -gdwarf-$v -O$o -S main.c -o lo-m.s 2>> rb.err \
       && "$cc" -g -gdwarf-$v -O$o -c calls.c -o lo-c.o 2>> rb.err && "$cc" -g -gdwarf-$v -O$o -c main.c -o lo-m.o 2>> rb.err \
       && "$cc" -fvcc-require-image-check lo-c.o lo-m.o -o rb-lo 2>> rb.err && ./rb-lo \
       && "$cc" --check-image=rb-lo 2>> rb.err \
       && ! grep -q "no .debug_info or .debug_line section" rb.err \
       && nc=$(rowcount lo-c.o) && nm=$(rowcount lo-m.o); then
      lc=$(grep -c $'^\t\.loc ' lo-c.s); lm=$(grep -c $'^\t\.loc ' lo-m.s)
      if [ "$lc" -gt 0 ] && [ "$lc" = "$nc" ] && [ "$lm" = "$nm" ]; then
        pass "readback: the line rows at -O$o, DWARF $v: the checked link and --check-image pass, $nc and $nm rows for $lc and $lm .loc lines"
      else fail "readback: the line rows at -O$o, DWARF $v: $nc and $nm rows for $lc and $lm .loc lines"; fi
    else fail "readback: the line rows at -O$o, DWARF $v: $(head -2 rb.err)"; fi
  done
done
# A first row whose file is not 1 (D2e0): the first function's presumed
# file maps to a name the file table cannot hold, so it takes the
# placeholder, entry 2, after good.c; GNU as writes DW_LNS_set_file before
# DW_LNE_set_address, which the check reads. At DWARF 5 and 4, the
# checked link and --check-image pass.
printf '#line 1 "bad.c"\nint f(int x) { return x + 1; }\n#line 1 "good.c"\nint main(void) { return f(-1); }\n' > ff.c
for v in 5 4; do
  rm -f rb-ff
  if "$cc" -g -gdwarf-$v -fdebug-prefix-map=bad.c=hidden/ -S ff.c -o ff.s 2> rb.err \
     && "$cc" -g -gdwarf-$v -fdebug-prefix-map=bad.c=hidden/ -c ff.c -o ff.o 2>> rb.err \
     && "$cc" -fvcc-require-image-check ff.o -o rb-ff 2>> rb.err && "$cc" --check-image=rb-ff 2>> rb.err \
     && ! grep -q "no .debug_info or .debug_line section" rb.err \
     && ops=$(LC_ALL=C readelf --debug-dump=rawline ff.o | sed -n '/Line Number Statements/,$p' | grep -E '^ +\[0x' | head -2); then
    if [ "$(grep -m1 $'^\t\.loc ' ff.s | cut -d' ' -f2)" = 2 ] && printf '%s\n' "$ops" | head -1 | has "Set File Name to entry 2" \
       && printf '%s\n' "$ops" | tail -1 | has "Extended opcode 2: set Address"; then
      pass "readback: a first row in file 2 (set_file before set_address), DWARF $v: the checked link and --check-image pass"
    else fail "readback: a first row in file 2, DWARF $v: the first .loc is not in file 2, or the program does not begin with set_file then set_address: $(grep -m1 $'^\t\.loc ' ff.s); $ops"; fi
  else fail "readback: a first row in file 2, DWARF $v: $(head -2 rb.err)"; fi
done
# The file entries (D2e0): for each shape of compilation directory and
# .file name, at DWARF 5 and 4, the directory 0 and the entry the
# line-row check expects (DebugRead.asDir0 and asFileEnt, printed by
# vcc-line-rows --as-file-ent) are the ones GNU as writes, read back by
# readelf: assembled as lean-cc assembles a unit (PWD the physical
# directory, its rule --debug-prefix-map=<it>=<the directory>, the
# DWARF 5 .file 0 naming the unit, u.c, apart from the file's name). No
# name holds a quote or a backslash, so the directives need no escaping.
mkdir -p fe && fdir=$(cd fe && pwd -P)
# feread OBJ: OBJ's directory 0 (DWARF 5, else empty) and its file 1's
# directory ("0", or "d:" and its name) and name, one per line, from
# readelf's raw line table (its fields tab-separated).
feread() {
  LC_ALL=C readelf --debug-dump=rawline "$1" | python3 -I -c '
import re, sys
dirs, files, sect = {}, {}, None
for ln in sys.stdin.read().split("\n"):
    if "The Directory Table" in ln: sect = "d"; continue
    if "The File Name Table" in ln: sect = "f"; continue
    if "Line Number Statements" in ln: break
    m = re.match(r"^  (\d+)\t(.*)$", ln)
    if not m or sect is None: continue
    f = [re.sub(r"^\(indirect (line )?string, offset: (0x[0-9a-f]+|0)\): ", "", x) for x in m.group(2).split("\t")]
    (dirs if sect == "d" else files)[int(m.group(1))] = f
d1 = files[1]
v5 = 0 in dirs
di = int(d1[0])
print(dirs[0][0] if v5 else "")
print("0" if di == 0 else "d:" + dirs[di][0])
print(d1[-1])'
}
feshapes=("" a.c  "" sub/a.c  "" /a.c  "." a.c  "." ./a.c  "." sub/../x.h  "/w//" a.c
          "/w//" /w//a.c  "/w//" /w/a.c  "/w" /w/a.c  "/w" /w//a.c  "/w/" /w/a.c  "/w" sub//a.c
          "/w" ./a.c  "/w" sub/../x.h  "/w" ../a.c  "/w" /o/a.c  "/w" //a.c  "/" //a.c
          "/" /a.c  "//" //a.c  "/w" "a b/c d.h")
for v in 5 4; do
  for ((k = 0; k < ${#feshapes[@]}; k += 2)); do
    fcd=${feshapes[k]} fn=${feshapes[k + 1]}
    { if [ $v = 5 ]; then printf '\t.file 0 "%s" "u.c"\n' "$fcd"; fi
      printf '\t.file 1 "%s"\n\t.text\n\t.loc 1 4 0\n\tnop\n' "$fn"; } > fe/t.s
    if (cd fe && PWD="$fdir" as --gdwarf-$v "--debug-prefix-map=$fdir=$fcd" -o t.o t.s) 2> rb.err \
       && got=$(feread fe/t.o) && want=$("$rows" --as-file-ent $v "$fcd" "$fn" 2>> rb.err); then
      [ $v = 5 ] || want=$(printf '\n%s' "$(printf '%s\n' "$want" | tail -n +2)")
      if [ "$got" = "$want" ]; then pass "readback: the file entry of '$fn' in '$fcd', DWARF $v, is the one GNU as writes"
      else fail "readback: the file entry of '$fn' in '$fcd', DWARF $v: as writes $(printf '%q' "$got"), the check expects $(printf '%q' "$want")"; fi
    else fail "readback: the file entry of '$fn' in '$fcd', DWARF $v: $(head -2 rb.err)"; fi
  done
done
cd ..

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
