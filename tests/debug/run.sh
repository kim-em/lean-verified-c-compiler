#!/usr/bin/env bash
# Debug information in the driver (M11 D1b3a; docs/design/HARDENING.md,
# *D: debug information*; docs/DRIVER.md, *Line tables*): lean-cc -g.
#
# * levels and versions: each combination of -g, -gN, -ggdbN, -gdwarf
#   and -gdwarf-N (and -g0 among them, last or first) gives gcc's DWARF
#   version in .debug_info and .debug_line, or, at level 0, no debug
#   section, as gcc does (readelf);
# * -g3, -ggdb3 and -g3 -g are refused (macro information);
# * the -g modifiers at -g: each positive one refused, at -g0 accepted;
#   each negative one accepted with the assembly unchanged, and the
#   output shown to lack the feature it turns off (readelf); the last of
#   a family wins;
# * -fdebug-prefix-map= refused at -g (until D1b3b), accepted at -g0;
# * the records: a -g unit and a -g0 unit linked by a checked link and
#   checked again by --check-image; each refused when its record's
#   debug setting is changed, and a debug word that is not one refused;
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
skip() { echo "SKIP debug: $1"; }
trailer() { echo "debug: $nres results"; }
cc="$root/.lake/build/bin/lean-cc"
[ -x "$cc" ] || { fail "no lean-cc at $cc (lake build first)"; trailer; exit 1; }
# The fixtures are compiled from a copy, by relative name, so that the
# file table and gdb name them as calls.c and main.c.
cp "$src/calls.c" "$src/main.c" "$src/glibc-bt.c" "$root/tests/unwind/chain.c" "$out/"
cd "$out" || exit 1

# The DWARF version of an object's first compilation unit, and of its
# first line program; empty when it has none.
civer() { LC_ALL=C readelf --debug-dump=info "$1" 2>/dev/null | awk '/^ +Version:/ { print $2; exit }'; }
lnver() { LC_ALL=C readelf --debug-dump=rawline "$1" 2>/dev/null | awk '/^ +DWARF Version:/ { print $3; exit }'; }
dbgsecs() { LC_ALL=C readelf -SW "$1" | grep -cE ' \.(z?debug|gnu_debug)'; }

# --- Levels and versions, against gcc 11.5. WANT is the version, or "-"
#     for no debug information.
while IFS='|' read -r flags want; do
  [ -n "$flags" ] || continue
  # shellcheck disable=SC2086
  if ! "$cc" $flags -c calls.c -o lv.o 2> lv.err; then fail "levels: '$flags': lean-cc refused it: $(head -1 lv.err)"; continue; fi
  # shellcheck disable=SC2086
  gcc $flags -c calls.c -o lv-gcc.o 2> lv.err || { fail "levels: '$flags': gcc: $(head -1 lv.err)"; continue; }
  l="$(civer lv.o)/$(lnver lv.o)"; g="$(civer lv-gcc.o)/$(lnver lv-gcc.o)"
  if [ "$want" = - ]; then
    if [ "$(dbgsecs lv.o)" = 0 ] && [ "$(dbgsecs lv-gcc.o)" = 0 ]; then pass "levels: '$flags': no debug section, as with gcc"
    else fail "levels: '$flags': debug sections ($(dbgsecs lv.o) here, $(dbgsecs lv-gcc.o) gcc's), expected none"; fi
  elif [ "$l" = "$want/$want" ] && [ "$g" = "$want/$want" ]; then
    pass "levels: '$flags': DWARF $want in .debug_info and .debug_line, as gcc's"
  else fail "levels: '$flags': versions (info/line) $l here, $g gcc's, expected $want/$want"; fi
done <<'EOF'
|-
-g|5
-g1|5
-g2|5
-ggdb|5
-ggdb1|5
-ggdb2|5
-gdwarf|5
-gdwarf-2|2
-gdwarf-3|3
-gdwarf-4|4
-gdwarf-5|5
-g1 -g|5
-g2 -g1|5
-g1 -gdwarf-4|4
-gdwarf-4 -g0|-
-g0 -gdwarf-4|4
-gdwarf-4 -gdwarf|4
-gdwarf-3 -g1|3
-g -g0|-
-g0|-
-ggdb0|-
EOF

# --- Refused: level 3, and -g3 not lowered by a later bare -g.
for flags in -g3 -ggdb3 "-g3 -g" "-g3 -ggdb" "-g1 -g3"; do
  rm -f rf.o
  # shellcheck disable=SC2086
  if "$cc" $flags -c calls.c -o rf.o 2> rf.err; then fail "refused: '$flags' was accepted"
  elif grep -qF "lean-cc: '-g3' is not supported" rf.err && [ ! -e rf.o ]; then pass "refused: '$flags' (level 3: macro information), no object"
  else fail "refused: '$flags': $(head -1 rf.err)"; fi
done

# --- The modifiers. Positive: refused at -g, by name; accepted at -g0.
for m in -gcolumn-info -gstrict-dwarf -grecord-gcc-switches -gstatement-frontiers -gvariable-location-views \
         -ginline-points -gas-locview-support -gz -gz=zlib; do
  rm -f md.o
  if "$cc" -g "$m" -c calls.c -o md.o 2> md.err; then fail "modifiers: -g $m was accepted"
  elif grep -qF "lean-cc: '$m' is not supported" md.err && [ ! -e md.o ]; then
    if "$cc" -g0 "$m" -c calls.c -o md0.o 2> md.err && [ "$(dbgsecs md0.o)" = 0 ]; then pass "modifiers: $m refused at -g, accepted at -g0 (no debug section)"
    else fail "modifiers: $m at -g0: $(head -1 md.err)"; fi
  else fail "modifiers: -g $m: $(head -1 md.err)"; fi
done
# Negative: accepted at -g, the assembly unchanged.
if "$cc" -g -S calls.c -o plain.s 2> md.err && "$cc" -g -c calls.c -o plain.o 2>> md.err; then
  for m in -gno-column-info -gno-strict-dwarf -gno-record-gcc-switches -gno-statement-frontiers \
           -gno-variable-location-views -gno-inline-points -gno-as-locview-support -gno-pubnames -gno-gnu-pubnames \
           -gno-split-dwarf -gz=none; do
    rm -f neg.s
    if "$cc" -g "$m" -S calls.c -o neg.s 2> md.err && cmp -s neg.s plain.s; then pass "modifiers: -g $m accepted, the assembly -g's"
    else fail "modifiers: -g $m: $(head -1 md.err) $(cmp neg.s plain.s 2>&1 | head -1)"; fi
  done
  # The output lacks each feature a negative modifier turns off.
  LC_ALL=C readelf -SW plain.o > plain.sec; LC_ALL=C readelf --debug-dump=info plain.o > plain.info
  LC_ALL=C readelf --debug-dump=rawline plain.o > plain.line
  ok=1; why=
  has_() { grep -qE "$@"; }
  { [ "$(grep -c '^\s*\.loc ' plain.s)" -gt 0 ] && ! grep -E '^\s*\.loc ' plain.s | has_ -v '^\s*\.loc [0-9]+ [0-9]+ 0$'; } || { ok=0; why="$why; a .loc with a column or view"; }
  ! has_ 'Set column to [1-9]' plain.line || { ok=0; why="$why; a column in .debug_line"; }
  ! has_ ' \.debug_(loclists|loc|rnglists|ranges|pubnames|pubtypes|gnu_pubnames|gnu_pubtypes|names|macro|macinfo)\b' plain.sec || { ok=0; why="$why; a location, range, pubnames or macro section"; }
  ! has_ '\.dwo|\.zdebug' plain.sec || { ok=0; why="$why; a split or compressed section"; }
  ! has_ 'DW_AT_dwo_name|DW_AT_GNU_dwo_name|DW_TAG_skeleton_unit|DW_TAG_inlined_subroutine|DW_AT_entry_pc|DW_AT_GNU_entry_view|DW_AT_call_' plain.info || { ok=0; why="$why; split, inline-point or view attributes"; }
  awk '$2 ~ /^\.debug/ && $0 ~ / [A-Z]*C[A-Z]* +[0-9]+ +[0-9]+ +[0-9]+$/ { bad = 1 } END { exit bad }' plain.sec || { ok=0; why="$why; a compressed debug section"; }
  { grep -E 'DW_AT_producer' plain.info | has_ 'GNU AS' && ! grep -E 'DW_AT_producer' plain.info | has_ ' -[a-zA-Z]'; } || { ok=0; why="$why; a producer with recorded switches"; }
  ls ./*.dwo > /dev/null 2>&1 && { ok=0; why="$why; a .dwo file"; }
  [ "$ok" = 1 ] && pass "modifiers: the -g output has no column, view, inline point, pubnames, split unit, recorded switch or compression" \
    || fail "modifiers: the -g output has${why#;}"
else fail "modifiers: the plain -g compile: $(head -1 md.err)"; fi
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
if ! "$cc" -g -fdebug-prefix-map="$out"=/src -c calls.c -o pm.o 2> pm.err && grep -qF "'-fdebug-prefix-map=$out=/src' is not supported" pm.err && [ ! -e pm.o ]; then
  if "$cc" -g0 -fdebug-prefix-map="$out"=/src -c calls.c -o pm.o 2> pm.err; then pass "-fdebug-prefix-map=: refused at -g, accepted at -g0"
  else fail "-fdebug-prefix-map= at -g0: $(head -1 pm.err)"; fi
else fail "-fdebug-prefix-map= at -g: accepted or refused otherwise: $(head -1 pm.err)"; fi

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
field12() { python3 -I -c 'import sys; b = open(sys.argv[1], "rb").read(); print(b[b.index(b"vcc-unit-7\0"):].split(b"\0")[12].decode())' "$1"; }
if "$cc" -g -gdwarf-4 -c calls.c -o rc-g.o 2> rc.err && "$cc" -g0 -c main.c -o rc-0.o 2>> rc.err \
   && "$cc" -g -gdwarf-4 -S calls.c -o rc-g.s 2>> rc.err && "$cc" -g0 -S main.c -o rc-0.s 2>> rc.err; then
  [ "$(field12 rc-g.o)" = g2:4 ] && [ "$(field12 rc-0.o)" = "" ] && [ "$(civer rc-g.o)" = 4 ] && [ "$(dbgsecs rc-0.o)" = 0 ] \
    && pass "records: the -g -gdwarf-4 unit records g2:4 and has DWARF 4; the -g0 unit records nothing and has no debug section" \
    || fail "records: the debug fields are '$(field12 rc-g.o)' and '$(field12 rc-0.o)'"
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
#     it, through f and g, to main. Frames are compared as "NAME FILE:LINE".
frames() {  # frames PROG: the backtrace at calls.c:6, one frame per line
  timeout 60 gdb -nx -batch -ex 'set debuginfod enabled off' -ex 'break calls.c:6' -ex run -ex bt "$1" > "$1.gdb" 2>&1
  python3 -I - "$1.gdb" <<'PY'
import os, re, sys
t = open(sys.argv[1]).read()
for l in t.splitlines():
    m = re.match(r"#\d+\s+(?:0x[0-9a-f]+ in )?(\w+) \(.*\) at (\S+):(\d+)$", l)
    if m: print(m.group(1), os.path.basename(m.group(2)) + ":" + m.group(3))
PY
}
if ! command -v gdb > /dev/null; then
  if [ -n "${CI:-}" ]; then fail "gdb: not installed, and CI is set (the hosted workflow installs it)"
  else skip "gdb: not installed (the hosted workflow installs it; under CI its absence fails)"; fi
else
  if gcc -g -O0 calls.c main.c -o gdb-gcc 2> gd.err && frames gdb-gcc > gdb-gcc.fr \
     && [ "$(awk '{print $1}' gdb-gcc.fr | tr '\n' ' ')" = "h g f main " ]; then
    for lvl in -O0 -O1; do
      rm -f "gdb$lvl"
      if "$cc" $lvl -g -fvcc-require-image-check calls.c main.c -o "gdb$lvl" 2> gd.err && frames "gdb$lvl" > "gdb$lvl.fr"; then
        if [ "$lvl" = -O0 ] && cmp -s "gdb$lvl.fr" gdb-gcc.fr; then
          pass "gdb: -O0: break calls.c:6 stops in h at calls.c:6, and bt names gcc -g's frames and lines ($(tr '\n' ',' < gdb-gcc.fr))"
        elif [ "$lvl" = -O1 ] && [ "$(awk '{print $1}' "gdb$lvl.fr" | tr '\n' ' ')" = "h g f main " ] \
             && [ "$(head -1 "gdb$lvl.fr" | cut -d' ' -f2 | cut -d: -f1)" = calls.c ] && ! awk '{ split($2, a, ":"); if (a[2] + 0 < 1) bad = 1 } END { exit !bad }' "gdb$lvl.fr"; then
          pass "gdb: -O1: break calls.c:6 stops in h, and bt names h g f main, each at a file and line ($(tr '\n' ',' < "gdb$lvl.fr"))"
        else fail "gdb: $lvl: frames '$(tr '\n' ',' < "gdb$lvl.fr")', gcc's '$(tr '\n' ',' < gdb-gcc.fr)': $(head -3 "gdb$lvl.gdb" | tr '\n' ' ')"; fi
      else fail "gdb: $lvl: the build or gdb: $(head -2 gd.err)"; fi
    done
  else fail "gdb: the gcc -g control: frames '$(tr '\n' ',' < gdb-gcc.fr 2>/dev/null)' $(head -3 gdb-gcc.gdb 2>/dev/null | tr '\n' ' ')"; fi
fi

trailer
[ "$nfail" -eq 0 ]
