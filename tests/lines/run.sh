#!/usr/bin/env bash
# The line rows (M11 D1b2; docs/design/HARDENING.md, *D: debug
# information*): the test tool vcc-line-rows (tests/lean/LineRows.lean)
# prints a C unit's assembly with its rows, without the driver (lean-cc
# -g's are tests/debug/run.sh's),
# which GNU as assembles into a .debug_line section, decoded here with
# readelf (tests/lines/compare.py) and compared:
#
# * with gcc -g's, on the multi-line fixtures two.c and multi.c, at -O0
#   and -O1: each function's first row (its definition's line), the
#   calls' rows, and at -O0 the lines with rows (compare.py);
# * big.c: after `#line 2147483647`, the first statement's row is that
#   line, and the next line, which a .loc cannot take, has the
#   placeholder's row ("<unknown>", line 1), each at its call;
# * empty.c: a presumed name the file table cannot hold (`#line 1 ""`)
#   is not in the table, and the rows are the placeholder's;
# * the intake's accepted programs: vcc-line-rows's own checks (the
#   rows change nothing else) and GNU as.
#
# The fixtures' line numbers are their content's: compare.py names them.
# Run by tests/run.sh --only lines.
set -uo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
src="$root/tests/lines"
out="$root/tests/out/lines"
rm -rf "$out"; mkdir -p "$out"
nfail=0; nres=0
pass() { echo "PASS lines: $1"; nres=$((nres + 1)); }
fail() { echo "FAIL lines: $1"; nfail=$((nfail + 1)); nres=$((nres + 1)); }
# The trailer tests/run.sh's sub_harness checks: the last line, after
# every case.
trailer() { echo "lines: $nres results"; }
tool="$root/.lake/build/bin/vcc-line-rows"
if ! (cd "$root" && lake build vcc-line-rows > "$out/build.log" 2>&1) || [ ! -x "$tool" ]; then
  fail "build vcc-line-rows: $(tail -3 "$out/build.log")"; trailer; exit 1
fi
cmp_py() { python3 -I "$src/compare.py" "$@"; }

for fx in two multi; do
  for lvl in -O0 -O1; do
    o="$out/$fx$lvl"
    if ! "$tool" $lvl -fno-pie "$src/$fx.c" "$o.s" 2> "$o.err"; then fail "$fx $lvl: vcc-line-rows: $(head -3 "$o.err")"; continue; fi
    if ! as "$o.s" -o "$o.o" 2> "$o.err"; then fail "$fx $lvl: as: $(head -3 "$o.err")"; continue; fi
    if ! gcc -g $lvl -fno-pie -c "$src/$fx.c" -o "$o.gcc.o" 2> "$o.err"; then fail "$fx $lvl: gcc: $(head -3 "$o.err")"; continue; fi
    if cmp_py gcc "$fx" "$lvl" "$o.o" "$o.gcc.o" > "$o.cmp" 2>&1; then
      pass "$fx $lvl: each function's first row its definition's line, each callee's calls and their rows the listed ones and gcc -g's$([ "$lvl" = -O0 ] && echo ", the lines gcc -g's but the listed ones")"
    else fail "$fx $lvl: $(head -5 "$o.cmp" | tr '\n' ';')"; fi
  done
done

# The rows of an object, as "file line address", from compare.py.
rowsof() { cmp_py rows "$1"; }
# The file table of an object's line program: its names, space-separated.
filesof() {
  LC_ALL=C readelf --debug-dump=line "$1" | awk '/The File Name Table/ { t = 1; next } t && /^$/ { exit } t' \
    | awk 'NR > 1 { print $NF }' | tr '\n' ' '
}

o="$out/big"
if "$tool" -O0 -fno-pie "$src/big.c" "$o.s" 2> "$o.err" && as "$o.s" -o "$o.o" 2>> "$o.err"; then
  rowsof "$o.o" > "$o.rows"
  cmp_py calls "$o.o" > "$o.calls"
  b=$(LC_ALL=C nm "$o.o" | awk '$2 == "T" && $3 == "b" { print $1 }')
  # The first statement's call of g is line 2147483647's; the return's
  # call of h, on the next line, the placeholder's; then the end of the
  # sequence.
  if [ "$b" = 0000000000000000 ] && [ "$(sed -n 1p "$o.rows")" = "big.c 2147483647 0x0" ] && [ "$(wc -l < "$o.rows")" = 3 ] \
     && [ "$(sed -n '2s/ 0x[0-9a-f]*$//p' "$o.rows")" = "<unknown> 1" ] \
     && [ "$(sed -n '3s/ 0x[0-9a-f]*$//p' "$o.rows")" = "<unknown> -" ] \
     && [ "$(tr '\n' ';' < "$o.calls")" = "g big.c 2147483647;h <unknown> 1;" ]; then
    pass "big.c: line 2147483647's row from b's start, at its call of g; line 2147483648's the placeholder's, at its call of h"
  else fail "big.c: rows $(tr '\n' ';' < "$o.rows") calls $(tr '\n' ';' < "$o.calls") (b at '$b')"; fi
  files=$(filesof "$o.o")
  if [ "$files" = "big.c <unknown> " ]; then
    pass "big.c: the file table is big.c's entry, kept, and the placeholder's"
  else fail "big.c: file table '$files'"; fi
else fail "big.c: $(head -3 "$o.err")"; fi

o="$out/empty"
if "$tool" -O0 -fno-pie "$src/empty.c" "$o.s" 2> "$o.err" && as "$o.s" -o "$o.o" 2>> "$o.err"; then
  rowsof "$o.o" > "$o.rows"
  files=$(filesof "$o.o")
  if [ "$(sed -n 1p "$o.rows")" = "<unknown> 1 0x0" ] && [ "$(wc -l < "$o.rows")" = 2 ] \
     && [ "$(sed -n '2s/ 0x[0-9a-f]*$//p' "$o.rows")" = "<unknown> -" ] && [ "$files" = "<unknown> " ]; then
    pass "empty.c: #line 1 \"\" keeps the empty name out of the table; the rows are the placeholder's"
  else fail "empty.c: rows $(tr '\n' ';' < "$o.rows"), files '$files'"; fi
else fail "empty.c: $(head -3 "$o.err")"; fi

# The tool does not write over its input, through the same path or a
# hard link to it.
cp "$src/two.c" "$out/self.c"; ln -f "$out/self.c" "$out/self.s"
if ! "$tool" -O0 "$out/self.c" "$out/self.c" 2> /dev/null && ! "$tool" -O0 "$out/self.c" "$out/self.s" 2> /dev/null \
   && cmp -s "$src/two.c" "$out/self.c"; then
  pass "vcc-line-rows refuses an output that is its input (the same path, or a hard link), and the input is kept"
else fail "vcc-line-rows wrote over its input, or did not refuse it"; fi

# The intake's accepted programs (tests/intake/accept and accept-libc),
# at -O0 and -O1: vcc-line-rows succeeds, so its checks hold (the
# assembly without its rows is compileUnit's and the sections' model the
# same, no row repeats the current one, and each function's positions
# are one per directive of its code), and GNU as assembles the rows.
n=0; bad=""
for c in "$root"/tests/intake/accept/*.c "$root"/tests/intake/accept-libc/*.c; do
  for lvl in -O0 -O1; do
    o="$out/corpus.s"
    if ! "$tool" $lvl "$c" "$o" 2> "$out/corpus.err"; then bad="$bad ${c#"$root"/} $lvl: $(head -1 "$out/corpus.err");"; continue; fi
    if ! as "$o" -o "$out/corpus.o" 2> "$out/corpus.err"; then bad="$bad ${c#"$root"/} $lvl: as: $(head -1 "$out/corpus.err");"; continue; fi
    n=$((n + 1))
  done
done
if [ -z "$bad" ] && [ "$n" -gt 0 ]; then
  pass "the intake's $n accepted programs and levels: the rows change nothing else, and GNU as takes them"
else fail "the intake's accepted programs ($n passed):$bad"; fi

trailer
[ "$nfail" = 0 ]
