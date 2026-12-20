#!/usr/bin/env bash
# The line rows (M11 D1b2; docs/design/HARDENING.md, *D: debug
# information*): until D1b3 accepts -g, the test tool vcc-line-rows
# (tests/lean/LineRows.lean) prints a C unit's assembly with its rows,
# which GNU as assembles into a .debug_line section, decoded here with
# readelf (tests/lines/compare.py) and compared:
#
# * with gcc -g's, on the multi-line fixtures two.c and multi.c, at -O0
#   and -O1: each function's first row (its definition's line), the
#   calls' rows, and at -O0 the lines with rows (compare.py);
# * big.c: after `#line 2147483647`, the first statement's row is that
#   line, and the next line, which a .loc cannot take, has the
#   placeholder's row ("<unknown>", line 1), at the return's address;
# * empty.c: a presumed name the file table cannot hold (`#line 1 ""`)
#   is not in the table, and the rows are the placeholder's.
#
# The fixtures' line numbers are their content's: compare.py names them.
# Run by tests/run.sh --only lines.
set -uo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
src="$root/tests/lines"
out="$root/tests/out/lines"
rm -rf "$out"; mkdir -p "$out"
nfail=0
pass() { echo "PASS lines: $1"; }
fail() { echo "FAIL lines: $1"; nfail=$((nfail + 1)); }
tool="$root/.lake/build/bin/vcc-line-rows"
if ! (cd "$root" && lake build vcc-line-rows > "$out/build.log" 2>&1) || [ ! -x "$tool" ]; then
  fail "build vcc-line-rows: $(tail -3 "$out/build.log")"; exit 1
fi
cmp_py() { python3 -I "$src/compare.py" "$@"; }

for fx in two multi; do
  for lvl in -O0 -O1; do
    o="$out/$fx$lvl"
    if ! "$tool" $lvl -fno-pie "$src/$fx.c" "$o.s" 2> "$o.err"; then fail "$fx $lvl: vcc-line-rows: $(head -3 "$o.err")"; continue; fi
    if ! as "$o.s" -o "$o.o" 2> "$o.err"; then fail "$fx $lvl: as: $(head -3 "$o.err")"; continue; fi
    if ! gcc -g $lvl -fno-pie -c "$src/$fx.c" -o "$o.gcc.o" 2> "$o.err"; then fail "$fx $lvl: gcc: $(head -3 "$o.err")"; continue; fi
    if cmp_py gcc "$fx" "$lvl" "$o.o" "$o.gcc.o" > "$o.cmp" 2>&1; then
      pass "$fx $lvl: each function's first row its definition's line, the calls' rows gcc -g's$([ "$lvl" = -O0 ] && echo ", the lines gcc -g's but the listed ones")"
    else fail "$fx $lvl: $(head -5 "$o.cmp" | tr '\n' ';')"; fi
  done
done

# The rows of an object, as "file line address", from compare.py.
rowsof() { cmp_py rows "$1"; }
# The address of function symbol $2 in object $1.
addr() { LC_ALL=C nm "$1" | awk -v s="$2" '$3 == s { print "0x" $1 }'; }

o="$out/big"
if "$tool" -O0 -fno-pie "$src/big.c" "$o.s" 2> "$o.err" && as "$o.s" -o "$o.o" 2>> "$o.err"; then
  rowsof "$o.o" > "$o.rows"
  b=$(addr "$o.o" b)
  # The return's code: from the first instruction after the statement's
  # (its load of x) to the end; its row is the placeholder's.
  ret=$(LC_ALL=C objdump -d --no-show-raw-insn "$o.o" | awk '/\tret/ { sub(":", "", $1); print "0x" $1 }' | tail -1)
  first=$(sed -n 1p "$o.rows"); second=$(sed -n 2p "$o.rows"); n=$(wc -l < "$o.rows")
  ph=$(echo "$second" | awk '{ print $3 }')
  if [ "${first% *}" = "big.c 2147483647" ] && [ $((${first##* })) = $((b)) ] && [ "${second% *}" = "<unknown> 1" ] \
     && [ "$n" = 3 ] && [ $((ph)) -gt $((b)) ] && [ $((ph)) -le $((ret)) ]; then
    pass "big.c: line 2147483647's row from b's start, line 2147483648's the placeholder's, at $ph (the return at $ret)"
  else fail "big.c: rows $(tr '\n' ';' < "$o.rows") (b at $b, ret at $ret)"; fi
  if LC_ALL=C readelf --debug-dump=line "$o.o" | awk '/The File Name Table/ { t = 1; next } t && /^$/ { exit } t' \
       | awk 'NR > 1 { print $NF }' | tr '\n' ' ' | grep -qx 'big.c <unknown> '; then
    pass "big.c: the file table is big.c's entry, kept, and the placeholder's"
  else fail "big.c: file table $(LC_ALL=C readelf --debug-dump=line "$o.o" | grep -A4 'File Name Table' | tr '\n' ';')"; fi
else fail "big.c: $(head -3 "$o.err")"; fi

o="$out/empty"
if "$tool" -O0 -fno-pie "$src/empty.c" "$o.s" 2> "$o.err" && as "$o.s" -o "$o.o" 2>> "$o.err"; then
  rowsof "$o.o" > "$o.rows"
  files=$(LC_ALL=C readelf --debug-dump=line "$o.o" | awk '/The File Name Table/ { t = 1; next } t && /^$/ { exit } t' | awk 'NR > 1 { print $NF }' | tr '\n' ' ')
  if [ "$(sed -n 1p "$o.rows")" = "<unknown> 1 0x0" ] && [ "$(wc -l < "$o.rows")" = 2 ] && [ "$files" = "<unknown> " ]; then
    pass "empty.c: #line 1 \"\" keeps the empty name out of the table; the rows are the placeholder's"
  else fail "empty.c: rows $(tr '\n' ';' < "$o.rows"), files '$files'"; fi
else fail "empty.c: $(head -3 "$o.err")"; fi

[ "$nfail" = 0 ]
