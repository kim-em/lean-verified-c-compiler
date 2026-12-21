#!/usr/bin/env bash
# The freshness of tests/lean/FrozenKernelTests.lean's include_c fixture
# (tests/lean/frozen-kernel/, issue #731). Lake traces the fixture's bytes
# (lakefile.toml, FrozenKernelFixtureTests; issue #1109); this test checks
# the fixture independently of Lake. The module lists each file's
# SHA-256 (`fixtureDigests`). This test checks that list against the
# files: exactly the files listed, with those digests. It also checks the
# expected record against a new elaboration (vcc-frozen-fixture, which
# elaborates as include_c does).
#
# Usage: tests/driver/frozen-kernel.sh LEAN-CC FIXTURE-TOOL OUTDIR
set -uo pipefail
unset CDPATH
fx=$2; out=$3
root=$(cd "$(dirname "$0")/../.." && pwd)
case $fx in */*) ;; *) fx=$(command -v "$fx") || { echo "frozen-kernel.sh: no command $2" >&2; exit 2; } ;; esac
case $fx in /*) ;; *) fx=$(cd "$(dirname "$fx")" && pwd)/$(basename "$fx") ;; esac
rm -rf "$out"; mkdir -p "$out"
passes=0; fails=0
# The completion trailer tests/run.sh checks (#773): the last line printed
# is "frozen-kernel: N results", N the number of result lines (none comes
# from a subshell).
pass() { passes=$((passes+1)); printf 'PASS %s\n' "$1"; }
fail() { fails=$((fails+1)); printf 'FAIL %s\n' "$1"; }
dir=$root/tests/lean/frozen-kernel
mod=$root/tests/lean/FrozenKernelTests.lean
# The fixture's root must be the directory itself: through a symbolic link,
# the controls' copies would be links to the original, and their changes
# would change it.
if [ -L "$dir" ] || [ ! -d "$dir" ]; then
  fail "frozen-kernel: tests/lean/frozen-kernel is not a directory (a symbolic link is refused)"
  echo "frozen-kernel: $passes passed, $fails failed"; exit 1
fi

# The listed digests, "PATH HEX" per line, from `fixtureDigests`. The
# whole list is parsed: every entry must be a pair of a relative path and
# a 64-digit hexadecimal digest, and nothing else may be in the list.
listed_ok=no
if python3 -I -X utf8 - "$mod" > "$out/listed.txt" <<'PY'
import re, sys
src = open(sys.argv[1], encoding="utf-8").read()
# The declaration starts a line, so a copy in a comment or docstring
# indented or after other text is not taken, and there must be exactly one.
ms = re.findall(r"^def fixtureDigests : List \(String × String\) :=\s*\[(.*?)\]\s*\n", src, re.S | re.M)
if len(ms) != 1:
    sys.exit("expected exactly one fixtureDigests declaration, found %d" % len(ms))
body = ms[0]
e = r'\(\s*"([^"\\]*)"\s*,\s*"([^"\\]*)"\s*\)'
# The list is entries separated by single commas, and nothing else.
if not re.fullmatch(r"\s*" + e + r"(\s*,\s*" + e + r")*\s*", body):
    sys.exit("fixtureDigests is not a comma-separated list of pairs of strings")
pairs = re.findall(e, body)
for p, h in pairs:
    parts = p.split("/")
    if not p or p.startswith("/") or any(c in ("", ".", "..") for c in parts):
        sys.exit("fixtureDigests: not a plain relative path: " + p)
    if not re.fullmatch(r"[0-9a-f]{64}", h):
        sys.exit("fixtureDigests: not a SHA-256 digest: " + p + " " + h)
if len({p for p, _ in pairs}) != len(pairs):
    sys.exit("fixtureDigests: a path is listed twice")
for p, h in pairs:
    print(p, h)
PY
then listed_ok=yes; fi
[ "$listed_ok" = yes ] || fail "frozen-kernel: cannot read fixtureDigests from FrozenKernelTests.lean"

# inventory DIR OUT: "PATH HEX" for every entry of DIR, sorted. Each entry
# must be a directory or a regular file (a symbolic link or any other
# kind is refused), and the enumeration and every digest must succeed.
inventory() {
  local d=$1 o=$2 f h
  ( cd "$d" && find . -mindepth 1 -print0 ) > "$o.list" || { echo "inventory: cannot enumerate $d" >&2; return 1; }
  : > "$o.unsorted" || return 1
  while IFS= read -r -d '' f; do
    f=${f#./}
    if [ -L "$d/$f" ]; then echo "inventory: $f is a symbolic link" >&2; return 1
    elif [ -d "$d/$f" ]; then continue
    elif [ -f "$d/$f" ]; then
      h=$(sha256sum < "$d/$f") || { echo "inventory: cannot hash $f" >&2; return 1; }
      printf '%s %s\n' "$f" "${h%% *}" >> "$o.unsorted" || return 1
    else echo "inventory: $f is neither a directory nor a regular file" >&2; return 1
    fi
  done < "$o.list"
  LC_ALL=C sort "$o.unsorted" > "$o"
}

inventoried=no
if inventory "$dir" "$out/actual.txt" 2> "$out/inventory.err"; then
  inventoried=yes
  if [ "$listed_ok" = yes ] && cmp -s <(LC_ALL=C sort "$out/listed.txt") "$out/actual.txt"; then
    pass "frozen-kernel: the fixture's files are exactly those FrozenKernelTests.lean lists, with its digests"
  else
    fail "frozen-kernel: the fixture's files differ from FrozenKernelTests.lean's fixtureDigests: $(diff <(LC_ALL=C sort "$out/listed.txt") "$out/actual.txt" | head -5 | tr '\n' ' ')"
  fi
else
  fail "frozen-kernel: the fixture cannot be inventoried ($(head -2 "$out/inventory.err" | tr '\n' ' '))"
fi

# The controls, on copies of the fixture, also run only once the fixture is
# inventoried: its tree then holds directories and regular files only, so
# a copy shares nothing with it. Each copy is inventoried before it is
# changed. A header changed by a byte no longer matches the list (cmp's
# status 1, a difference, not 2, a failed comparison), and an added
# symbolic link is refused by name; an added regular file (a copy of a
# listed header) no longer matches the list.
if [ "$inventoried" != yes ]; then
  fail "frozen-kernel: the elaboration and the controls are not run: the fixture is not inventoried"
  echo "frozen-kernel: $passes passed, $fails failed"; exit 1
fi

# The expected record is the elaboration's now (run only once the fixture
# is inventoried, so that no file of it is a FIFO or a link).
if "$fx" "$dir/m.json" k.c "$out/k" > "$out/fixture.log" 2>&1 && cmp -s "$out/k.record.json" "$dir/m.records/k.c.json"; then
  pass "frozen-kernel: the expected record is a new elaboration's"
else
  fail "frozen-kernel: the expected record is not a new elaboration's ($(tail -2 "$out/fixture.log" | tr '\n' ' '))"
fi
# The second unit's (#1112): the frontend's own <math.h>, whose
# #include_next finds the stub sys/math.h.
# A failed setup (the log cannot be created), a failure of the tool, a
# difference and a failed comparison each have their own message.
if ! : > "$out/fixture-fm.log"; then
  fail "frozen-kernel: setup: cannot create $out/fixture-fm.log, so fm.c's record is not checked"
else
  frc=0; "$fx" "$dir/m.json" fm.c "$out/fm" >> "$out/fixture-fm.log" 2>&1 || frc=$?
  if [ "$frc" != 0 ]; then
    fail "frozen-kernel: vcc-frozen-fixture failed on fm.c (exit $frc): $(tail -2 "$out/fixture-fm.log" | tr '\n' ' ')"
  else
    crc=0; cmp -s "$out/fm.record.json" "$dir/m.records/fm.c.json" || crc=$?
    case $crc in
      0) pass "frozen-kernel: the expected record of fm.c is a new elaboration's" ;;
      1) fail "frozen-kernel: the expected record of fm.c differs from a new elaboration's ($(cmp "$dir/m.records/fm.c.json" "$out/fm.record.json" 2>&1 | head -1))" ;;
      *) fail "frozen-kernel: the expected record of fm.c cannot be compared with a new elaboration's (cmp exit $crc)" ;;
    esac
  fi
fi

# vcc-frozen-fixture --system-files (scripts/intake-lean-h.py's): the
# system files of the record under its manifest, one per line, and a
# refusal, printing nothing, under another manifest (here with another
# dialect).
if "$fx" --system-files "$dir/m.json" "$dir/m.records/k.c.json" > "$out/sysfiles.txt" 2> "$out/sysfiles.err" \
   && printf 'sys/inner.h\nsys/sh.h\n' | cmp -s - "$out/sysfiles.txt"; then
  pass "frozen-kernel: --system-files prints the record's system files"
else
  fail "frozen-kernel: --system-files does not print sys/inner.h and sys/sh.h: $(head -3 "$out/sysfiles.txt" "$out/sysfiles.err" | tr '\n' ' ')"
fi
# The frontend's header by its presumed name (#1111), not its lookup path:
# exactly the two lines, in order. The expected file, written first, must
# hold them (so that two empty files cannot match), and both capture
# files must be created before the tool runs. A mismatch shows both sides
# as Python byte-string literals (`repr` of the bytes), so a missing or
# extra newline, or any other byte, shows; `fail` prints its message
# literally (`printf`, not `echo`), so the FAIL line stays one line.
expect_fm='<cfrontend-include>/math.h
sys/math.h'
if ! printf '%s\n' "$expect_fm" > "$out/sysfiles-fm.expected" \
   || ! printf '%s\n' "$expect_fm" | cmp -s - "$out/sysfiles-fm.expected"; then
  fail "frozen-kernel: setup: cannot write $out/sysfiles-fm.expected, so fm.c's system files are not checked"
elif ! : > "$out/sysfiles-fm.txt" || ! : > "$out/sysfiles-fm.err"; then
  fail "frozen-kernel: setup: cannot create the capture files of --system-files on fm.c's record"
else
  src=0; "$fx" --system-files "$dir/m.json" "$dir/m.records/fm.c.json" >> "$out/sysfiles-fm.txt" 2>> "$out/sysfiles-fm.err" || src=$?
  if [ "$src" != 0 ]; then
    fail "frozen-kernel: --system-files failed on fm.c's record (exit $src): $(head -2 "$out/sysfiles-fm.err" | tr '\n' ' ')"
  else
    crc=0; cmp -s "$out/sysfiles-fm.expected" "$out/sysfiles-fm.txt" || crc=$?
    case $crc in
      0) pass "frozen-kernel: --system-files names the frontend's header of fm.c's record by its presumed name" ;;
      1) fail "frozen-kernel: --system-files on fm.c's record prints $(python3 -I -c 'import sys; print(repr(open(sys.argv[1], "rb").read()))' "$out/sysfiles-fm.txt" 2>&1) instead of $(python3 -I -c 'import sys; print(repr(open(sys.argv[1], "rb").read()))' "$out/sysfiles-fm.expected" 2>&1)" ;;
      *) fail "frozen-kernel: --system-files' output on fm.c's record cannot be compared (cmp exit $crc)" ;;
    esac
  fi
fi
sed 's/"dialect":"c17"/"dialect":"c99"/' "$dir/m.json" > "$out/other-m.json"
# The refusal is exit 1 (not a crash or an abort after its message).
src=0; "$fx" --system-files "$out/other-m.json" "$dir/m.records/k.c.json" > "$out/sysfiles2.txt" 2> "$out/sysfiles2.err" || src=$?
if ! cmp -s "$dir/m.json" "$out/other-m.json" && [ "$src" = 1 ] \
   && [ ! -s "$out/sysfiles2.txt" ] && grep -q ': the pinned record names the manifest ' "$out/sysfiles2.err"; then
  pass "frozen-kernel: --system-files refuses a record under another manifest (exit 1)"
else
  fail "frozen-kernel: --system-files does not refuse a record under another manifest with exit 1 (exit $src): $(head -2 "$out/sysfiles2.err" | tr '\n' ' ')"
fi

control=no
if cp -R "$dir" "$out/changed" && inventory "$out/changed" "$out/changed0.txt" 2>> "$out/inventory.err" \
   && cmp -s "$out/changed0.txt" "$out/actual.txt" && printf ' ' >> "$out/changed/sys/inner.h" \
   && inventory "$out/changed" "$out/changed.txt" 2>> "$out/inventory.err"; then
  cmp -s <(LC_ALL=C sort "$out/listed.txt") "$out/changed.txt"; [ $? -eq 1 ] && control=yes
fi
[ "$control" = yes ] && [ "$listed_ok" = yes ] \
  && pass "frozen-kernel: control: a fixture header changed by a byte no longer matches the list" \
  || fail "frozen-kernel: control: a changed fixture header still matches the list, or the copy failed"
if cp -R "$dir" "$out/linked" && inventory "$out/linked" "$out/linked0.txt" 2>> "$out/inventory.err" \
   && ln -s local.h "$out/linked/src/extra.h" \
   && ! inventory "$out/linked" "$out/linked.txt" 2> "$out/linked.err" \
   && grep -qxF 'inventory: src/extra.h is a symbolic link' "$out/linked.err"; then
  pass "frozen-kernel: control: an added symbolic link in the fixture is refused"
else
  fail "frozen-kernel: control: an added symbolic link in the fixture is not refused by name"
fi
control=no
if cp -R "$dir" "$out/added" && inventory "$out/added" "$out/added0.txt" 2>> "$out/inventory.err" \
   && cmp -s "$out/added0.txt" "$out/actual.txt" && cp "$dir/src/local.h" "$out/added/src/extra.h" \
   && inventory "$out/added" "$out/added.txt" 2>> "$out/inventory.err"; then
  cmp -s <(LC_ALL=C sort "$out/listed.txt") "$out/added.txt"; [ $? -eq 1 ] && control=yes
fi
[ "$control" = yes ] && [ "$listed_ok" = yes ] \
  && pass "frozen-kernel: control: an added regular file in the fixture no longer matches the list" \
  || fail "frozen-kernel: control: an added regular file still matches the list, or the copy failed"

echo "frozen-kernel: $passes passed, $fails failed"
echo "frozen-kernel: $((passes + fails)) results"
[ "$fails" -eq 0 ]
