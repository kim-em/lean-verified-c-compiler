#!/usr/bin/env bash
# The freshness of tests/lean/FrozenKernelTests.lean's include_c fixture
# (tests/lean/frozen-kernel/, issue #731). Lake does not trace the fixture's
# files, so a changed file could leave the module's build reused and its
# kernel checks run on the old literal. The module lists each file's
# SHA-256 (`fixtureDigests`). This test checks that list against the
# files: exactly the files listed, with those digests. It also checks the
# expected record against a new elaboration (vcc-frozen-fixture, which
# elaborates as include_c does).
#
# Usage: tests/driver/frozen-kernel.sh LEAN-CC FIXTURE-TOOL OUTDIR
set -uo pipefail
fx=$2; out=$3
root=$(cd "$(dirname "$0")/../.." && pwd)
case $fx in */*) ;; *) fx=$(command -v "$fx") || { echo "frozen-kernel.sh: no command $2" >&2; exit 2; } ;; esac
case $fx in /*) ;; *) fx=$(cd "$(dirname "$fx")" && pwd)/$(basename "$fx") ;; esac
rm -rf "$out"; mkdir -p "$out"
passes=0; fails=0
pass() { passes=$((passes+1)); echo "PASS $1"; }
fail() { fails=$((fails+1)); echo "FAIL $1"; }
dir=$root/tests/lean/frozen-kernel
mod=$root/tests/lean/FrozenKernelTests.lean

# The listed digests, "PATH HEX" per line, from `fixtureDigests`.
python3 -I -X utf8 - "$mod" > "$out/listed.txt" <<'PY' || { fail "frozen-kernel: cannot read fixtureDigests from FrozenKernelTests.lean"; }
import re, sys
src = open(sys.argv[1], encoding="utf-8").read()
m = re.search(r"def fixtureDigests : List \(String × String\) :=\s*\[(.*?)\]\n", src, re.S)
if not m:
    sys.exit(1)
pairs = re.findall(r'\("([^"]+)", "([0-9a-f]{64})"\)', m.group(1))
if not pairs:
    sys.exit(1)
for p, h in pairs:
    print(p, h)
PY
(cd "$dir" && find . -type f | sed 's|^\./||' | LC_ALL=C sort | while IFS= read -r f; do
  printf '%s %s\n' "$f" "$(sha256sum -- "$f" | cut -c1-64)"; done) > "$out/actual.txt"
if [ -s "$out/listed.txt" ] && cmp -s <(LC_ALL=C sort "$out/listed.txt") "$out/actual.txt"; then
  pass "frozen-kernel: the fixture's files are exactly those FrozenKernelTests.lean lists, with its digests"
else
  fail "frozen-kernel: the fixture's files differ from FrozenKernelTests.lean's fixtureDigests: $(diff <(LC_ALL=C sort "$out/listed.txt") "$out/actual.txt" | head -5 | tr '\n' ' ')"
fi

# The expected record is the elaboration's now.
if "$fx" "$dir/m.json" k.c "$out/k" > "$out/fixture.log" 2>&1 && cmp -s "$out/k.record.json" "$dir/m.records/k.c.json"; then
  pass "frozen-kernel: the expected record is a new elaboration's"
else
  fail "frozen-kernel: the expected record is not a new elaboration's ($(tail -2 "$out/fixture.log" | tr '\n' ' '))"
fi

# The control: the same comparison on a copy of the fixture with one header
# changed by a byte fails.
digests() { (cd "$1" && find . -type f | sed 's|^\./||' | LC_ALL=C sort | while IFS= read -r f; do
  printf '%s %s\n' "$f" "$(sha256sum -- "$f" | cut -c1-64)"; done); }
cp -R "$dir" "$out/changed" && printf ' ' >> "$out/changed/sys/inner.h"
if ! cmp -s <(LC_ALL=C sort "$out/listed.txt") <(digests "$out/changed") && cmp -s "$out/actual.txt" <(digests "$dir"); then
  pass "frozen-kernel: control: a fixture header changed by a byte no longer matches the list"
else
  fail "frozen-kernel: control: a changed fixture header still matches the list"
fi

echo "frozen-kernel: $passes passed, $fails failed"
[ "$fails" -eq 0 ]
