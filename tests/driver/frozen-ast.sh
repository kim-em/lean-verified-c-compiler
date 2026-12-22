#!/usr/bin/env bash
# lean-cc --compile-frozen (docs/DRIVER.md, *Frozen units*;
# docs/LVCC-COMPILE.md, *Frozen units*; issue #242): a program elaborated
# in a pinned environment, compiled without its source, with its AST
# record, checked by --check-ast-record from the record's AST and intake
# inputs. The fixtures stand in for include_c (vcc-frozen-fixture: the
# program and the pinned record of a pinned elaboration).
#
# Usage: tests/driver/frozen-ast.sh LEAN-CC FIXTURE-TOOL OUTDIR
set -uo pipefail
cc=$1; fx=$2; out=$3
# Each tool given by command name is resolved on PATH before the tests
# change directory (the digest test reads the executable's bytes).
# The lookup can give a relative path (a relative PATH entry), so each
# path is then made absolute.
case $cc in */*) ;; *) cc=$(command -v "$cc") || { echo "frozen-ast.sh: no command $1" >&2; exit 2; } ;; esac
case $fx in */*) ;; *) fx=$(command -v "$fx") || { echo "frozen-ast.sh: no command $2" >&2; exit 2; } ;; esac
case $cc in /*) ;; *) cc=$(cd "$(dirname "$cc")" && pwd)/$(basename "$cc") ;; esac
case $fx in /*) ;; *) fx=$(cd "$(dirname "$fx")" && pwd)/$(basename "$fx") ;; esac
rm -rf "$out"; mkdir -p "$out"
passes=0; fails=0
# The completion trailer tests/run.sh checks (#773): each result line adds
# a byte to this file (from a subshell too), and the last line printed is
# "frozen-ast: N results", N the number of result lines (each one line: a
# message's newlines become spaces).
# Absolute (the harness may cd), and resolved before the counter is opened
# (an unresolved OUTDIR is the failure, not a counter at /.results.count).
# A newline in it is refused (command substitution would drop a trailing one).
case $out in *$'\n'*) echo "FAIL refusing an output directory with a newline"; exit 2 ;; esac
rdir=$(CDPATH= cd -- "$out" && pwd) && [ -d "$rdir" ] || { echo "FAIL cannot create or resolve the output directory $out"; exit 2; }
results="$rdir/.results.count"; : > "$results" || { echo "FAIL cannot create $results"; exit 2; }
# tally: one byte for a result; a counter that cannot be written is a
# failure, reported (the trailer then disagrees with the result lines).
tally() { printf . >> "$results" || { fails=$((fails+1)); echo "FAIL the result counter $results cannot be written"; }; }
pass() { tally; passes=$((passes+1)); printf 'PASS %s\n' "${1//$'\n'/ }"; }
fail() { tally; fails=$((fails+1)); printf 'FAIL %s\n' "${1//$'\n'/ }"; }
skip() { tally; printf 'SKIP %s\n' "${1//$'\n'/ }"; }
has() { local r; grep -q "$@"; r=$?; cat > /dev/null; return $r; }
py() { python3 -I -X utf8 -c "$@"; }
cd "$out" || exit 2

# A package: roots frontend, sys (system) and src; the primary file
# includes a system header through an aliased name (<./h.h>), which
# includes another beside itself. `helper` is used; `spare` (in the
# slice) and `unused_ld` (a long double: outside it) are not, and are
# pruned as system definitions.
# mkpkg DIR [MANIFEST-EXTRA]
mkpkg() {
  mkdir -p "$1/src" "$1/sys"
  printf '{"format":"cfrontend/manifest","version":1,"target":"x86_64-linux","dialect":"c17","roots":[{"name":"frontend"},{"name":"sys","system":true,"package":"sys"},{"name":"src","package":"src"}],"source":"src"%s}\n' "${2:-}" > "$1/m.json"
  cat > "$1/sys/h.h" <<'C'
#include "g.h"
static inline int helper(int x) { return x * 3; }
static inline int spare(int x) { return x - 1; }
static inline long double unused_ld(void) { return 1.0L; }
C
  cat > "$1/sys/g.h" <<'C'
static inline int ghelp(int x) { return x + 7; }
C
  cat > "$1/src/m.c" <<'C'
#include <./h.h>
int counter = 5;
int f(int x) { return helper(x) + 1; }
C
}
# fixture DIR OUT: the pinned elaboration of src/m.c in DIR.
fixture() { "$fx" "$1/m.json" m.c "$2" > "$2.fx.log" 2>&1; }
# frozen DIR FIX PKG OBJ [FLAGS...]
frozen() {
  local d=$1 f=$2 p=$3 o=$4; shift 4
  "$cc" --compile-frozen --ast="$f.ast.json" --pinned-record="$f.record.json" --manifest="$d/m.json" \
    --package="$p" -o "$o" -fvcc-ast-record="$o.vcc.json" "$@"
}
fns() { py 'import json,sys; r=json.load(open(sys.argv[1])); print(" ".join(f["name"] for f in json.loads(r[sys.argv[2]]["document"])["functions"]))' "$@"; }
member() { py 'import json,sys; j=json.load(open(sys.argv[1]))
for k in sys.argv[2].split("."): j=j[k]
print(j)' "$@"; }
# differ A B: both files read and their bytes differ (cmp status 1; 2 is
# an error, a missing file, say).
differ() { local rc; cmp -s "$1" "$2"; rc=$?; [ "$rc" -eq 1 ]; }

mkpkg a
fixture a fa || fail "fixture: the baseline package does not elaborate: $(tail -2 fa.fx.log)"
# The compile without the source tree: the three documents alone, in a
# directory of their own.
mkdir -p docs-only && cp fa.ast.json fa.record.json docs-only/ && cp a/m.json docs-only/m.json
if (cd docs-only && "$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=m.json \
      --package=pkg -o ../a.o -fvcc-ast-record=../a.o.vcc.json -fPIE) > c1.log 2>&1 && [ -s a.o ] && [ -s a.o.vcc.json ]; then
  pass "compile: --compile-frozen writes the object and the record, from the three documents alone"
else fail "compile: $(cat fa.fx.log c1.log 2>/dev/null | tail -3)"; fi
# The replay with only the object and its record.
mkdir -p replay-only && cp a.o a.o.vcc.json replay-only/
if (cd replay-only && "$cc" --check-ast-record=a.o.vcc.json a.o) > k0.log 2>&1 && has "matches" < k0.log; then
  pass "check: --check-ast-record replays the frozen record from its AST and intake inputs alone"
else fail "check: replay alone: $(tail -3 k0.log)"; fi
# -fstack-clash-protection (milestone 9, 7a): a static unit compiles under
# it; the note and the record name it, and the check replays it (its
# dynamic-allocation gate under the recorded setting); the record's
# setting changed, the note's no longer matches.
rm -f sc.o sc.o.vcc.json
if frozen a fa pkg sc.o -fPIE -fno-stack-clash-protection -fstack-clash-protection > sc.log 2>&1 \
   && py 'import sys; b=open("sc.o","rb").read(); i=b.index(b"vcc-unit-frozen-3\0"); sys.exit(0 if b[i:].split(b"\0")[5]==b"stack-clash" else 1)' \
   && py 'import json; assert json.load(open("sc.o.vcc.json"))["config"]["codegen"]["stackClashProtection"] is True' \
   && "$cc" --check-ast-record=sc.o.vcc.json sc.o > sc-k.log 2>&1 && has "matches" < sc-k.log; then
  pass "compile: -fstack-clash-protection is recorded in the frozen note and the record, and replays"
else fail "compile: -fstack-clash-protection: $(cat sc.log sc-k.log 2>/dev/null | tail -2)"; fi
# Each fixture is written to its own file, and a check runs only once
# its fixture was written.
rm -f sc-off.json sc-bad-0.json sc-bad-1.json sc-bad-2.json sc-del.json
if ! py 'import json; r=json.load(open("sc.o.vcc.json")); r["config"]["codegen"]["stackClashProtection"]=False
open("sc-off.json","w").write(json.dumps(r,separators=(",",":"))+"\n")'; then fail "check: the flipped stack-clash fixture was not written"
elif "$cc" --check-ast-record=sc-off.json sc.o > sc-off.log 2>&1; then fail "check: a record whose stack-clash setting is not the note's accepted"
elif has "stack-clash setting" < sc-off.log; then pass "check: a record whose stack-clash setting is not the note's is refused"
else fail "check: stack-clash setting: $(tail -1 sc-off.log)"; fi
k=0
for v in 'None' '"true"' '1'; do
  if ! py 'import json,sys; r=json.load(open("sc.o.vcc.json")); r["config"]["codegen"]["stackClashProtection"]=eval(sys.argv[1])
open(sys.argv[2],"w").write(json.dumps(r,separators=(",",":"))+"\n")' "$v" "sc-bad-$k.json"; then fail "check: the stack-clash $v fixture was not written"
  elif "$cc" --check-ast-record="sc-bad-$k.json" sc.o > sc-bad.log 2>&1; then fail "check: a stack-clash setting $v accepted"
  elif has "stack-clash setting is not a boolean" < sc-bad.log; then pass "check: a stack-clash setting $v (not a Boolean) is refused"
  else fail "check: stack-clash setting $v: $(tail -1 sc-bad.log)"; fi
  k=$((k + 1))
done
if ! py 'import json; r=json.load(open("sc.o.vcc.json")); del r["config"]["codegen"]["stackClashProtection"]
open("sc-del.json","w").write(json.dumps(r,separators=(",",":"))+"\n")'; then fail "check: the stack-clash-less fixture was not written"
elif "$cc" --check-ast-record=sc-del.json sc.o > sc-del.log 2>&1; then fail "check: a record without the stack-clash setting accepted"
elif has "no member 'config.codegen.stackClashProtection'" < sc-del.log; then pass "check: a current record without only the stack-clash setting is refused by the member's name"
else fail "check: no stack-clash setting: $(tail -1 sc-del.log)"; fi
rm -f sc0.o sc0.o.vcc.json
frozen a fa pkg sc0.o -fPIE -fstack-clash-protection -fno-stack-clash-protection > sc0.log 2>&1 \
  && py 'import json; assert json.load(open("sc0.o.vcc.json"))["config"]["codegen"]["stackClashProtection"] is False' \
  && py 'import sys; b=open("sc0.o","rb").read(); i=b.index(b"vcc-unit-frozen-3\0"); sys.exit(0 if b[i:].split(b"\0")[5]==b"" else 1)' \
  && pass "compile: the last of -f[no-]stack-clash-protection wins (enable then disable records it off)" || fail "compile: stack-clash last wins: $(tail -1 sc0.log)"
py 'import json; assert json.load(open("a.o.vcc.json"))["config"]["codegen"]["stackClashProtection"] is False' \
  && pass "compile: without -fstack-clash-protection the record names it off" || fail "compile: the default stack-clash setting"
if "$cc" --check-ast-record=a.o.vcc.json a.o --ast=fa.ast.json > k1.log 2>&1 && has "and the AST given" < k1.log; then
  pass "check: --check-ast-record with --ast= the elaborated AST"
else fail "check: --ast: $(tail -3 k1.log)"; fi
# ... and refuses another AST: the post-intake unit (which pruning makes
# another document than the elaborated AST).
py 'import json; print(json.load(open("a.o.vcc.json"))["unit"]["document"], end="")' > fa.unit.json
if ! cmp -s fa.unit.json fa.ast.json && [ -s fa.unit.json ]; then
  "$cc" --check-ast-record=a.o.vcc.json a.o --ast=fa.unit.json > k1b.log 2>&1 && fail "check: --ast= the post-intake unit accepted" \
    || { has "the AST given is not the one the record names" < k1b.log && pass "check: --ast= the post-intake unit is refused" \
         || fail "check: --ast unit: $(tail -1 k1b.log)"; }
else fail "check: --ast unit: the fixture's unit is not another document than its AST"; fi
[ "$(member a.o.vcc.json producer.executableSha256)" = "$(sha256sum < "$cc" | cut -c1-64)" ] \
  && pass "record: a frozen record's producer.executableSha256 is the lean-cc executable's" \
  || fail "record: frozen executable digest"
[ "$(member a.o.vcc.json producer.input)" = frozen-ast ] && [ "$(member a.o.vcc.json intakeInputs.kind)" = pinned-record ] \
  && [ "$(member a.o.vcc.json frozen.main)" = src/m.c ] && [ "$(member a.o.vcc.json config.unitTag.root)" = src ] \
  && [ "$(member a.o.vcc.json config.unitTag.path)" = m.c ] \
  && case $(member a.o.vcc.json config.unitTag.namespace) in pkg@*) true ;; *) false ;; esac \
  && pass "record: a frozen-ast record, intake inputs pinned-record, tag from namespace, root and path" \
  || fail "record: members ($(member a.o.vcc.json config.unitTag))"
# The writer's member order (docs/LVCC-COMPILE.md: a source record's, with
# frozen in place of source) and its final newline, from the raw bytes.
py '
import json
b = open("a.o.vcc.json","rb").read()
assert b.endswith(b"}\n") and not b.endswith(b"\n\n"), "final newline"
keys = ["format","version","producer","toolchain","pins","ast","intakeInputs","unit","config","object","frozen"]
assert list(json.loads(b)) == keys, list(json.loads(b))' > fo.log 2>&1 \
  && pass "record: a frozen record's members in the documented order, ending in one newline" \
  || fail "record: frozen member order or newline: $(tail -1 fo.log)"
# The aliased system include's unused helpers are pruned from the unit,
# which the AST keeps.
[ "$(fns a.o.vcc.json ast)" = "ghelp helper spare unused_ld f" ] && [ "$(fns a.o.vcc.json unit)" = "helper f" ] \
  && pass "intake: the unused helpers of an aliased system include (<./h.h>) are pruned" \
  || fail "intake: ast '$(fns a.o.vcc.json ast)', unit '$(fns a.o.vcc.json unit)'"
LC_ALL=C readelf -x .note.vcc.unit a.o 2>/dev/null | has "vcc-unit-frozen" \
  && pass "note: the object carries a frozen unit record" || fail "note: no frozen unit record in a.o"

# Deterministic; and the same package in another checkout gives the same
# AST, record and object. The tag is of logical names and the manifest's
# digest only; the classification is a function of the record's intake
# inputs (its recorded manifest, with the search order and `system` flags,
# its recorded lookups, identities and read digests, which a
# matching primary-file digest can use to veto a file), and the replay
# below compares the AST, the object and the record, intake inputs
# included, byte for byte with the original's, and so the pruned unit.
frozen a fa pkg a2.o -fPIE > c2.log 2>&1 && cmp -s a.o a2.o && cmp -s a.o.vcc.json a2.o.vcc.json && pass "compile: deterministic" \
  || fail "compile: two compiles differ, or the second failed ($(tail -1 c2.log))"
cp -r a b-elsewhere
if fixture b-elsewhere fb && frozen b-elsewhere fb pkg b.o -fPIE > c3.log 2>&1 && cmp -s fa.ast.json fb.ast.json \
   && cmp -s a.o b.o && cmp -s a.o.vcc.json b.o.vcc.json; then
  pass "replay: another checkout gives the same AST, object and record"
else fail "replay: another checkout differs ($(tail -2 c3.log))"; fi
"$cc" --check-ast-record=b.o.vcc.json a.o > k2.log 2>&1 \
  && pass "replay: the record from another checkout checks against the object" || fail "replay: $(tail -2 k2.log)"

# Tags: same package name, root and path, manifests differing only in a
# member (their digests): distinct tags; another package name: distinct;
# identical names and manifests: equal (a link of those is PR 6's
# refusal).
mkpkg c ',"date":"\"Feb  2 2026\""'
tok=0; fixture c fc && frozen c fc pkg c.o -fPIE > c4.log 2>&1 && frozen a fa other d.o -fPIE > c5.log 2>&1 && tok=1
ta=$(member a.o.vcc.json config.unitTag.tag); tb=$(member b.o.vcc.json config.unitTag.tag)
tc=$(member c.o.vcc.json config.unitTag.tag 2>/dev/null); td=$(member d.o.vcc.json config.unitTag.tag 2>/dev/null)
[ $tok = 1 ] && [ -n "$tc" ] && [ -n "$td" ] && [ "$ta" != "$tc" ] && [ "$ta" != "$td" ] && [ "$ta" = "$tb" ] \
  && pass "tag: distinct for another manifest digest or package name, equal for equal ones" \
  || fail "tag: a=$ta b=$tb c=$tc d=$td ($(tail -2 c4.log))"
# Equal for another C unit of the same logical inputs: a changed
# initializer changes the AST and the object, not the tag.
cp -r a v; sed -i 's/int counter = 5;/int counter = 6;/' v/src/m.c
if grep -q 'counter = 6' v/src/m.c && fixture v fv && frozen v fv pkg v.o -fPIE > c4b.log 2>&1 \
   && [ -s v.o ] && differ fa.ast.json fv.ast.json && differ a.o v.o && [ "$(member v.o.vcc.json config.unitTag.tag)" = "$ta" ]; then
  pass "tag: equal for another unit (another initializer) of the same package, manifest, root and path"
else fail "tag: another unit: $(member v.o.vcc.json config.unitTag.tag 2>/dev/null) vs $ta ($(cat fv.fx.log c4b.log 2>/dev/null | tail -2))"; fi
# A nested primary file with the top-level fixture's basename, and a
# source root other than src: each recorded, its tag derived from them,
# and the pair replays.
mkpkg n; mkdir -p n/src/nested; mv n/src/m.c n/src/nested/m.c
if "$fx" n/m.json nested/m.c fn > fn.fx.log 2>&1 && frozen n fn pkg n.o -fPIE > c4c.log 2>&1 \
   && [ "$(member n.o.vcc.json config.unitTag.root)" = src ] && [ "$(member n.o.vcc.json config.unitTag.path)" = nested/m.c ] \
   && [ "$(member n.o.vcc.json config.unitTag.tag)" != "$ta" ] && "$cc" --check-ast-record=n.o.vcc.json n.o > k2b.log 2>&1; then
  pass "tag: a nested primary file (src/nested/m.c) is recorded by its path, tagged apart from src/m.c, and replays"
else fail "tag: nested: $(member n.o.vcc.json config.unitTag.path 2>/dev/null) ($(cat fn.fx.log c4c.log k2b.log 2>/dev/null | tail -2))"; fi
mkpkg alt; mv alt/src alt/lib; sed -i -e 's/"name":"src","package":"src"/"name":"lib","package":"lib"/' -e 's/"source":"src"/"source":"lib"/' alt/m.json
if grep -q '"source":"lib"' alt/m.json && fixture alt falt && frozen alt falt pkg alt.o -fPIE > c4d.log 2>&1 \
   && [ "$(member alt.o.vcc.json config.unitTag.root)" = lib ] && [ "$(member alt.o.vcc.json config.unitTag.path)" = m.c ] \
   && [ "$(member alt.o.vcc.json config.unitTag.tag)" != "$ta" ] && "$cc" --check-ast-record=alt.o.vcc.json alt.o > k2c.log 2>&1; then
  pass "tag: a source root other than src (lib) is recorded, tagged apart, and replays"
else fail "tag: root lib: $(member alt.o.vcc.json config.unitTag.root 2>/dev/null) ($(cat falt.fx.log c4d.log k2c.log 2>/dev/null | tail -2))"; fi
# The classification compares a location's file name with the recorded
# lookup spellings exactly: the primary file includes the system header
# as <./h.h> (the lookup spelling sys/./h.h, whose identity is sys/h.h),
# and a `#line` names sys/h.h, the identity's spelling, which no lookup
# found: the unused helper after it is user and kept, while h.h's unused
# `spare` is pruned, at the compile and in the replay.
mkpkg ex; printf '#line 10 "sys/h.h"\nstatic inline int unobs(int x) { return x - 2; }\n' >> ex/src/m.c
fixture ex fex && frozen ex fex pkg ex.o -fPIE > c4e.log 2>&1
efns=" $(fns ex.o.vcc.json unit 2>/dev/null) "
case $efns in *" unobs "*) eu=1 ;; *) eu=0 ;; esac
case $efns in *" spare "*) es=1 ;; *) es=0 ;; esac
if [ -s ex.o.vcc.json ] && [ $eu = 1 ] && [ $es = 0 ] && "$cc" --check-ast-record=ex.o.vcc.json ex.o > k2e.log 2>&1; then
  pass "classify: a #line location spelled as the identity (sys/h.h) of a header found only as sys/./h.h is user, its helper kept, the header's unused one pruned, and the pair replays"
else fail "classify: exact spelling: unit functions:$efns ($(cat fex.fx.log c4e.log k2e.log 2>/dev/null | tail -2))"; fi
# The fixture tool reports a failed write of either document (each
# flushed before its close): /dev/full as the AST, then as the record,
# of a unit small enough (`int x;`, no header) that each document fits
# in one write buffer, so only the flush can report the failure.
# The control: the tiny unit elaborates and both documents are written.
mkdir -p tiny/src tiny/sys; cp a/m.json tiny/m.json; printf 'int x;\n' > tiny/src/m.c
if fixture tiny fz0 && [ -s fz0.ast.json ] && [ -s fz0.record.json ]; then
  ln -sfn /dev/full fz1.ast.json; rm -f fz1.record.json
  [ "$(readlink fz1.ast.json)" = /dev/full ] && ! fixture tiny fz1 && has "no space left on device" < fz1.fx.log && [ ! -e fz1.record.json ] \
    && pass "fixture: a failed write of the AST document (ENOSPC) fails the tool, before the record" \
    || fail "fixture: AST write: $(tail -1 fz1.fx.log)"
  rm -f fz2.ast.json; ln -sfn /dev/full fz2.record.json
  [ "$(readlink fz2.record.json)" = /dev/full ] && ! fixture tiny fz2 && has "no space left on device" < fz2.fx.log && cmp -s fz2.ast.json fz0.ast.json \
    && pass "fixture: a failed write of the pinned record (ENOSPC) fails the tool, after the AST is written" \
    || fail "fixture: record write: $(tail -1 fz2.fx.log)"
else fail "fixture: the tiny control does not elaborate: $(tail -2 fz0.fx.log)"; fi
# The fixture tool refuses an elaboration with pinned-environment errors
# (an absolute name in an optional __has_include query, GNU17), writing
# neither document.
mkpkg pe; sed -i 's/"dialect":"c17"/"dialect":"gnu17"/' pe/m.json
cat > pe/src/m.c <<'C'
#if __has_include("/etc/hostname")
#endif
int f(int x) { return x; }
C
rm -f fpe.ast.json fpe.record.json
"$fx" pe/m.json m.c fpe > fpe.fx.log 2>&1 && fail "fixture: an elaboration with a pinned path error accepted" \
  || { has "absolute name" < fpe.fx.log && [ ! -e fpe.ast.json ] && [ ! -e fpe.record.json ] \
       && pass "fixture: an elaboration with a pinned path error is refused, no document written" \
       || fail "fixture: path error: $(tail -2 fpe.fx.log)"; }
# ... and a program the round trip refuses (#480; here over the
# type-tree bound, 4096 pointer levels: synthetic, settled ruling 9).
mkpkg lo
py 'print("extern int " + "*" * 4096 + "p;\nint f(void) { return 7; }")' > lo/src/m.c
rm -f flo.ast.json flo.record.json
"$fx" lo/m.json m.c flo > flo.fx.log 2>&1 && fail "fixture: a program the round trip refuses accepted" \
  || { has "more than 4096 nodes as a tree" < flo.fx.log && [ ! -e flo.ast.json ] && [ ! -e flo.record.json ] \
       && pass "fixture: a program the round trip refuses (over the type-tree bound) gets no document" \
       || fail "fixture: round trip: $(tail -2 flo.fx.log)"; }

# Where the classification cannot tell, the definition is kept: a system
# header also reached by a user path (beside the primary file) has
# conflicting roles, so its unused helper stays in the unit.
mkdir -p e/src e/sys
cp a/m.json e/m.json
cat > e/sys/k.h <<'C'
#ifndef K_H
#define K_H
static inline int spare(int x) { return x - 1; }
#endif
C
cat > e/src/m.c <<'C'
#include <k.h>
#include "../sys/k.h"
int f(int x) { return x + 1; }
C
if fixture e fe && frozen e fe pkg e.o -fPIE > c6.log 2>&1 && [ "$(fns e.o.vcc.json unit)" = "spare f" ] \
   && "$cc" --check-ast-record=e.o.vcc.json e.o > k3.log 2>&1; then
  pass "intake: a header with conflicting roles keeps its unused helper"
else fail "intake: conflicting roles: unit '$(fns e.o.vcc.json unit 2>/dev/null)' ($(cat fe.fx.log c6.log k3.log 2>/dev/null | tail -2))"; fi

# A system header that includes itself (quoted, inside its include
# guard) is its own includer: still system, so its unused long double
# helper is pruned.
mkdir -p si/src si/sys
cp a/m.json si/m.json
cat > si/sys/s.h <<'C'
#ifndef S_H
#define S_H
#include "s.h"
static inline long double unused_ld(void) { return 1.0L; }
static inline int helper(int x) { return x * 3; }
#endif
C
cat > si/src/m.c <<'C'
#include <s.h>
int f(int x) { return helper(x) + 1; }
C
if fixture si fsi && frozen si fsi pkg si.o -fPIE > c7.log 2>&1 && [ "$(fns si.o.vcc.json unit)" = "helper f" ] \
   && grep -q '"quoted":true' fsi.record.json && "$cc" --check-ast-record=si.o.vcc.json si.o > k4.log 2>&1; then
  pass "intake: a system header that includes itself stays system (its unused helper pruned)"
else fail "intake: self-include: unit '$(fns si.o.vcc.json unit 2>/dev/null)' ($(cat fsi.fx.log c7.log k4.log 2>/dev/null | tail -2))"; fi

# A C99 manifest: the record's profile is C99's, and it replays.
mkpkg d99; sed -i 's/"dialect":"c17"/"dialect":"c99"/' d99/m.json
if grep -q '"dialect":"c99"' d99/m.json && fixture d99 f99 && frozen d99 f99 pkg d99.o -fPIE > c8.log 2>&1 \
   && [ "$(member d99.o.vcc.json config.profile.std)" = c99 ] && [ "$(member a.o.vcc.json config.profile.std)" = c17 ] \
   && "$cc" --check-ast-record=d99.o.vcc.json d99.o > k5.log 2>&1; then
  pass "compile: a C99 manifest's record has profile std c99, and replays"
else fail "compile: C99 manifest: std '$(member d99.o.vcc.json config.profile.std 2>/dev/null)' ($(cat f99.fx.log c8.log k5.log 2>/dev/null | tail -2))"; fi

# The settings: the PIE level, the last given, and the section flags as
# provenance (the object unchanged at one PIE level and one optimisation
# level, -O0 given or not).
frozen a fa pkg s0.o -fno-pie > s0.log 2>&1 && frozen a fa pkg s1.o -fPIE -fno-pie -fpie > s1.log 2>&1 \
  && frozen a fa pkg s2.o -fpie -fPIE -O2 -O0 -ffunction-sections -fdata-sections > s2.log 2>&1 \
  && [ "$(member s0.o.vcc.json config.codegen.pie)" = 0 ] && [ "$(member s1.o.vcc.json config.codegen.pie)" = 1 ] \
  && [ "$(member s2.o.vcc.json config.codegen.pie)" = 2 ] && [ "$(member s2.o.vcc.json config.codegen.optLevel)" = O0 ] \
  && [ "$(member s2.o.vcc.json config.codegen.functionSections)" = True ] && [ "$(member s2.o.vcc.json config.codegen.dataSections)" = True ] \
  && LC_ALL=C nm a.o | has ' D counter' && cmp -s s2.o a.o && "$cc" --check-ast-record=s0.o.vcc.json s0.o > s3.log 2>&1 && "$cc" --check-ast-record=s1.o.vcc.json s1.o >> s3.log 2>&1 \
  && pass "settings: PIE levels 0, 1 and 2 (the last flag given), -O0 and the section flags recorded, the object (with an initialized global) unchanged" \
  || fail "settings: $(cat s0.log s1.log s2.log s3.log | tail -2)"

# The optimisation level is the one the unit is compiled at, as with -c
# (version 4): an -O1 frozen compile of a unit whose code depends on the
# level (p[i]'s indexed lea) records O1, prints other assembly than at
# -O0, and its check replays it at O1, to the same assembly; its record
# with the level edited to O0 is refused by the replayed assembly, and
# its object's note names O1 (so a record of the -O0 object edited to O1
# is refused by the note's level).
mkpkg ol; printf 'long at(long *p, long i) { return p[i]; }\n' >> ol/src/m.c
if fixture ol fol && frozen ol fol pkg ol1.o -fPIE -O1 > ol.log 2>&1 && frozen ol fol pkg ol0.o -fPIE > ol0.log 2>&1 \
   && [ "$(member ol1.o.vcc.json config.codegen.optLevel)" = O1 ] && [ "$(member ol0.o.vcc.json config.codegen.optLevel)" = O0 ] \
   && [ "$(member ol1.o.vcc.json object.asmSha256)" != "$(member ol0.o.vcc.json object.asmSha256)" ] \
   && [ "$(member ol1.o.vcc.json format)" = vcc-ast-record ] && [ "$(member ol1.o.vcc.json version)" = 7 ] \
   && [ "$(member ol1.o.vcc.json config.codegen.debugLevel)" = 0 ] && [ "$(member ol1.o.vcc.json config.codegen.dwarfVersion)" = 0 ] \
   && [ "$(member ol1.o.vcc.json config.codegen.debugPrefixMap)" = "[]" ] \
   && LC_ALL=C objdump -d ol1.o | has 'lea .*,8),' && ! LC_ALL=C objdump -d ol0.o | has ',8),' \
   && "$cc" --check-ast-record=ol1.o.vcc.json ol1.o > olk.log 2>&1 && has "matches" < olk.log; then
  pass "settings: an -O1 frozen unit is compiled at O1 (the scaled-index lea, which -O0 does not emit), recorded as O1 (debug level 0, DWARF version 0, no prefix maps) in a version-7 record, and its check replays it to the same assembly"
else fail "settings: -O1 frozen compile: $(cat fol.fx.log ol.log ol0.log olk.log 2>/dev/null | tail -2)"; fi
# A frozen compile has no debug setting: its record edited to level 1 at
# DWARF 5 (a valid pair for a source unit) is refused, though the
# compilation, without line rows, is the same.
py 'import json,sys; r=json.load(open(sys.argv[1])); c=r["config"]["codegen"]; c["debugLevel"]=1; c["dwarfVersion"]=5; json.dump(r,open(sys.argv[2],"w"))' ol1.o.vcc.json ol1g.json
if "$cc" --check-ast-record=ol1g.json ol1.o > ol1g.log 2>&1; then fail "check: a frozen record edited to debug level 1 accepted"
elif has "debug level is not 0, the only one a frozen unit is compiled at" < ol1g.log; then pass "check: a frozen record edited to debug level 1 at DWARF 5 is refused"
else fail "check: a frozen record edited to debug level 1: $(tail -2 ol1g.log)"; fi
# Nor debug prefix maps: its record edited to carry one is refused.
py 'import json,sys; r=json.load(open(sys.argv[1])); r["config"]["codegen"]["debugPrefixMap"]=[["/a","/b"]]; json.dump(r,open(sys.argv[2],"w"))' ol1.o.vcc.json ol1m.json
if "$cc" --check-ast-record=ol1m.json ol1.o > ol1m.log 2>&1; then fail "check: a frozen record edited to carry a debug prefix map accepted"
elif has "debug prefix maps" < ol1m.log; then pass "check: a frozen record edited to carry a debug prefix map is refused"
else fail "check: a frozen record with a debug prefix map: $(tail -2 ol1m.log)"; fi
py 'import json,sys; r=json.load(open(sys.argv[1])); r["config"]["codegen"]["optLevel"]=sys.argv[2]; json.dump(r,open(sys.argv[3],"w"))' ol1.o.vcc.json O0 ol1e.json
"$cc" --check-ast-record=ol1e.json ol1.o > ol1e.log 2>&1 && fail "check: an -O1 frozen record edited to O0 accepted" \
  || { has "compiles to other assembly" < ol1e.log && pass "check: an -O1 frozen record edited to O0 is refused by the replayed assembly" \
       || fail "check: -O1 frozen record at O0: $(tail -1 ol1e.log)"; }
# Two nonzero levels that give one assembly for this unit: an -O1
# object's record edited to O2 is refused by the note's exact level.
py 'import json,sys; r=json.load(open(sys.argv[1])); r["config"]["codegen"]["optLevel"]="O2"; json.dump(r,open(sys.argv[2],"w"))' ol1.o.vcc.json ol1o2.json
frozen ol fol pkg ol2.o -fPIE -O2 > ol2.log 2>&1 && [ "$(member ol2.o.vcc.json object.asmSha256)" = "$(member ol1.o.vcc.json object.asmSha256)" ] \
  && { "$cc" --check-ast-record=ol1o2.json ol1.o > ol1o2.log 2>&1; [ $? -ne 0 ]; } && has "optimisation level, stack-clash setting, namespace" < ol1o2.log \
  && pass "check: an -O1 frozen record edited to O2 (the same assembly) is refused by the object's note" \
  || fail "check: frozen O1 note edited to O2: $(cat ol2.log ol1o2.log 2>/dev/null | tail -2)"
# A level that changes nothing in a unit's code: the note. The unit has
# only 64-bit integers (since OPT.md B1, a 32-bit assignment is selected
# differently at -O1, so mkpkg's int functions would change).
mkpkg on; printf 'long counter = 5;\nlong f(long x) { return x; }\n' > on/src/m.c
fixture on fon && frozen on fon pkg on1.o -fPIE -O1 > on.log 2>&1 && frozen on fon pkg on0.o -fPIE > on0.log 2>&1 \
  && [ "$(member on1.o.vcc.json object.asmSha256)" = "$(member on0.o.vcc.json object.asmSha256)" ] \
  && py 'import json,sys; r=json.load(open(sys.argv[1])); r["config"]["codegen"]["optLevel"]="O1"; json.dump(r,open(sys.argv[2],"w"))' on0.o.vcc.json on0e.json \
  && { "$cc" --check-ast-record=on0e.json on0.o > on0e.log 2>&1; [ $? -ne 0 ]; } && has "optimisation level, stack-clash setting, namespace" < on0e.log \
  && pass "check: a frozen record whose level is edited, for a unit the level does not change, is refused by the object's note (which names the level)" \
  || fail "check: frozen note level: $(cat fon.fx.log on.log on0.log on0e.log 2>/dev/null | tail -2)"

# Refusals of the compile.
frozen a fa pkg r1.o > r1.log 2>&1 && fail "refuse: no PIE level accepted" \
  || { has "PIE level must be given" < r1.log && pass "refuse: a compile without a PIE level" || fail "refuse: no PIE: $(tail -1 r1.log)"; }
frozen a fa pkg r2.o -fPIE -fvisibility=hidden > r2.log 2>&1 && fail "refuse: -fvisibility=hidden accepted" \
  || { has "not an option" < r2.log && pass "refuse: -fvisibility=hidden" || fail "refuse: visibility: $(tail -1 r2.log)"; }
# ... also when a later -fvisibility=default would be the last one: any
# other visibility is refused, not overridden (IMAGE-CHECK.md section 5),
# and existing outputs are kept.
cp a.o r2b.o && cp a.o.vcc.json r2b.o.vcc.json
frozen a fa pkg r2b.o -fPIE -fvisibility=hidden -fvisibility=default > r2b.log 2>&1 \
  && fail "refuse: -fvisibility=hidden -fvisibility=default accepted" \
  || { has "'-fvisibility=hidden' is not an option" < r2b.log && cmp -s r2b.o a.o && cmp -s r2b.o.vcc.json a.o.vcc.json \
       && pass "refuse: -fvisibility=hidden before -fvisibility=default, both outputs kept" \
       || fail "refuse: visibility hidden then default: $(tail -1 r2b.log)"; }
# No PIC setting: -fpic and -fPIC are refused, after a valid -fPIE too.
for p in -fpic -fPIC; do
  rm -f rp.o rp.o.vcc.json
  frozen a fa pkg rp.o -fPIE $p > rp.log 2>&1 && fail "refuse: $p accepted" \
    || { has -- "'$p' is not an option of a frozen compile" < rp.log && [ ! -e rp.o ] && [ ! -e rp.o.vcc.json ] \
         && pass "refuse: $p (no PIC setting), nothing written" || fail "refuse: $p: $(tail -1 rp.log)"; }
done
"$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=c/m.json --package=pkg \
  -o r3.o -fvcc-ast-record=r3.o.vcc.json -fPIE > r3.log 2>&1 && fail "refuse: another manifest accepted" \
  || { has "names the manifest" < r3.log && [ ! -e r3.o ] && pass "refuse: a manifest other than the record's" \
       || fail "refuse: manifest: $(tail -1 r3.log)"; }
# A document that does not declare the pinned encoder's capabilities (one
# from an earlier frontend) is refused: the record would claim them.
python3 -I -c 'import json, sys
d = json.load(open(sys.argv[1])); d.pop("capabilities", None); json.dump(d, open(sys.argv[2], "w"))' fa.ast.json nocap.ast.json
"$cc" --compile-frozen --ast=nocap.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o rc.o -fvcc-ast-record=rc.o.vcc.json -fPIE > rc.log 2>&1 && fail "refuse: a document without the capabilities accepted" \
  || { has "does not declare the capabilities" < rc.log && [ ! -e rc.o ] && [ ! -e rc.o.vcc.json ] \
       && pass "refuse: a document without the pinned encoder's capabilities, nothing written" \
       || fail "refuse: capabilities: $(tail -1 rc.log)"; }
# Each capability is required, not just one: a document keeping only the
# other is refused, naming the missing one.
for keep in sizeof-erased-vm used-externals; do
  case $keep in sizeof-erased-vm) miss=used-externals ;; *) miss=sizeof-erased-vm ;; esac
  python3 -I -c 'import json, sys
d = json.load(open(sys.argv[1])); assert sys.argv[3] in d["capabilities"], d.get("capabilities")
d["capabilities"] = [sys.argv[3]]; json.dump(d, open(sys.argv[2], "w"))' fa.ast.json "one-$keep.ast.json" "$keep"
  rm -f rk.o rk.o.vcc.json
  "$cc" --compile-frozen --ast="one-$keep.ast.json" --pinned-record=fa.record.json --manifest=a/m.json --package=pkg     -o rk.o -fvcc-ast-record=rk.o.vcc.json -fPIE > rk.log 2>&1 && fail "refuse: a document with only $keep accepted"     || { has -F -- "does not declare the capabilities [$miss] of" < rk.log \
         && [ ! -e rk.o ] && [ ! -e rk.o.vcc.json ] \
         && pass "refuse: a document with only $keep, naming $miss, nothing written" \
         || fail "refuse: only $keep: $(tail -1 rk.log)"; }
done
# No output overwrites an input, or the other output through a hard link.
cp fa.ast.json in.ast.json
"$cc" --compile-frozen --ast=in.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o in.ast.json -fvcc-ast-record=r5.rec -fPIE > r5.log 2>&1 && fail "refuse: -o naming the AST input accepted" \
  || { has "names one of the inputs" < r5.log && cmp -s in.ast.json fa.ast.json && pass "refuse: -o naming an input, which is kept" \
       || fail "refuse: -o input: $(tail -1 r5.log)"; }
cp fa.record.json in.record.json; ln -f in.record.json in.record.link
"$cc" --compile-frozen --ast=fa.ast.json --pinned-record=in.record.json --manifest=a/m.json --package=pkg \
  -o r6.o -fvcc-ast-record=in.record.link -fPIE > r6.log 2>&1 && fail "refuse: the record naming the pinned record (a hard link) accepted" \
  || { has "names one of the inputs" < r6.log && cmp -s in.record.json fa.record.json && pass "refuse: the record naming an input through a hard link" \
       || fail "refuse: record input: $(tail -1 r6.log)"; }
# An input given as /dev/stdin, redirected from a file whose hard link is
# the output: the alias is resolved in this process, so it is refused.
cp fa.record.json st.record.json; ln -f st.record.json st.record.link
"$cc" --compile-frozen --ast=fa.ast.json --pinned-record=/dev/stdin --manifest=a/m.json --package=pkg \
  -o st.record.link -fvcc-ast-record=st.rec -fPIE < st.record.json > r8.log 2>&1 && fail "refuse: an output aliasing a redirected stdin input accepted" \
  || { has "names one of the inputs" < r8.log && cmp -s st.record.json fa.record.json && cmp -s st.record.link fa.record.json \
       && pass "refuse: an output that is a hard link of a redirected stdin input, which is kept" || fail "refuse: stdin alias: $(tail -1 r8.log)"; }
# An input given as a descriptor whose original pathname has been
# unlinked, while its other hard link, the output, remains: the
# descriptor's device and inode are the output's, so it is refused.
cp fa.ast.json ul.ast.json; ln -f ul.ast.json ul.o
# (The descriptor is opened for a subshell, which unlinks the file and
# runs the compile, and closes with it.)
(rm -f ul.ast.json; exec "$cc" --compile-frozen --ast=/proc/self/fd/3 --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o ul.o -fvcc-ast-record=ul.rec -fPIE) 3< ul.ast.json > r10.log 2>&1; ul=$?
[ "$ul" -ne 0 ] && has "names one of the inputs" < r10.log && cmp -s ul.o fa.ast.json \
  && pass "refuse: an output that is a hard link of an input given by the descriptor of an unlinked file, which is kept" \
  || fail "refuse: unlinked descriptor input: $(tail -1 r10.log)"
# ... also when another file has the name the descriptor's link shows
# (`x (deleted)`), which a real path of the descriptor would name.
cp fa.ast.json ud.ast.json; ln -f ud.ast.json ud.o
(rm -f ud.ast.json; cp fa.record.json "ud.ast.json (deleted)"
 exec "$cc" --compile-frozen --ast=/proc/self/fd/3 --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o ud.o -fvcc-ast-record=ud.rec -fPIE) 3< ud.ast.json > r13.log 2>&1; ud=$?
[ "$ud" -ne 0 ] && has "names one of the inputs" < r13.log && cmp -s ud.o fa.ast.json \
  && pass "refuse: the unlinked descriptor input, with another file named as its link shows it" \
  || fail "refuse: unlinked descriptor input, '(deleted)' file: $(tail -1 r13.log)"
# The manifest too: an output that is a hard link of it is refused.
cp a/m.json mf.json; ln -f mf.json mf.link; rm -f mf.rec
"$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=mf.json --package=pkg \
  -o mf.link -fvcc-ast-record=mf.rec -fPIE > r15.log 2>&1 && fail "refuse: -o aliasing the manifest accepted" \
  || { has "names one of the inputs" < r15.log && cmp -s mf.json a/m.json && [ ! -e mf.rec ] \
       && pass "refuse: an output that is a hard link of the manifest, which is kept, no record written" \
       || fail "refuse: manifest alias: $(tail -1 r15.log)"; }
# A fresh compile (both destinations absent) needs no `stat`: with a PATH
# that has every other command of this one (a directory of links, the
# first of each name on PATH) and no `stat`, it writes both outputs,
# which replay.
mkdir -p fk-stat0f
( IFS=:; for d in $PATH; do [ -d "$d" ] || continue
    for t in "$d"/*; do n=${t##*/}
      [ "$n" = stat ] || [ -e "fk-stat0f/$n" ] || [ -L "fk-stat0f/$n" ] || [ ! -x "$t" ] || [ -d "$t" ] || ln -s "$t" "fk-stat0f/$n"
    done
  done )
rm -f fr.o fr.o.vcc.json
[ ! -e fk-stat0f/stat ] && [ -e fk-stat0f/gcc ] \
  && PATH="$PWD/fk-stat0f" "$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o fr.o -fvcc-ast-record=fr.o.vcc.json -fPIE > r14f.log 2>&1 && [ -s fr.o ] && [ -s fr.o.vcc.json ] \
  && "$cc" --check-ast-record=fr.o.vcc.json fr.o > k14f.log 2>&1 && has "matches" < k14f.log \
  && pass "compile: a fresh compile, with no stat on PATH, writes both outputs, which replay" \
  || fail "compile: fresh without stat: $(cat r14f.log k14f.log 2>/dev/null | tail -1)"
# Each input's own format version is checked at the compile: the AST,
# the pinned record and the manifest, each at version 2 in an otherwise
# valid set, is refused by its diagnostic, and neither output is written.
sed 's/"version":1,/"version":2,/' fa.ast.json > v2.ast.json; sed 's/"version":1,/"version":2,/' fa.record.json > v2.record.json
sed 's/"version":1,/"version":2,/' a/m.json > v2.m.json
for c in "v2.ast.json fa.record.json a/m.json unsupported format version 2" \
         "fa.ast.json v2.record.json a/m.json unsupported record version 2" \
         "fa.ast.json fa.record.json v2.m.json unsupported manifest version 2"; do
  set -- $c; va=$1 vr=$2 vm=$3; shift 3
  rm -f v2.o v2.rec
  "$cc" --compile-frozen --ast="$va" --pinned-record="$vr" --manifest="$vm" --package=pkg -o v2.o -fvcc-ast-record=v2.rec -fPIE > v2.log 2>&1 \
    && fail "refuse: a version-2 input accepted ($va $vr $vm)" \
    || { has -- "$*" < v2.log && [ ! -e v2.o ] && [ ! -e v2.rec ] \
         && pass "refuse: an input at another format version ($*) is refused, writing neither output" \
         || fail "refuse: version-2 input: $(tail -1 v2.log)"; }
done
# A destination whose lookup fails other than by its absence (a
# symbolic link to itself, ELOOP; a directory without search permission,
# EACCES) is refused, after the inputs are read and before the host
# assembler runs, not taken as absent: it might
# still be one of the inputs. No gcc runs, no record is written.
# (The marker is written in the shim's working directory, inherited from
# the compile's, so no path is expanded in the generated script.)
mkdir -p fk-gccmark; printf '%s\n' '#!/bin/sh' 'touch gcc-ran' 'exit 1' > fk-gccmark/gcc; chmod +x fk-gccmark/gcc
ln -sfn lp.o lp.o; mkdir -p noacc; rm -f lp.rec gcc-ran
# (The EACCES case only where the mode bits hold: a runner that bypasses
# them, CAP_DAC_OVERRIDE, can search the directory anyway.)
chmod 000 noacc; if [ -e noacc/. ]; then nacc=; skip "refuse: noacc: this runner can search a mode-000 directory"; else nacc=noacc/x.o; fi; chmod 755 noacc
for o in lp.o $nacc; do
  [ "$o" = noacc/x.o ] && chmod 000 noacc
  PATH="$PWD/fk-gccmark:$PATH" "$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
    -o "$o" -fvcc-ast-record=lp.rec -fPIE > r16.log 2>&1; rc=$?
  chmod 755 noacc
  [ $rc -ne 0 ] && has "its file type cannot be read" < r16.log && [ ! -e lp.rec ] && [ ! -e gcc-ran ] \
    && pass "refuse: a destination whose lookup fails ($o) is refused before the host assembler runs, not taken as absent" \
    || fail "refuse: failed lookup of $o: $(tail -1 r16.log)"
done
# A nonregular object destination (/dev/null) is refused by the
# destination checks before the host assembler runs,
# writing no record.
rm -f nul.rec gcc-ran
PATH="$PWD/fk-gccmark:$PATH" "$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o /dev/null -fvcc-ast-record=nul.rec -fPIE > r17.log 2>&1 && fail "refuse: a nonregular object destination accepted" \
  || { has "'/dev/null' exists and is not a regular file" < r17.log && [ ! -e nul.rec ] && [ ! -e gcc-ran ] \
       && pass "refuse: a nonregular object destination (/dev/null) is refused before the host assembler runs, no record written" \
       || fail "refuse: /dev/null object: $(tail -1 r17.log)"; }
# A regular input whose device and inode cannot be found (stat failing
# for it alone) is refused, the input kept.
# (The real tools are passed to the generated shims in the environment,
# REALSTAT and REALGCC, not written into them, so a path with a `$` is
# not expanded again.)
mkdir -p fk-stat; REALSTAT=$(command -v stat); export REALSTAT
printf '%s\n' '#!/bin/sh' 'case "$*" in *sf.ast.json*) exit 1 ;; esac' 'exec "$REALSTAT" "$@"' > fk-stat/stat; chmod +x fk-stat/stat
cp fa.ast.json sf.ast.json; ln -f sf.ast.json sf.o
PATH="$PWD/fk-stat:$PATH" "$cc" --compile-frozen --ast=sf.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o sf.o -fvcc-ast-record=sf.rec -fPIE > r14.log 2>&1 && fail "refuse: an input of unknown identity accepted" \
  || { has "device and inode cannot be found" < r14.log && cmp -s sf.ast.json fa.ast.json && pass "refuse: a regular input whose device and inode cannot be found, which is kept" \
       || fail "refuse: unknown identity: $(tail -1 r14.log)"; }
# An input given as /dev/fd/3, or as standard input redirected from an
# open file, whose path has been unlinked while the output, its other
# hard link, remains: its inode is found (the real stat) and is the
# output's, so it is refused as one of the inputs.
for how in fd stdin; do
  cp fa.ast.json u2.ast.json; ln -f u2.ast.json u2.o
  if [ $how = fd ]; then
    (rm -f u2.ast.json; exec "$cc" --compile-frozen --ast=/dev/fd/3 --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
      -o u2.o -fvcc-ast-record=u2.rec -fPIE) 3< u2.ast.json > r12.log 2>&1; u2=$?
  else
    (rm -f u2.ast.json; exec "$cc" --compile-frozen --ast=/dev/stdin --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
      -o u2.o -fvcc-ast-record=u2.rec -fPIE) < u2.ast.json > r12.log 2>&1; u2=$?
  fi
  [ "$u2" -ne 0 ] && has "names one of the inputs" < r12.log && cmp -s u2.o fa.ast.json \
    && pass "refuse: an unlinked input given as $how, aliasing the output, which is kept" \
    || fail "refuse: unlinked input as $how: $(tail -1 r12.log)"
done
# ... also in a PID namespace of its own whose /proc is the outer one
# (this process's PID there is not getPID's), where unshare can make one.
if timeout 10 unshare -Urpf true 2>/dev/null; then
  cp fa.ast.json ns.ast.json; ln -f ns.ast.json ns.o
  (rm -f ns.ast.json; exec unshare -Urpf "$cc" --compile-frozen --ast=/proc/self/fd/3 --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
    -o ns.o -fvcc-ast-record=ns.rec -fPIE) 3< ns.ast.json > r11.log 2>&1; ns=$?
  [ "$ns" -ne 0 ] && has "names one of the inputs" < r11.log && cmp -s ns.o fa.ast.json \
    && pass "refuse: the unlinked descriptor input, in a PID namespace whose /proc is another's" \
    || fail "refuse: unlinked descriptor input in a PID namespace: $(tail -1 r11.log)"
else skip "refuse: no unprivileged PID namespace (unshare -Urpf)"; fi
# A streamed input (a pipe) aliases no output: a rebuild over existing
# outputs (another valid pair, of PIE level 0) from a piped AST replaces
# both, and the result replays.
cp s0.o p.o && cp s0.o.vcc.json p.o.vcc.json && [ -s p.o ] && [ -s p.o.vcc.json ] \
  && differ p.o a.o && differ p.o.vcc.json a.o.vcc.json \
  && cat fa.ast.json | "$cc" --compile-frozen --ast=/dev/stdin --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o p.o -fvcc-ast-record=p.o.vcc.json -fPIE > r9.log 2>&1 && cmp -s p.o a.o && cmp -s p.o.vcc.json a.o.vcc.json \
  && "$cc" --check-ast-record=p.o.vcc.json p.o >> r9.log 2>&1 \
  && pass "compile: a piped AST over existing outputs replaces both, and the pair replays" || fail "compile: piped AST: $(tail -1 r9.log)"
# ... without asking stat about the pipe: with a stat that fails for the
# standard input's descriptor (and answers for every other path), the
# same rebuild succeeds.
mkdir -p fk-stat0
printf '%s\n' '#!/bin/sh' 'case "$*" in */fd/0*|*/dev/stdin*) touch "$STATMARK"; exit 1 ;; esac' 'exec "$REALSTAT" "$@"' > fk-stat0/stat; chmod +x fk-stat0/stat
STATMARK=$PWD/stat0-ran; export STATMARK; rm -f "$STATMARK"
cp s0.o p0.o && cp s0.o.vcc.json p0.o.vcc.json && [ -s p0.o ] && [ -s p0.o.vcc.json ] \
  && differ p0.o a.o && differ p0.o.vcc.json a.o.vcc.json \
  && cat fa.ast.json | PATH="$PWD/fk-stat0:$PATH" "$cc" --compile-frozen --ast=/dev/stdin --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o p0.o -fvcc-ast-record=p0.o.vcc.json -fPIE > r9b.log 2>&1 && cmp -s p0.o a.o && cmp -s p0.o.vcc.json a.o.vcc.json && [ ! -e "$STATMARK" ] \
  && "$cc" --check-ast-record=p0.o.vcc.json p0.o >> r9b.log 2>&1 \
  && pass "compile: a piped AST is not looked up by inode (stat never asked about the descriptor), and the pair replays" || fail "compile: piped AST, stat shim: $(tail -1 r9b.log)"
cp a.o.vcc.json old.rec; ln -f old.rec old.link
"$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o old.link -fvcc-ast-record=old.rec -fPIE > r7.log 2>&1 && fail "refuse: hard-linked outputs accepted" \
  || { has "name one file" < r7.log && cmp -s old.rec a.o.vcc.json && pass "refuse: the object and the record as two hard links of one file, which is kept" \
       || fail "refuse: hard links: $(tail -1 r7.log)"; }
frozen a fa 'p@q' r4.o -fPIE > r4.log 2>&1 && fail "refuse: a package name with @ accepted" \
  || { has "package name" < r4.log && pass "refuse: a package name with '@'" || fail "refuse: package: $(tail -1 r4.log)"; }

# Each required operand, and an output named '-': refused, nothing written.
req='--ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg -o q.o -fvcc-ast-record=q.rec -fPIE'
for drop in --ast= --pinned-record= --manifest= --package= -o -fvcc-ast-record=; do
  for how in omit empty; do
    set -- $req; args=()
    while [ $# -gt 0 ]; do
      if [ "$drop" = -o ] && [ "$1" = -o ]; then [ $how = empty ] && args+=(-o ""); shift 2; continue; fi
      case $1 in "$drop"*) [ $how = empty ] && args+=("$drop") ;; *) args+=("$1") ;; esac; shift
    done
    rm -f q.o q.rec
    "$cc" --compile-frozen "${args[@]}" > rq.log 2>&1 && fail "refuse: $drop $how accepted" \
      || { has "is required" < rq.log && [ ! -e q.o ] && [ ! -e q.rec ] && pass "refuse: $drop $how, nothing written" \
           || fail "refuse: $drop $how: $(tail -1 rq.log)"; }
  done
done
# A trailing -o with no file: refused as such, not as an unknown option.
rm -f q.rec
"$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -fvcc-ast-record=q.rec -fPIE -o > rq.log 2>&1 && fail "refuse: a trailing -o accepted" \
  || { has -- "-o is given without its file" < rq.log && [ ! -e q.rec ] && pass "refuse: a trailing -o with no file, nothing written" \
       || fail "refuse: trailing -o: $(tail -1 rq.log)"; }
for o in "-o - -fvcc-ast-record=q.rec" "-o q.o -fvcc-ast-record=-"; do
  rm -f q.o q.rec ./-
  "$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg $o -fPIE > rq.log 2>&1 \
    && fail "refuse: '$o' accepted" \
    || { has "must be files" < rq.log && [ ! -e q.o ] && [ ! -e q.rec ] && [ ! -e ./- ] && pass "refuse: an output named '-' ($o)" \
         || fail "refuse: '$o': $(tail -1 rq.log)"; }
done
# A document, the package or the record given twice is refused before
# anything is read or written (a repeat leaves an input named but unread,
# which -o could otherwise overwrite).
cp fa.ast.json twice.ast.json
for rep in "--ast=fa.ast.json -o twice.ast.json" "--pinned-record=fa.record.json -o q.o" "--manifest=a/m.json -o q.o" "--package=other -o q.o" "-fvcc-ast-record=q2.rec -o q.o"; do
  rm -f q.o q.rec q2.rec
  "$cc" --compile-frozen --ast=twice.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
    -fvcc-ast-record=q.rec -fPIE $rep > rq.log 2>&1 && fail "refuse: a repeated operand ($rep) accepted" \
    || { has "is given more than once" < rq.log && cmp -s twice.ast.json fa.ast.json && [ ! -e q.o ] && [ ! -e q.rec ] \
         && pass "refuse: a repeated operand (${rep%% *}), nothing written" || fail "refuse: repeated ${rep%% *}: $(tail -1 rq.log)"; }
done
# ... before the input documents are read: a repeat after a missing first
# document is reported as the repeat.
rm -f missing.ast.json q.o q.rec
"$cc" --compile-frozen --ast=missing.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o q.o -fvcc-ast-record=q.rec -fPIE --ast=fa.ast.json > rq.log 2>&1 && fail "refuse: a repeat after a missing document accepted" \
  || { has "is given more than once" < rq.log && [ ! -e q.o ] && pass "refuse: a repeated operand is reported before any document is read" \
       || fail "refuse: repeat precedence: $(tail -1 rq.log)"; }
# Without procfs (a mount namespace with /proc masked, where unshare can
# make one), the compile is refused before anything is written.
if timeout 20 unshare -Urm sh -c 'mount -t tmpfs none /proc && test ! -e /proc/self/exe' 2>/dev/null; then
  rm -f np.o np.rec
  unshare -Urm sh -c 'mount -t tmpfs none /proc && exec "$0" "$@"' "$cc" --compile-frozen --ast=fa.ast.json \
    --pinned-record=fa.record.json --manifest=a/m.json --package=pkg -o np.o -fvcc-ast-record=np.rec -fPIE > rq.log 2>&1 \
    && fail "refuse: a compile without procfs accepted" \
    || { has "/proc/self/exe is not available" < rq.log && [ ! -e np.o ] && [ ! -e np.rec ] && pass "refuse: without procfs, before anything is written" \
         || fail "refuse: no procfs: $(tail -1 rq.log)"; }
else skip "refuse: no mount namespace with /proc masked (unshare -Urm)"; fi
# A record destination that is not a record is refused before the object
# is written: a seeded object is left as it was.
cp s0.o dp.o; echo 'not a record' > dp.rec
"$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o dp.o -fvcc-ast-record=dp.rec -fPIE > rq.log 2>&1 && fail "refuse: a non-record destination accepted" \
  || { cmp -s dp.o s0.o && grep -qx 'not a record' dp.rec && pass "refuse: a record destination that is not a record, the seeded object kept" \
       || fail "refuse: destination preflight: $(tail -1 rq.log)"; }
# Two names of one absent output: refused before either is written.
rm -f new.o
"$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o new.o -fvcc-ast-record=./new.o -fPIE > rq.log 2>&1 && fail "refuse: two names of one absent output accepted" \
  || { has "name one file" < rq.log && [ ! -e new.o ] && pass "refuse: the object and the record as two names of one absent file" \
       || fail "refuse: absent collision: $(tail -1 rq.log)"; }
# A response file supplies the mode; the last -o (joined) wins.
printf '%s\n' --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o wrong.o -ojob.o -fvcc-ast-record=job.o.vcc.json -fPIE > job.rsp
rm -f wrong.o job.o
"$cc" @job.rsp > rj.log 2>&1 && [ ! -e wrong.o ] && cmp -s job.o a.o && "$cc" --check-ast-record=job.o.vcc.json job.o >> rj.log 2>&1 \
  && pass "compile: from a response file, the last -o (joined) used, and the pair replays" || fail "compile: response file: $(tail -1 rj.log)"
# No output is a response file the arguments came from: directly, nested,
# or through a hard link.
frz='--compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg -fPIE'
printf '%s -o rs1.rsp -fvcc-ast-record=rs1.rec\n' "$frz" > rs1.rsp; cp rs1.rsp rs1.seed
printf '%s -o rs2.o -fvcc-ast-record=inner.rsp\n' "$frz" > inner.rsp; printf '@inner.rsp\n' > outer.rsp; cp inner.rsp inner.seed
printf '%s -o rs3.link -fvcc-ast-record=rs3.rec\n' "$frz" > rs3.rsp; ln -f rs3.rsp rs3.link; cp rs3.rsp rs3.seed
for c in "rs1.rsp rs1.seed" "outer.rsp inner.seed" "rs3.rsp rs3.seed"; do
  set -- $c; src=$1; seed=$2; kept=${seed%.seed}.rsp; [ $seed = inner.seed ] && kept=inner.rsp
  "$cc" @$src > rr.log 2>&1 && fail "refuse: an output naming the response file ($src) accepted" \
    || { has "names a response file" < rr.log && cmp -s $kept $seed && pass "refuse: an output naming a response file the arguments came from ($src), which is kept" \
         || fail "refuse: response file $src: $(tail -1 rr.log)"; }
done
# Each accepted spelling, recorded: the -O levels, the no-PIE spellings
# (after -fPIE), -fvisibility=default, and the disabling section flags
# after the enabling ones.
for o in "-O0 O0" "-O O1" "-O1 O1" "-O3 O3" "-Os Os" "-Og Og" "-O2,-O0 O0" "-O0,-O2 O2"; do
  set -- $o; fs=${1//,/ }
  frozen a fa pkg fl.o -fPIE $fs > fl.log 2>&1 && [ "$(member fl.o.vcc.json config.codegen.optLevel)" = $2 ] \
    && "$cc" --check-ast-record=fl.o.vcc.json fl.o >> fl.log 2>&1 \
    && pass "settings: $fs recorded as $2, and the object's note names it (the record checks)" || fail "settings: $fs: $(tail -1 fl.log)"
done
for p in -fno-PIE -fno-pic -fno-PIC; do
  frozen a fa pkg fl.o -fPIE $p > fl.log 2>&1 && [ "$(member fl.o.vcc.json config.codegen.pie)" = 0 ] \
    && pass "settings: $p after -fPIE gives level 0" || fail "settings: $p: $(tail -1 fl.log)"
done
frozen a fa pkg fl.o -fPIE -fvisibility=default -ffunction-sections -fdata-sections -fno-function-sections -fno-data-sections > fl.log 2>&1 \
  && [ "$(member fl.o.vcc.json config.codegen.visibility)" = default ] \
  && [ "$(member fl.o.vcc.json config.codegen.functionSections)" = False ] && [ "$(member fl.o.vcc.json config.codegen.dataSections)" = False ] \
  && pass "settings: -fvisibility=default, and -fno-function-sections, -fno-data-sections after the enabling flags" \
  || fail "settings: visibility and sections: $(tail -1 fl.log)"
# Each disabling flag clears only its own field: with both enabled, one
# disabled leaves the other set.
for c in "-fno-function-sections False True" "-fno-data-sections True False"; do
  set -- $c
  frozen a fa pkg fl.o -fPIE -ffunction-sections -fdata-sections $1 > fl.log 2>&1 \
    && [ "$(member fl.o.vcc.json config.codegen.functionSections)" = $2 ] && [ "$(member fl.o.vcc.json config.codegen.dataSections)" = $3 ] \
    && pass "settings: $1 after both enabling flags clears only its own field" || fail "settings: $1 after both: $(tail -1 fl.log)"
done
# Each section flag alone, recorded in its own field.
for c in "-ffunction-sections True False" "-fdata-sections False True"; do
  set -- $c
  frozen a fa pkg fl.o -fPIE $1 > fl.log 2>&1 && [ "$(member fl.o.vcc.json config.codegen.functionSections)" = $2 ] \
    && [ "$(member fl.o.vcc.json config.codegen.dataSections)" = $3 ] \
    && pass "settings: $1 alone recorded (functionSections $2, dataSections $3)" || fail "settings: $1 alone: $(tail -1 fl.log)"
done

# The staged object's checks and the object's synchronisation, with the
# host tools altered on PATH: each refused, the record not published.
REALGCC=$(command -v gcc); export REALGCC
mkfake() { mkdir -p "$1"; printf '%s\n' "#!/bin/sh" "$2" > "$1/$3"; chmod +x "$1/$3"; }
mkfake fk-note "\"\$REALGCC\" \"\$@\" || exit; o=\$(for a; do [ \"\$prev\" = -o ] && echo \"\$a\"; prev=\$a; done); objcopy --remove-section .note.vcc.unit \"\$o\"" gcc
mkfake fk-mach "\"\$REALGCC\" \"\$@\" || exit; o=\$(for a; do [ \"\$prev\" = -o ] && echo \"\$a\"; prev=\$a; done); printf '\\267' | dd of=\"\$o\" bs=1 seek=18 conv=notrunc 2>/dev/null" gcc
mkfake fk-type "\"\$REALGCC\" \"\$@\" || exit; o=\$(for a; do [ \"\$prev\" = -o ] && echo \"\$a\"; prev=\$a; done); printf '\\002' | dd of=\"\$o\" bs=1 seek=16 conv=notrunc 2>/dev/null" gcc
mkfake fk-syncfail "exit 1" sync
mkfake fk-syncflip "for f; do :; done; printf 'X' >> \"\$f\" || exit 1; exit 0" sync
mkfake fk-exit "\"\$REALGCC\" \"\$@\"; exit 1" gcc
mkfake fk-note2 "\"\$REALGCC\" \"\$@\" || exit; o=\$(for a; do [ \"\$prev\" = -o ] && echo \"\$a\"; prev=\$a; done); objcopy --dump-section .note.vcc.unit=\"\$o.n\" \"\$o\" \"\$o.d\" && cat \"\$o.n\" \"\$o.n\" > \"\$o.n2\" && objcopy --update-section .note.vcc.unit=\"\$o.n2\" \"\$o\"" gcc
mkdir -p fk-notex; cat > fk-notex/gcc <<SH
#!/bin/sh
"\$REALGCC" "\$@" || exit
o=\$(for a; do [ "\$prev" = -o ] && echo "\$a"; prev=\$a; done)
objcopy --dump-section .note.vcc.unit="\$o.n" "\$o" "\$o.d" || exit
python3 -I -c 'import sys; p=sys.argv[1]; b=open(p,"rb").read(); open(p,"wb").write(b.replace(b"m.c\\0",b"n.c\\0",1))' "\$o.n"
objcopy --update-section .note.vcc.unit="\$o.n" "\$o"
SH
chmod +x fk-notex/gcc
for c in "fk-exit host assembler failed" "fk-note2 does not carry exactly" "fk-notex does not carry exactly" "fk-note does not carry exactly" "fk-mach ELF64 x86-64 relocatable" "fk-type ELF64 x86-64 relocatable"; do
  set -- $c; d=$1; shift
  cp s0.o fk.o; cp s0.o.vcc.json fk.o.vcc.json
  PATH="$PWD/$d:$PATH" "$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
    -o fk.o -fvcc-ast-record=fk.o.vcc.json -fPIE > fk.log 2>&1 && fail "refuse: $d accepted" \
    || { has "$*" < fk.log && cmp -s fk.o s0.o && cmp -s fk.o.vcc.json s0.o.vcc.json && pass "refuse: a staged object the checker would not take ($d), both outputs kept" \
         || fail "refuse: $d: $(tail -1 fk.log)"; }
done
for c in "fk-syncfail could not be synchronised" "fk-syncflip does not read back"; do
  set -- $c; d=$1; shift
  cp s0.o fk.o; cp s0.o.vcc.json fk.o.vcc.json
  PATH="$PWD/$d:$PATH" "$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
    -o fk.o -fvcc-ast-record=fk.o.vcc.json -fPIE > fk.log 2>&1 && fail "refuse: $d accepted" \
    || { has "$*" < fk.log && cmp -s fk.o.vcc.json s0.o.vcc.json && pass "refuse: an object not on disk complete ($d), the earlier record kept" \
         || fail "refuse: $d: $(tail -1 fk.log)"; }
done

# The object is synchronised by its path as resolved here: an -o under
# this process's descriptor 0, standard input opened on a directory, is
# written there, and `sync`, whose descriptor 0 is another file, is given
# the resolved path, not the spelling; the pair replays.
mkdir -p pdir; rm -f pdir/pd.o pd.rec
"$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o /proc/self/fd/0/pd.o -fvcc-ast-record=pd.rec -fPIE < pdir > r18.log 2>&1 && [ -s pdir/pd.o ] \
  && "$cc" --check-ast-record=pd.rec pdir/pd.o > k18.log 2>&1 && has "matches" < k18.log \
  && pass "publish: an -o under /proc/self/fd/0 (a directory) is written, synchronised by its resolved path, and replays" \
  || fail "publish: /proc/self/fd/0 output: $(cat r18.log k18.log 2>/dev/null | tail -1)"

# Refusals of the check: a tampered intake input, a namespace or tag not
# lean-cc's, a record without its pre-intake AST.
tamper() { py 'import json,sys
r=json.load(open(sys.argv[1])); exec(sys.argv[2])
open(sys.argv[3],"w").write(json.dumps(r,separators=(",",":"))+"\n")' a.o.vcc.json "$1" "$2"; }
# g.h's identity made the primary file's: the replay keeps ghelp (in the
# slice) and still prunes unused_ld, so only the comparison with
# unit.document refuses it.
tamper 'r["intakeInputs"]["record"]=r["intakeInputs"]["record"].replace("\"canonical\":\"sys/g.h\"","\"canonical\":\"src/m.c\"")' t1.json
"$cc" --check-ast-record=t1.json a.o > t1.log 2>&1 && fail "check: a tampered pinned record accepted" \
  || { [ -s t1.json ] && ! cmp -s t1.json a.o.vcc.json && has "not the intake of its AST" < t1.log && pass "check: a tampered pinned record is refused by the intake's replay" \
       || fail "check: tampered pinned record: $(tail -1 t1.log)"; }
# h.h's identity made the primary file's: the replay keeps unused_ld (a
# long double, outside the slice), so the replayed intake refuses it
# before any comparison with unit.document.
tamper 'r["intakeInputs"]["record"]=r["intakeInputs"]["record"].replace("\"canonical\":\"sys/h.h\"","\"canonical\":\"src/m.c\"")' t1b.json
"$cc" --check-ast-record=t1b.json a.o > t1b.log 2>&1 && fail "check: a pinned record whose intake is outside the slice accepted" \
  || { ! cmp -s t1b.json a.o.vcc.json && has "outside the slice" < t1b.log && ! has "not the intake of its AST" < t1b.log \
       && pass "check: a pinned record whose replayed intake is outside the slice is refused by the intake" \
       || fail "check: replayed intake: $(tail -1 t1b.log)"; }
# The checker runs on the recorded AST before the pruning: a pre-intake
# AST with the unused system helper `spare` defined twice (which the
# pruning would remove, both copies, leaving the record's unit) is
# refused by the checker's diagnostic, not accepted.
tamper 'import hashlib
d=r["ast"]["document"]; i=d.index("{\"name\":\"spare\"")
_, e=json.JSONDecoder().raw_decode(d, i)
d=d[:e]+","+d[i:e]+d[e:]
r["ast"]["document"]=d; r["ast"]["sha256"]=hashlib.sha256(d.encode()).hexdigest()' t1c.json
"$cc" --check-ast-record=t1c.json a.o > t1c.log 2>&1 && fail "check: a pre-intake AST the checker rejects accepted" \
  || { [ "$(fns t1c.json ast | tr ' ' '\n' | grep -c '^spare$')" = 2 ] \
       && has "the record's AST: the frontend's checker rejects the program" < t1c.log && ! has "after pruning" < t1c.log \
       && pass "check: a pre-intake AST the checker rejects (a system helper the pruning removes, defined twice) is refused before the pruning" \
       || fail "check: pre-pruning checker: $(tail -1 t1c.log)"; }
# The record of a unit with `_Bool b = 1;` (and a system `static int
# hidden;`, pruned), its AST replaced by that of `_Bool b = &hidden;`: the
# pruning's reference scan reads the typed initializer (#922; it missed it
# before, #503, and the checker after pruning refused the unit), so it
# keeps `hidden`, the checker accepts the pruned unit, and the comparison
# with the record's unit refuses it.
mkpkg bh; printf 'static int hidden;\n' >> bh/sys/h.h; printf '_Bool b = 1;\n' >> bh/src/m.c
cp -r bh bh2; sed -i 's/^_Bool b = 1;$/_Bool b = \&hidden;/' bh2/src/m.c
if fixture bh fbh && frozen bh fbh pkg bh.o -fPIE > bh.log 2>&1 && fixture bh2 fbh2; then
  py 'import json,sys,hashlib
r=json.load(open(sys.argv[1])); d=open(sys.argv[2]).read()
r["ast"]["document"]=d; r["ast"]["sha256"]=hashlib.sha256(d.encode()).hexdigest()
open(sys.argv[3],"w").write(json.dumps(r,separators=(",",":"))+"\n")' bh.o.vcc.json fbh2.ast.json t1d.json
  "$cc" --check-ast-record=t1d.json bh.o > t1d.log 2>&1 && fail "check: another unit's AST accepted" \
    || { has "not the intake of its AST" < t1d.log && ! has "rejects the unit after pruning" < t1d.log \
         && pass "check: a system object only a typed initializer names is kept by the pruning, and the other unit is refused by the comparison" \
         || fail "check: typed-only pruning: $(tail -1 t1d.log)"; }
else fail "check: post-pruning fixture: $(cat fbh.fx.log bh.log fbh2.fx.log 2>/dev/null | tail -2)"; fi
tamper 'r["config"]["unitTag"]["namespace"]="other@"+r["frozen"]["manifest"]' t2.json
"$cc" --check-ast-record=t2.json a.o > t2.log 2>&1 && fail "check: another namespace accepted" \
  || { has "derives from its namespace" < t2.log && pass "check: a namespace that does not give the tag is refused" || fail "check: namespace: $(tail -1 t2.log)"; }
tamper 'del r["ast"]' t3.json
"$cc" --check-ast-record=t3.json a.o > t3.log 2>&1 && fail "check: a record without its AST accepted" \
  || { has "no member 'ast" < t3.log && pass "check: a record without its pre-intake AST is refused" || fail "check: no AST: $(tail -1 t3.log)"; }
tamper 'r["intakeInputs"]["manifest"]=r["intakeInputs"]["manifest"].replace("\"dialect\":\"c17\"","\"dialect\":\"c11\"")' t4.json
"$cc" --check-ast-record=t4.json a.o > t4.log 2>&1 && fail "check: another manifest accepted" \
  || { has "names another manifest" < t4.log && pass "check: a manifest the pinned record does not name is refused" || fail "check: manifest: $(tail -1 t4.log)"; }
tamper 'r["config"]["codegen"]["pie"]=1' t5.json
"$cc" --check-ast-record=t5.json a.o > t5.log 2>&1 && fail "check: another PIE level accepted" \
  || { has "names another tag, assembly, PIE level" < t5.log && pass "check: a PIE level of the same code model as the note's but not the note's is refused" \
       || fail "check: PIE: $(tail -1 t5.log)"; }
# Each frozen-only gate of the check: the canonical texts of the
# manifest and the pinned record, the frozen member, the visibility.
gate() { tamper "$1" "$2"; "$cc" --check-ast-record="$2" a.o > "$2.log" 2>&1 && fail "check: $4 accepted" \
  || { [ -s "$2" ] && has "$3" < "$2.log" && pass "check: $4 is refused" || fail "check: $4: $(tail -1 "$2.log")"; }; }
gate 'r["intakeInputs"]["manifest"]=r["intakeInputs"]["manifest"].replace(",",", ",1)' g1.json "manifest is not in its canonical form" "a manifest not in its canonical text"
gate 'r["intakeInputs"]["record"]=r["intakeInputs"]["record"].replace(",",", ",1)' g2.json "pinned record is not in its canonical form" "a pinned record not in its canonical text"
gate 'r["frozen"]["noteFormat"]="vcc-unit-frozen-1"' g3.json "frozen member names another" "another frozen.noteFormat"
gate 'r["frozen"]["manifest"]="0"*64' g4.json "frozen member names another" "another frozen.manifest"
gate 'r["frozen"]["main"]="src/x.c"' g5.json "frozen member names another" "another frozen.main"
gate 'r["config"]["codegen"]["visibility"]="hidden"' g6.json "visibility is not the default" "a frozen record with visibility hidden"
gate 'r["config"]["unitTag"]["namespace"]="@"+r["frozen"]["manifest"]' g7.json "not a package name with its manifest's digest" "a namespace with an empty package name"
gate 'r["config"]["unitTag"]["namespace"]="pkg@"+"0"*64' g8.json "not a package name with its manifest's digest" "a namespace with another digest"
gate 'r["config"]["unitTag"]["root"]="lib"' g9.json "names another root or path" "another unit tag root"
gate 'r["config"]["unitTag"]["path"]="x.c"' g10.json "names another root or path" "another unit tag path"
# The producer's version alone; and the other producer's members.
gate 'r["producer"]["version"]="0.0.0-other"' g20.json "producer values (lean-cc version, an executable SHA-256)" "a frozen record of another lean-cc version"
gate 'r["source"]={"noteFormat":"vcc-unit-1","path":"/etc/passwd"}' g21.json "members of the other producer's" "a source member in a frozen record"
gate 'r["intakeInputs"]["systemFiles"]=[]' g22.json "members of the other producer's" "system-files inputs in a frozen record"
gate 'del r["intakeInputs"]["manifest"]' g23.json "intake inputs lack \`manifest\`" "a frozen record without its manifest"
gate 'r["intakeInputs"]["extra"]=0' g24.json "unexpected member \`extra\`" "an unexpected intake input in a frozen record"
# NUL bytes in the tag's inputs are refused by check 6's own diagnostic.
gate 'r["config"]["unitTag"]["namespace"]="pkg\x00@"+r["frozen"]["manifest"]' g11.json "not a package name with its manifest's digest" "a namespace whose package name has a NUL byte"
gate 'r["intakeInputs"]["record"]=r["intakeInputs"]["record"].replace("\"main\":\"src/m.c\"","\"main\":\"src/m\\u0000.c\""); r["frozen"]["main"]="src/m\x00.c"' g12.json "NUL byte" "a primary file name with a NUL byte"
# The informational settings come after the assembly and the note: with
# one missing, another assembly digest, or another PIE level, is what is
# reported.
gate 'del r["config"]["codegen"]["dataSections"]; r["object"]["asmSha256"]="0"*64' g13.json "compiles to other assembly" "a missing dataSections with another assembly digest (the assembly's diagnostic)"
gate 'del r["config"]["codegen"]["dataSections"]; r["config"]["codegen"]["pie"]=1' g14.json "names another tag, assembly, PIE level" "a missing dataSections with another PIE level (the note's diagnostic)"
# The optimisation level is no informational setting: the unit is
# recompiled at it, so a missing or unknown one is refused before the
# compile, by its own diagnostic.
gate 'del r["config"]["codegen"]["optLevel"]' g25s.json "has no member 'config.codegen.optLevel'" "a frozen record with no optLevel"
gate 'r["config"]["codegen"]["optLevel"]="O4"' g26s.json "optimisation level is not one this lean-cc compiles at" "a frozen record with optLevel O4"
gate 'r["config"]["codegen"]["optLevel"]=1' g26n.json "'config.codegen.optLevel' is not a string" "a frozen record with a numeric optLevel"
gate 'del r["config"]["codegen"]["optLevel"]; r["object"]["asmSha256"]="0"*64' g25.json "has no member 'config.codegen.optLevel'" "a frozen record with no optLevel (and another assembly digest)"
gate 'r["config"]["codegen"]["optLevel"]="O4"; r["object"]["asmSha256"]="0"*64' g26.json "optimisation level is not one this lean-cc compiles at" "a frozen record with optLevel O4 (and another assembly digest)"
# ... and each informational one, alone, by the settings' own diagnostic.
gs="code-generation settings are not all present"
gate 'del r["config"]["codegen"]["dataSections"]' g27.json "$gs" "a frozen record with no dataSections"
gate 'r["config"]["codegen"]["dataSections"]="yes"' g28.json "$gs" "a frozen record with a dataSections that is not a Boolean"
gate 'r["config"]["codegen"]["functionSections"]="yes"' g29.json "$gs" "a frozen record with a functionSections that is not a Boolean"
# The PIC level: 0, a frozen compile having no PIC setting (at PIE level
# 0, where a nonzero PIC level is otherwise well formed).
gate 'r["config"]["codegen"]["pie"]=0; r["config"]["codegen"]["pic"]=2' g30.json "PIC level is not 0, the only one a frozen unit" "a frozen record with PIC level 2"
# A C23 manifest (canonical, with the pinned record, the frozen member,
# the namespace and the tag made to match it): no edition lean-cc
# implements, refused by the edition check, before the assembly.
d23=$(py 'import json,sys,hashlib; r=json.load(open(sys.argv[1])); print(hashlib.sha256(r["intakeInputs"]["manifest"].replace("\"dialect\":\"c17\"","\"dialect\":\"c23\"").encode()).hexdigest())' a.o.vcc.json)
t23=$("$fx" --tag "pkg@$d23" src m.c)
# The unit's own intake decision (common to both producers) before the
# producer's intake inputs: the pre-intake AST (with its long double
# helper) as the unit, and an unknown intake kind.
gate 'import hashlib
r["unit"]["document"]=r["ast"]["document"]; r["unit"]["sha256"]=hashlib.sha256(r["unit"]["document"].encode()).hexdigest()
r["intakeInputs"]["kind"]="other"' g33.json "the record's unit is outside the intake" "a unit outside the intake, before an unknown intake kind"
export D23=$d23 T23=$t23; gate 'import os
d=os.environ["D23"]; old=r["frozen"]["manifest"]
r["intakeInputs"]["manifest"]=r["intakeInputs"]["manifest"].replace("\"dialect\":\"c17\"","\"dialect\":\"c23\"")
r["intakeInputs"]["record"]=r["intakeInputs"]["record"].replace(old,d)
r["frozen"]["manifest"]=d; r["config"]["unitTag"]["namespace"]="pkg@"+d; r["config"]["unitTag"]["tag"]=os.environ["T23"]' g32.json \
  "another edition of C than its manifest's dialect selects" "a frozen record of a C23 manifest"
# An AArch64 manifest (canonical, with the pinned record, the frozen
# member, the namespace and the tag made to match it) beside the x86-64
# AST: the replayed intake's target check refuses it, the manifest's
# target being checked, not only the program's.
da=$(py 'import json,sys,hashlib; r=json.load(open(sys.argv[1])); print(hashlib.sha256(r["intakeInputs"]["manifest"].replace("\"target\":\"x86_64-linux\"","\"target\":\"aarch64-linux\"").encode()).hexdigest())' a.o.vcc.json)
t64=$("$fx" --tag "pkg@$da" src m.c)
export DA=$da TA=$t64; gate 'import os
d=os.environ["DA"]; old=r["frozen"]["manifest"]
r["intakeInputs"]["manifest"]=r["intakeInputs"]["manifest"].replace("\"target\":\"x86_64-linux\"","\"target\":\"aarch64-linux\"")
r["intakeInputs"]["record"]=r["intakeInputs"]["record"].replace(old,d)
r["frozen"]["manifest"]=d; r["config"]["unitTag"]["namespace"]="pkg@"+d; r["config"]["unitTag"]["tag"]=os.environ["TA"]' g34.json \
  "the program and the manifest must be for the target" "a frozen record of an AArch64 manifest beside an x86-64 AST"
gate 'del r["config"]["codegen"]["pic"]' g31.json "no member 'config.codegen.pic'" "a frozen record without its PIC level"
[ "$(member a.o.vcc.json config.codegen.pic)" = 0 ] && pass "record: a frozen record's PIC level is 0" || fail "record: frozen PIC level"
# The digest's length and its characters, each alone.
gate 'r["producer"]["executableSha256"]="a"*63' g15.json "version and a digest" "an executable digest of 63 hexadecimal digits"
gate 'r["producer"]["executableSha256"]="A"*64' g16.json "version and a digest" "an executable digest of 64 uppercase digits"
gate 'r["producer"]["executableSha256"]="g"*64' g17.json "version and a digest" "an executable digest of 64 characters, not hexadecimal"
# The frozen replay's profile.
gate 'r["config"]["profile"]["overflow"]="wrapping"' g18.json "profile is not one this lean-cc compiles under" "a frozen record with an unsupported profile"
gate 'r["config"]["profile"]["std"]="c99"' g19.json "another edition of C than its manifest's dialect" "a frozen record whose profile's edition is not its manifest dialect's"
# Its trailing-array level (S2a): a frozen unit is compiled at level 0
# (its manifest has no level yet, and an absent one means 0), so a record
# at level 3 is refused by name, and one without the level or at level 4
# as no profile; a frozen record names level 0.
gate 'r["config"]["profile"]["flexArrays"]=3' g19f.json "but a frozen unit is compiled at level 0: its manifest has no trailing-array field yet" "a frozen record at trailing-array level 3"
gate 'del r["config"]["profile"]["flexArrays"]' g19g.json "profile is not one this lean-cc compiles under" "a frozen record with no trailing-array level"
gate 'r["config"]["profile"]["flexArrays"]=4' g19h.json "profile is not one this lean-cc compiles under" "a frozen record at trailing-array level 4"
[ "$(member a.o.vcc.json config.profile.flexArrays)" = 0 ] && pass "record: a frozen record's trailing-array level is 0" || fail "record: frozen trailing-array level"
# The object's note: none, two, and each of its tag, hash, namespace,
# root and path changed alone in the object (its PIE level is tested by
# the record's, above, and its format word by the frozen reader's guards,
# tests/lean/FrozenTests.lean) (the
# record's object digest and size made the new object's).
LC_ALL=C objcopy --dump-section .note.vcc.unit=note.bin a.o dump.o && [ -s note.bin ] || fail "check: cannot extract a.o's note"
notecase() { # notecase OBJ JSON EXPECT LABEL
  py 'import json,sys,hashlib
r=json.load(open("a.o.vcc.json")); b=open(sys.argv[1],"rb").read()
r["object"]["sha256"]=hashlib.sha256(b).hexdigest(); r["object"]["size"]=len(b)
open(sys.argv[2],"w").write(json.dumps(r,separators=(",",":"))+"\n")' "$1" "$2"
  "$cc" --check-ast-record="$2" "$1" > "$2.log" 2>&1 && fail "check: $4 accepted" \
    || { has "$3" < "$2.log" && pass "check: $4 is refused" || fail "check: $4: $(tail -1 "$2.log")"; }
}
LC_ALL=C objcopy --remove-section .note.vcc.unit a.o n0.o && notecase n0.o n0.json "carries 0 lean-cc unit records" "an object without its note" \
  || fail "check: cannot make an object without its note"
cat note.bin note.bin > note2.bin && LC_ALL=C objcopy --update-section .note.vcc.unit=note2.bin a.o n2.o \
  && notecase n2.o n2.json "carries 2 lean-cc unit records" "an object with two copies of its note" \
  || fail "check: cannot make an object with two notes"
for f in 1:tag 2:hash 4:level 6:namespace 7:root 8:path; do
  i=${f%%:*}; name=${f#*:}
  py 'import sys,struct
b=open("note.bin","rb").read(); nsz,dsz,ty=struct.unpack("<III",b[:12]); off=12+((nsz+3)//4)*4
d=b[off:off+dsz].split(b"\0"); i=int(sys.argv[1]); x=d[i]
d[i]=x[:-1]+(b"0" if x[-1:]!=b"0" else b"1")
nd=b"\0".join(d); assert len(nd)==dsz
open(sys.argv[2],"wb").write(b[:off]+nd+b[off+dsz:])' "$i" note-$name.bin \
    && LC_ALL=C objcopy --update-section .note.vcc.unit=note-$name.bin a.o nf-$name.o \
    && notecase nf-$name.o nf-$name.json "names another tag, assembly, PIE level" "an object note with another $name" \
    || fail "check: cannot make an object note with another $name"
done
# An object note of the previous format (vcc-unit-frozen-2, the same
# fields but for the stack-clash setting) with a current record is
# refused by its format's name (milestone 9, 7a).
py 'import sys,struct
b=open(sys.argv[1],"rb").read(); nsz,dsz,ty=struct.unpack("<III",b[:12]); off=12+((nsz+3)//4)*4
d=b[off:off+dsz].split(b"\0"); assert d[0]==b"vcc-unit-frozen-3" and len(d)==10
d=[b"vcc-unit-frozen-2"]+d[1:5]+d[6:]; nd=b"\0".join(d)
open(sys.argv[2],"wb").write(struct.pack("<III",nsz,len(nd),ty)+b[12:off]+nd+b"\0"*(-len(nd)%4))' note.bin note-old.bin \
  && LC_ALL=C objcopy --update-section .note.vcc.unit=note-old.bin a.o nf-old.o \
  && notecase nf-old.o nf-old.json "format 'vcc-unit-frozen-2'" "an object note of the previous frozen format (vcc-unit-frozen-2)" \
  || fail "check: cannot make an object note of the previous frozen format"
# Producer-specific intake inputs come before the AST (check 4, then 5).
tamper 'r["intakeInputs"]["record"]="x"; del r["ast"]' t6.json
"$cc" --check-ast-record=t6.json a.o > t6.log 2>&1 && fail "check: two faults accepted" \
  || { has "pinned record is not one" < t6.log && pass "check: a bad pinned record is reported before a missing AST" || fail "check: precedence: $(tail -1 t6.log)"; }
# A frozen record's executable digest is provenance: another build of the
# same sources and pins replays it.
tamper 'r["producer"]["executableSha256"]="0"*64' t7.json
"$cc" --check-ast-record=t7.json a.o > t7.log 2>&1 && pass "check: a frozen record whose executable digest is substituted (another well-formed digest) replays" \
  || fail "check: provenance digest: $(tail -1 t7.log)"
tamper 'r["producer"]["executableSha256"]="not a digest"' t8.json
"$cc" --check-ast-record=t8.json a.o > t8.log 2>&1 && fail "check: a non-digest executable accepted" \
  || { [ -s t8.json ] && has "version and a digest" < t8.log && pass "check: a frozen record's executable digest must be a digest" \
       || fail "check: digest: $(tail -1 t8.log)"; }
# ... and its replay does not hash this executable (no sha256sum needed).
(PATH=/nonexistent "$cc" --check-ast-record=a.o.vcc.json a.o) > t9.log 2>&1 \
  && pass "check: a frozen replay without sha256sum on PATH" || fail "check: no sha256sum: $(tail -1 t9.log)"
# Nor does a record refused by its format, version or producer: its
# diagnostic, not a missing sha256sum's.
tamper 'r["producer"]["input"]="frozn-ast"' t10.json
(PATH=/nonexistent "$cc" --check-ast-record=t10.json a.o) > t10.log 2>&1 && fail "check: an unknown producer accepted" \
  || { [ -s t10.json ] && has "another producer" < t10.log && pass "check: an unknown producer is refused by name without sha256sum on PATH" \
       || fail "check: unknown producer: $(tail -1 t10.log)"; }
printf 'not json' > t11.json
(PATH=/nonexistent "$cc" --check-ast-record=t11.json a.o) > t11.log 2>&1 && fail "check: a non-JSON record accepted" \
  || { has "not JSON" < t11.log && pass "check: a non-JSON record is refused by name without sha256sum on PATH" \
       || fail "check: not JSON: $(tail -1 t11.log)"; }

# A checked link by lean-cc of a frozen object replays it from its AST
# record (-fvcc-frozen-record=), and refuses it by name without one, as
# --check-image without --ast-record= does (tests/driver/image-ast.sh has
# the freestanding links of several).
cat > main.c <<'C'
int f(int);
int main(void) { return f(2) == 7 ? 0 : 1; }
C
"$cc" main.c a.o -o linked > l1.log 2>&1 && fail "link: lean-cc linked a frozen object without its AST record" \
  || { has "the frozen unit src/m.c" < l1.log && has "has no AST record" < l1.log && [ ! -e linked ] \
       && pass "link: lean-cc refuses a frozen object without its AST record, by name" || fail "link: $(tail -1 l1.log)"; }
# With it, the hosted PIE link (-pie, the object at PIE level 2; an
# ET_DYN executable) is checked.
"$cc" -pie main.c a.o -o linked -fvcc-frozen-record=a.o.vcc.json > l1b.log 2>&1 && ./linked && ! has "was not run" < l1b.log \
  && LC_ALL=C readelf -h linked | has -E 'Type: +DYN' \
  && pass "link: a hosted PIE link of a frozen object (-fPIE) and a C source is checked, from its AST record" || fail "link: with the record: $(tail -2 l1b.log)"
# The trailing-array level across the link (C.Linked.WF.flexLevel, S2a):
# the frozen unit, replayed from its AST record, is at level 0, so a C
# source compiled at level 3 beside it is refused at the link, though
# each unit passes its own checks; at level 0 (above) the link is checked.
# The level-3 source's own record names level 3 and checks against its
# object (the frozen object's is checked above).
rm -f main3.o main3.rec main0.o hlinked3 hlinked0
"$cc" -fPIE -fstrict-flex-arrays=3 -c main.c -o main3.o -fvcc-ast-record=main3.rec > m3.log 2>&1 \
  && [ "$(member main3.rec config.profile.flexArrays)" = 3 ] && [ "$(member main3.rec version)" = 7 ] \
  && "$cc" --check-ast-record=main3.rec main3.o >> m3.log 2>&1 && has "matches main3.o" < m3.log \
  && pass "link: the level-3 C source's own record names level 3 and matches its object" \
  || fail "link: the level-3 source's record: $(tail -2 m3.log)"
# A host link of the frozen object (level 0) with a level-3 source
# object: the standalone --check-image with the frozen record refuses
# it, and passes the level-0 one.
if ! { "$cc" -fPIE -c main.c -o main0.o && gcc -pie -Wl,-z,now main3.o a.o -o hlinked3 && gcc -pie -Wl,-z,now main0.o a.o -o hlinked0; } > hl.log 2>&1; then
  fail "check: the host links of main.c's objects with a.o: $(tail -2 hl.log)"
else
  "$cc" --check-image=hlinked0 --ast-record=a.o.vcc.json > hl0.log 2>&1 \
    && pass "check: a host link of a level-0 source object and the frozen unit passes --check-image --ast-record=" \
    || fail "check: the level-0 host link: $(tail -2 hl0.log)"
  "$cc" --check-image=hlinked3 --ast-record=a.o.vcc.json > hl3.log 2>&1 \
    && fail "check: a host link of a level-3 source object and the level-0 frozen unit accepted" \
    || { has -F "the C units do not link: the units are compiled at different trailing-array levels (-fstrict-flex-arrays)" < hl3.log \
         && has -F "(C.Linked.WF.flexLevel)" < hl3.log \
         && pass "check: --check-image --ast-record= refuses a host link of a level-3 source object and the level-0 frozen unit" \
         || fail "check: the mixed host link: $(tail -2 hl3.log)"; }
fi
"$cc" -pie -fstrict-flex-arrays=3 main.c a.o -o linked3 -fvcc-frozen-record=a.o.vcc.json > l1f.log 2>&1 \
  && fail "link: a level-3 source beside a level-0 frozen unit linked" \
  || { has "the C units do not link: the units are compiled at different trailing-array levels (-fstrict-flex-arrays)" < l1f.log \
       && has "(C.Linked.WF.flexLevel)" < l1f.log && [ ! -e linked3 ] \
       && pass "link: a level-3 C source beside a level-0 frozen unit (replayed from its AST record) is refused" \
       || fail "link: mixed trailing-array levels: $(tail -2 l1f.log)"; }
# Its time report records both compilations: the C source, and the frozen
# unit's replay from its AST record (docs/DRIVER.md, `--time-report`).
rm -f tr.jsonl
"$cc" -pie main.c a.o -o linked -fvcc-frozen-record=a.o.vcc.json --time-report=tr.jsonl > l1t.log 2>&1 && \
  has -F '"compilations":2,' < tr.jsonl && has -F '"pass":"replay:a.o.vcc.json"' < tr.jsonl \
  && pass "link: the time report records the source and the frozen replay" || fail "link: time report: $(head -c 300 tr.jsonl) $(tail -1 l1t.log)"
# A valid record of a frozen unit the link does not use (ol1's, above) is
# replayed too, once the image carries a frozen unit, and counted.
if [ -f ol1.o.vcc.json ]; then
  rm -f tr.jsonl
  "$cc" -pie main.c a.o -o linked -fvcc-frozen-record=a.o.vcc.json -fvcc-frozen-record=ol1.o.vcc.json --time-report=tr.jsonl > l1u.log 2>&1 \
    && ./linked && has -F '"compilations":3,' < tr.jsonl \
    && pass "link: an unused valid frozen record is replayed and in the time report" \
    || fail "link: unused frozen record: $(head -c 300 tr.jsonl) $(tail -1 l1u.log)"
else fail "link: unused frozen record: ol1.o.vcc.json was not made"; fi
# A frozen replay refused after its compilation (the record names other
# assembly) is still reported: both compilations, though the link fails.
# So is one refused for a missing code-generation setting, and with both
# faults the assembly's diagnostic comes first, as --check-ast-record's.
refused_replay() { tamper "$1" "$2"; rm -f tr.jsonl
  "$cc" -pie main.c a.o -o linked -fvcc-frozen-record="$2" --time-report=tr.jsonl > "$2.log" 2>&1 \
    && fail "link: $4 accepted" \
    || { has "$3" < "$2.log" && has -F '"compilations":2,' < tr.jsonl \
         && pass "link: $4: refused after its compilation, and in the time report" \
         || fail "link: $4: $(head -c 300 tr.jsonl) $(tail -1 "$2.log")"; }; }
refused_replay 'r["object"]["asmSha256"]="0"*64' ta.json "compiles to other assembly" "a frozen record naming other assembly"
refused_replay 'del r["config"]["codegen"]["dataSections"]' tb.json "code-generation settings are not all present" "a frozen record without dataSections"
refused_replay 'del r["config"]["codegen"]["dataSections"]; r["object"]["asmSha256"]="0"*64' tc.json "compiles to other assembly" "a frozen record without dataSections naming other assembly"
if gcc -c main.c -o main.o 2>/dev/null && gcc main.o a.o -Wl,-z,lazy -o gcclinked 2>/dev/null; then
  ./gcclinked && pass "run: the frozen unit computes f(2) = 7" || fail "run: the frozen unit's f(2) is not 7"
  "$cc" --check-image=gcclinked > l2.log 2>&1 && fail "check-image: accepted an image with a frozen unit" \
    || { has "the frozen unit src/m.c" < l2.log && has "has no AST record" < l2.log \
         && pass "check-image: without its AST record, refuses an image with a frozen unit by name" || fail "check-image: $(tail -1 l2.log)"; }
  # --loader-only replays no note: it reaches the loader check, which
  # this lazily bound image (-z lazy, whatever the host's default) fails, and an image linked -z now passes.
  "$cc" --check-image=gcclinked --loader-only > l2b.log 2>&1 && fail "check-image: --loader-only accepted a lazily bound image" \
    || { has "lazy binding" < l2b.log && ! has "frozen-AST unit" < l2b.log && pass "check-image: --loader-only checks the loader, not the frozen note" \
         || fail "check-image: --loader-only: $(tail -1 l2b.log)"; }
  if gcc main.o a.o -Wl,-z,now -o nowlinked 2>/dev/null; then
    "$cc" --check-image=nowlinked --loader-only > l2c.log 2>&1 && pass "check-image: --loader-only accepts a -z now image with a frozen unit" \
      || fail "check-image: --loader-only, -z now: $(tail -1 l2c.log)"
  else fail "check-image: gcc cannot link the fixture with -z now"; fi
  # An unchecked final link by lean-cc (-z lazy: the image check not
  # run, a note) takes the frozen object the pre-scan found, and keeps
  # its note.
  "$cc" main.o a.o -Wl,-z,lazy -o lazylinked > l2d.log 2>&1 && has "the linked-image check was not run" < l2d.log \
    && LC_ALL=C readelf -x .note.vcc.unit lazylinked > note-lazy.txt 2>&1 && LC_ALL=C readelf -x .note.vcc.unit a.o > note-a0.txt 2>&1 \
    && differ /dev/null note-a0.txt && cmp -s <(sed 1,2d note-a0.txt) <(sed 1,2d note-lazy.txt) && ./lazylinked \
    && pass "link: an unchecked (-z lazy) final link of a frozen object succeeds, with the note, and keeps the frozen note" \
    || fail "link: unchecked -z lazy: $(tail -1 l2d.log)"
else fail "check-image: gcc cannot link the fixture"; fi
# The mode is the first argument only: an -o operand spelled
# --compile-frozen is an ordinary compile's output.
"$cc" -### -c -fno-pie main.c -o --compile-frozen > l0.log 2>&1 && has -F '"-o" "--compile-frozen"' < l0.log \
  && pass "mode: --compile-frozen as an -o operand, not first, plans an ordinary compile with that output" || fail "mode: not first: $(tail -1 l0.log)"
# A partial link replays no note: it neither checks nor refuses the
# frozen one, which it keeps.
"$cc" -r a.o -o part.o > l3.log 2>&1 && LC_ALL=C readelf -x .note.vcc.unit a.o > note-a.txt 2>&1 \
  && LC_ALL=C readelf -x .note.vcc.unit part.o > note-part.txt 2>&1 && has "vcc-unit-frozen" < note-part.txt && cmp -s note-a.txt note-part.txt \
  && pass "link: a partial link (-r) keeps a frozen object's note" || fail "link: -r: $(tail -1 l3.log)"
# An unchecked final link (no record among its inputs) still reads the
# output's notes, and refuses the frozen one a linker script brought in.
printf 'INPUT(a.o)\n' > in.ld
"$cc" main.o in.ld -o scripted > l4.log 2>&1 && fail "link: a frozen note from a linker script accepted" \
  || { has "did not find in its inputs before the link" < l4.log && has "frozen-AST unit, src/m.c" < l4.log \
       && ! has "its .c source" < l4.log && ! has "automatic replay" < l4.log && has "with its AST record (-fvcc-frozen-record=)" < l4.log && [ ! -e scripted ] \
       && pass "link: an unchecked final link refuses a frozen note a linker script brought in, and removes the rejected output" \
       || fail "link: linker script: $(tail -1 l4.log)"; }
# ... and in a link outside the check's scope (-z lazy), it advises
# naming the object, which that link then takes (above).
"$cc" main.o in.ld -Wl,-z,lazy -o scripted2 > l5.log 2>&1 && fail "link: a frozen note from a linker script accepted in a -z lazy link" \
  || { has "frozen-AST unit, src/m.c" < l5.log && has "name the object or archive that holds it on the command line" < l5.log \
       && ! has "frozen-record" < l5.log && [ ! -e scripted2 ] \
       && pass "link: in a -z lazy link, the inventory refusal advises naming the object, as the -z lazy link of main.o a.o does" \
       || fail "link: linker script, -z lazy: $(tail -1 l5.log)"; }
# ... and in a freestanding link (-nostdlib), which a recorded unit makes
# checked whatever -z lazy says, it advises naming the object with its AST
# record.
"$cc" -nostdlib -Wl,-z,lazy main.o in.ld -o scripted3 > l6.log 2>&1 && fail "link: a frozen note from a linker script accepted in a freestanding link" \
  || { has "frozen-AST unit, src/m.c" < l6.log && has "with its AST record (-fvcc-frozen-record=)" < l6.log && [ ! -e scripted3 ] \
       && pass "link: in a freestanding -z lazy link, the inventory refusal advises naming the object with its AST record" \
       || fail "link: linker script, freestanding: $(tail -1 l6.log)"; }

# The non-PIE refusal of a declared function's address (Driver.FnAddr,
# fn-ptr F3a's seventh review): a -fno-pie frozen compile refuses it as
# -c does; a -fPIE one compiles it.
mkpkg fn
cat > fn/src/m.c <<'C'
int ext(int);
int f(int x) { int (*p)(int) = ext; return p(x); }
C
if fixture fn ffn; then
  rm -f fn-np.o
  frozen fn ffn pkg fn-np.o -fno-pie > fn1.log 2>&1; st=$?
  if [ "$st" = 1 ] && [ ! -e fn-np.o ] && has -F -- "[driver.fn-addr-nopie]" < fn1.log \
     && frozen fn ffn pkg fn-pie.o -fPIE > fn2.log 2>&1 && [ -s fn-pie.o ]; then
    pass "compile: --compile-frozen -fno-pie refuses a declared function's address; -fPIE compiles it"
  else fail "compile: frozen fn-addr: $(cat fn1.log fn2.log | head -3)"; fi
else fail "fixture: the fn-addr package does not elaborate: $(tail -2 ffn.fx.log)"; fi

# #358's VLA routes (docs/design/VLA.md, section 3.4; docs/C-SEMANTICS.md,
# *`__builtin_expect`'s erased call boundary and dropped hint*). The
# pinned frontend keeps a `__builtin_expect` whose operand has a side
# effect, the hint (evaluated first) or the value, as a statement
# expression, and a producer run without the driver's profile leaves it
# in the frozen AST. The slice refuses it at the builtin's line
# (slice.expr), so no VLA route reaches the model, and nothing is written.
# The bound setter's route (no VLA object) is refused by that alone; the
# VLA element and the `alloca` beside a live VLA also meet slice.vla until
# 7b lifts it, which leaves this refusal.
mkpkg xs; cat > xs/src/m.c <<'C'
int main(void) {
  int x = 0, n = 1;
  (void)__builtin_expect(x, ((void)sizeof(int[n++]), 1L));
  return n;
}
C
mkpkg xe; cat > xe/src/m.c <<'C'
int f(int n) {
  int a[n];
  a[0] = 1;
  a[0] = __builtin_expect(a[0]++, 1L);
  return a[0];
}
C
mkpkg xa; cat > xa/src/m.c <<'C'
int k;
void use(void *p) { k += p != 0; }
int f(int n) {
  long x = 0;
  int a[n];
  a[0] = 1;
  (void)__builtin_expect(x, (use(__builtin_alloca(8)), 0L));
  return a[0] + k;
}
C
xre=": error: a statement expression is outside the slice, except one at statement position with no objects and no value \\[slice\\.expr\\]$"
for c in "xs|3|the VLA bound setter in the hint" "xe|4|the VLA element through the boundary" "xa|7|the alloca in the hint beside a live VLA"; do
  d=${c%%|*}; r=${c#*|}; l=${r%%|*}; what=${r#*|}
  if fixture "$d" "f$d"; then
    rm -f "$d.o"
    frozen "$d" "f$d" pkg "$d.o" -fPIE > "$d.log" 2>&1; st=$?
    if [ "$st" = 1 ] && [ ! -e "$d.o" ] && [ ! -e "$d.o.vcc.json" ] && has -E -- "src/m\\.c:$l:[0-9]+$xre" < "$d.log"; then
      pass "refuse: #358, $what: the kept __builtin_expect is slice.expr at line $l, nothing written"
    else fail "refuse: #358, $what: $(head -3 "$d.log")"; fi
  else fail "fixture: the #358 package $d does not elaborate: $(tail -2 "f$d.fx.log")"; fi
done
# The bound setter's is its only refusal.
has -F -- "src/m.c (frozen): outside the slice (1 reason above)" < xs.log \
  && pass "refuse: #358, the VLA bound setter in the hint is refused by slice.expr alone" \
  || fail "refuse: #358, bound setter: other refusals: $(head -3 xs.log)"

echo "frozen-ast: $passes passed, $fails failed"
wc -c < "$results" > /dev/null || { echo "FAIL the result counter $results cannot be read"; exit 2; }
echo "frozen-ast: $(wc -c < "$results" | tr -d ' ') results"
[ "$fails" -eq 0 ]
