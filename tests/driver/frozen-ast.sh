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
case $cc in */*) cc=$(cd "$(dirname "$cc")" && pwd)/$(basename "$cc") ;; esac
case $fx in */*) fx=$(cd "$(dirname "$fx")" && pwd)/$(basename "$fx") ;; esac
rm -rf "$out"; mkdir -p "$out"
passes=0; fails=0
pass() { passes=$((passes+1)); echo "PASS $1"; }
fail() { fails=$((fails+1)); echo "FAIL $1"; }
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

mkpkg a
if fixture a fa && frozen a fa pkg a.o -fPIE > c1.log 2>&1 && [ -s a.o ] && [ -s a.o.vcc.json ]; then
  pass "compile: --compile-frozen writes the object and the record"
else fail "compile: $(cat fa.fx.log c1.log 2>/dev/null | tail -3)"; fi
if "$cc" --check-ast-record=a.o.vcc.json a.o --ast=fa.ast.json > k1.log 2>&1 && has "matches" < k1.log; then
  pass "check: --check-ast-record replays the frozen record from its AST and intake inputs"
else fail "check: $(tail -3 k1.log)"; fi
[ "$(member a.o.vcc.json producer.input)" = frozen-ast ] && [ "$(member a.o.vcc.json intakeInputs.kind)" = pinned-record ] \
  && [ "$(member a.o.vcc.json frozen.main)" = src/m.c ] && [ "$(member a.o.vcc.json config.unitTag.root)" = src ] \
  && [ "$(member a.o.vcc.json config.unitTag.path)" = m.c ] \
  && case $(member a.o.vcc.json config.unitTag.namespace) in pkg@*) true ;; *) false ;; esac \
  && pass "record: a frozen-ast record, intake inputs pinned-record, tag from namespace, root and path" \
  || fail "record: members ($(member a.o.vcc.json config.unitTag))"
# The aliased system include's unused helpers are pruned from the unit,
# which the AST keeps.
[ "$(fns a.o.vcc.json ast)" = "ghelp helper spare unused_ld f" ] && [ "$(fns a.o.vcc.json unit)" = "helper f" ] \
  && pass "intake: the unused helpers of an aliased system include (<./h.h>) are pruned" \
  || fail "intake: ast '$(fns a.o.vcc.json ast)', unit '$(fns a.o.vcc.json unit)'"
LC_ALL=C readelf -x .note.vcc.unit a.o 2>/dev/null | has "vcc-unit-frozen" \
  && pass "note: the object carries a frozen unit record" || fail "note: no frozen unit record in a.o"

# Deterministic; and the same package in another checkout gives the same
# AST, record and object (the tag and the classification are of logical
# names only), and its replay classifies as the original did.
frozen a fa pkg a2.o -fPIE > c2.log 2>&1
cmp -s a.o a2.o && cmp -s a.o.vcc.json a2.o.vcc.json && pass "compile: deterministic" \
  || fail "compile: two compiles differ"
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
fixture c fc && frozen c fc pkg c.o -fPIE > c4.log 2>&1
frozen a fa other d.o -fPIE > c5.log 2>&1
ta=$(member a.o.vcc.json config.unitTag.tag); tb=$(member b.o.vcc.json config.unitTag.tag)
tc=$(member c.o.vcc.json config.unitTag.tag 2>/dev/null); td=$(member d.o.vcc.json config.unitTag.tag 2>/dev/null)
[ -n "$tc" ] && [ -n "$td" ] && [ "$ta" != "$tc" ] && [ "$ta" != "$td" ] && [ "$ta" = "$tb" ] \
  && pass "tag: distinct for another manifest digest or package name, equal for equal ones" \
  || fail "tag: a=$ta b=$tb c=$tc d=$td ($(tail -2 c4.log))"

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

# Refusals of the compile.
frozen a fa pkg r1.o > r1.log 2>&1 && fail "refuse: no PIE level accepted" \
  || { has "PIE level must be given" < r1.log && pass "refuse: a compile without a PIE level" || fail "refuse: no PIE: $(tail -1 r1.log)"; }
frozen a fa pkg r2.o -fPIE -fvisibility=hidden > r2.log 2>&1 && fail "refuse: -fvisibility=hidden accepted" \
  || { has "not an option" < r2.log && pass "refuse: -fvisibility=hidden" || fail "refuse: visibility: $(tail -1 r2.log)"; }
"$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=c/m.json --package=pkg \
  -o r3.o -fvcc-ast-record=r3.o.vcc.json -fPIE > r3.log 2>&1 && fail "refuse: another manifest accepted" \
  || { has "names the manifest" < r3.log && [ ! -e r3.o ] && pass "refuse: a manifest other than the record's" \
       || fail "refuse: manifest: $(tail -1 r3.log)"; }
frozen a fa 'p@q' r4.o -fPIE > r4.log 2>&1 && fail "refuse: a package name with @ accepted" \
  || { has "package name" < r4.log && pass "refuse: a package name with '@'" || fail "refuse: package: $(tail -1 r4.log)"; }

# Refusals of the check: a tampered intake input, a namespace or tag not
# lean-cc's, a record without its pre-intake AST.
tamper() { py 'import json,sys
r=json.load(open(sys.argv[1])); exec(sys.argv[2])
open(sys.argv[3],"w").write(json.dumps(r,separators=(",",":"))+"\n")' a.o.vcc.json "$1" "$2"; }
tamper 'r["intakeInputs"]["record"]=r["intakeInputs"]["record"].replace("\"found\":\"sys/./h.h\"","\"found\":\"src/h.h\"")' t1.json
"$cc" --check-ast-record=t1.json a.o > t1.log 2>&1 && fail "check: a tampered pinned record accepted" || pass "check: a tampered pinned record is refused"
tamper 'r["config"]["unitTag"]["namespace"]="other@"+r["frozen"]["manifest"]' t2.json
"$cc" --check-ast-record=t2.json a.o > t2.log 2>&1 && fail "check: another namespace accepted" \
  || { has "derives from its namespace" < t2.log && pass "check: a namespace that does not give the tag is refused" || fail "check: namespace: $(tail -1 t2.log)"; }
tamper 'del r["ast"]' t3.json
"$cc" --check-ast-record=t3.json a.o > t3.log 2>&1 && fail "check: a record without its AST accepted" \
  || { has "no member 'ast" < t3.log && pass "check: a record without its pre-intake AST is refused" || fail "check: no AST: $(tail -1 t3.log)"; }
tamper 'r["intakeInputs"]["manifest"]=r["intakeInputs"]["manifest"].replace("\"dialect\":\"c17\"","\"dialect\":\"c11\"")' t4.json
"$cc" --check-ast-record=t4.json a.o > t4.log 2>&1 && fail "check: another manifest accepted" \
  || { has "names another manifest" < t4.log && pass "check: a manifest the pinned record does not name is refused" || fail "check: manifest: $(tail -1 t4.log)"; }
"$cc" --check-ast-record=a.o.vcc.json c.o > t5.log 2>&1 && fail "check: another object accepted" || pass "check: another frozen object is refused"

# Until PR 6, a frozen object is refused by name where units are replayed
# from source: a link by lean-cc and --check-image.
cat > main.c <<'C'
int f(int);
int main(void) { return f(2) == 7 ? 0 : 1; }
C
"$cc" main.c a.o -o linked > l1.log 2>&1 && fail "link: lean-cc linked a frozen object" \
  || { has "frozen-AST unit" < l1.log && pass "link: lean-cc refuses a frozen object by name" || fail "link: $(tail -1 l1.log)"; }
if gcc -c main.c -o main.o 2>/dev/null && gcc main.o a.o -o gcclinked 2>/dev/null; then
  "$cc" --check-image=gcclinked > l2.log 2>&1 && fail "check-image: accepted an image with a frozen unit" \
    || { has "frozen-AST unit" < l2.log && pass "check-image: refuses an image with a frozen unit by name" || fail "check-image: $(tail -1 l2.log)"; }
else fail "check-image: gcc cannot link the fixture"; fi

echo "frozen-ast: $passes passed, $fails failed"
[ "$fails" -eq 0 ]
