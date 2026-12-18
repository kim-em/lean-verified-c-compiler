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

mkpkg a
fixture a fa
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
if "$cc" --check-ast-record=a.o.vcc.json a.o --ast=fa.ast.json > k1.log 2>&1 && has "and the AST given" < k1.log; then
  pass "check: --check-ast-record with --ast= the elaborated AST"
else fail "check: --ast: $(tail -3 k1.log)"; fi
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

# The settings: the PIE level, the last given, and the optimisation and
# section flags as provenance (the object unchanged at one PIE level).
frozen a fa pkg s0.o -fno-pie > s0.log 2>&1 && frozen a fa pkg s1.o -fPIE -fno-pie -fpie > s1.log 2>&1 \
  && frozen a fa pkg s2.o -fpie -fPIE -O2 -ffunction-sections -fdata-sections > s2.log 2>&1 \
  && [ "$(member s0.o.vcc.json config.codegen.pie)" = 0 ] && [ "$(member s1.o.vcc.json config.codegen.pie)" = 1 ] \
  && [ "$(member s2.o.vcc.json config.codegen.pie)" = 2 ] && [ "$(member s2.o.vcc.json config.codegen.optLevel)" = O2 ] \
  && [ "$(member s2.o.vcc.json config.codegen.functionSections)" = True ] && [ "$(member s2.o.vcc.json config.codegen.dataSections)" = True ] \
  && LC_ALL=C nm a.o | has ' D counter' && cmp -s s2.o a.o && "$cc" --check-ast-record=s0.o.vcc.json s0.o > s3.log 2>&1 && "$cc" --check-ast-record=s1.o.vcc.json s1.o >> s3.log 2>&1 \
  && pass "settings: PIE levels 0, 1 and 2 (the last flag given), -O and the section flags recorded, the object (with an initialized global) unchanged" \
  || fail "settings: $(cat s0.log s1.log s2.log s3.log | tail -2)"

# Refusals of the compile.
frozen a fa pkg r1.o > r1.log 2>&1 && fail "refuse: no PIE level accepted" \
  || { has "PIE level must be given" < r1.log && pass "refuse: a compile without a PIE level" || fail "refuse: no PIE: $(tail -1 r1.log)"; }
frozen a fa pkg r2.o -fPIE -fvisibility=hidden > r2.log 2>&1 && fail "refuse: -fvisibility=hidden accepted" \
  || { has "not an option" < r2.log && pass "refuse: -fvisibility=hidden" || fail "refuse: visibility: $(tail -1 r2.log)"; }
"$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=c/m.json --package=pkg \
  -o r3.o -fvcc-ast-record=r3.o.vcc.json -fPIE > r3.log 2>&1 && fail "refuse: another manifest accepted" \
  || { has "names the manifest" < r3.log && [ ! -e r3.o ] && pass "refuse: a manifest other than the record's" \
       || fail "refuse: manifest: $(tail -1 r3.log)"; }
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
# An input given as a descriptor of a file since unlinked, whose other
# hard link is the output: no path names the input, but its device and
# inode do, so it is refused.
cp fa.ast.json ul.ast.json; ln -f ul.ast.json ul.o
exec 3< ul.ast.json; rm -f ul.ast.json
"$cc" --compile-frozen --ast=/proc/self/fd/3 --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o ul.o -fvcc-ast-record=ul.rec -fPIE > r10.log 2>&1; ul=$?
exec 3<&-
[ "$ul" -ne 0 ] && has "names one of the inputs" < r10.log && cmp -s ul.o fa.ast.json \
  && pass "refuse: an output that is a hard link of an input given by the descriptor of an unlinked file, which is kept" \
  || fail "refuse: unlinked descriptor input: $(tail -1 r10.log)"
# ... the same through /dev/fd/3, and through standard input redirected
# from that open file.
for how in fd stdin; do
  cp fa.ast.json u2.ast.json; ln -f u2.ast.json u2.o
  exec 3< u2.ast.json; rm -f u2.ast.json
  if [ $how = fd ]; then
    "$cc" --compile-frozen --ast=/dev/fd/3 --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
      -o u2.o -fvcc-ast-record=u2.rec -fPIE > r12.log 2>&1; u2=$?
  else
    "$cc" --compile-frozen --ast=/dev/stdin --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
      -o u2.o -fvcc-ast-record=u2.rec -fPIE 0<&3 > r12.log 2>&1; u2=$?
  fi
  exec 3<&-
  [ "$u2" -ne 0 ] && has "names one of the inputs" < r12.log && cmp -s u2.o fa.ast.json \
    && pass "refuse: an unlinked input given as $how, aliasing the output, which is kept" \
    || fail "refuse: unlinked input as $how: $(tail -1 r12.log)"
done
# ... also in a PID namespace of its own whose /proc is the outer one
# (this process's PID there is not getPID's), where unshare can make one.
if timeout 10 unshare -Urpf true 2>/dev/null; then
  cp fa.ast.json ns.ast.json; ln -f ns.ast.json ns.o
  exec 3< ns.ast.json; rm -f ns.ast.json
  unshare -Urpf "$cc" --compile-frozen --ast=/proc/self/fd/3 --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
    -o ns.o -fvcc-ast-record=ns.rec -fPIE > r11.log 2>&1; ns=$?
  exec 3<&-
  [ "$ns" -ne 0 ] && has "names one of the inputs" < r11.log && cmp -s ns.o fa.ast.json \
    && pass "refuse: the unlinked descriptor input, in a PID namespace whose /proc is another's" \
    || fail "refuse: unlinked descriptor input in a PID namespace: $(tail -1 r11.log)"
else echo "SKIP refuse: no unprivileged PID namespace (unshare -Urpf)"; fi
# A streamed input (a pipe) aliases no output: a rebuild over existing
# outputs (another valid pair, of PIE level 0) from a piped AST replaces
# both, and the result replays.
cp s0.o p.o; cp s0.o.vcc.json p.o.vcc.json
! cmp -s p.o a.o && ! cmp -s p.o.vcc.json a.o.vcc.json \
  && cat fa.ast.json | "$cc" --compile-frozen --ast=/dev/stdin --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o p.o -fvcc-ast-record=p.o.vcc.json -fPIE > r9.log 2>&1 && cmp -s p.o a.o && cmp -s p.o.vcc.json a.o.vcc.json \
  && "$cc" --check-ast-record=p.o.vcc.json p.o >> r9.log 2>&1 \
  && pass "compile: a piped AST over existing outputs replaces both, and the pair replays" || fail "compile: piped AST: $(tail -1 r9.log)"
cp a.o.vcc.json old.rec; ln -f old.rec old.link
"$cc" --compile-frozen --ast=fa.ast.json --pinned-record=fa.record.json --manifest=a/m.json --package=pkg \
  -o old.link -fvcc-ast-record=old.rec -fPIE > r7.log 2>&1 && fail "refuse: hard-linked outputs accepted" \
  || { has "name one file" < r7.log && cmp -s old.rec a.o.vcc.json && pass "refuse: the object and the record as two hard links of one file, which is kept" \
       || fail "refuse: hard links: $(tail -1 r7.log)"; }
frozen a fa 'p@q' r4.o -fPIE > r4.log 2>&1 && fail "refuse: a package name with @ accepted" \
  || { has "package name" < r4.log && pass "refuse: a package name with '@'" || fail "refuse: package: $(tail -1 r4.log)"; }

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
gate 'r["frozen"]["noteFormat"]="vcc-unit-frozen-2"' g3.json "frozen member names another" "another frozen.noteFormat"
gate 'r["frozen"]["manifest"]="0"*64' g4.json "frozen member names another" "another frozen.manifest"
gate 'r["frozen"]["main"]="src/x.c"' g5.json "frozen member names another" "another frozen.main"
gate 'r["config"]["codegen"]["visibility"]="hidden"' g6.json "visibility is not the default" "a frozen record with visibility hidden"
gate 'r["config"]["unitTag"]["namespace"]="@"+r["frozen"]["manifest"]' g7.json "not a package name with its manifest's digest" "a namespace with an empty package name"
gate 'r["config"]["unitTag"]["namespace"]="pkg@"+"0"*64' g8.json "not a package name with its manifest's digest" "a namespace with another digest"
gate 'r["config"]["unitTag"]["root"]="lib"' g9.json "names another root or path" "another unit tag root"
gate 'r["config"]["unitTag"]["path"]="x.c"' g10.json "names another root or path" "another unit tag path"
# NUL bytes in the tag's inputs are refused by check 6's own diagnostic.
gate 'r["config"]["unitTag"]["namespace"]="pkg\x00@"+r["frozen"]["manifest"]' g11.json "not a package name with its manifest's digest" "a namespace whose package name has a NUL byte"
gate 'r["intakeInputs"]["record"]=r["intakeInputs"]["record"].replace("\"main\":\"src/m.c\"","\"main\":\"src/m\\u0000.c\""); r["frozen"]["main"]="src/m\x00.c"' g12.json "NUL byte" "a primary file name with a NUL byte"
# The informational settings come after the assembly and the note: with
# one missing, another assembly digest, or another PIE level, is what is
# reported.
gate 'del r["config"]["codegen"]["optLevel"]; r["object"]["asmSha256"]="0"*64' g13.json "compiles to other assembly" "a missing optLevel with another assembly digest (the assembly's diagnostic)"
gate 'del r["config"]["codegen"]["optLevel"]; r["config"]["codegen"]["pie"]=1' g14.json "names another tag, assembly, PIE level" "a missing optLevel with another PIE level (the note's diagnostic)"
# Producer-specific intake inputs come before the AST (check 4, then 5).
tamper 'r["intakeInputs"]["record"]="x"; del r["ast"]' t6.json
"$cc" --check-ast-record=t6.json a.o > t6.log 2>&1 && fail "check: two faults accepted" \
  || { has "pinned record is not one" < t6.log && pass "check: a bad pinned record is reported before a missing AST" || fail "check: precedence: $(tail -1 t6.log)"; }
# A frozen record's executable digest is provenance: another build of the
# same sources and pins replays it.
tamper 'r["producer"]["executableSha256"]="0"*64' t7.json
"$cc" --check-ast-record=t7.json a.o > t7.log 2>&1 && pass "check: a frozen record from another build of lean-cc (another executable digest) replays" \
  || fail "check: provenance digest: $(tail -1 t7.log)"
tamper 'r["producer"]["executableSha256"]="not a digest"' t8.json
"$cc" --check-ast-record=t8.json a.o > t8.log 2>&1 && fail "check: a non-digest executable accepted" \
  || { [ -s t8.json ] && has "version and a digest" < t8.log && pass "check: a frozen record's executable digest must be a digest" \
       || fail "check: digest: $(tail -1 t8.log)"; }
# ... and its replay does not hash this executable (no sha256sum needed).
(PATH=/nonexistent "$cc" --check-ast-record=a.o.vcc.json a.o) > t9.log 2>&1 \
  && pass "check: a frozen replay without sha256sum on PATH" || fail "check: no sha256sum: $(tail -1 t9.log)"

# Until PR 6, a frozen object is refused by name where units are replayed
# from source: a link by lean-cc and --check-image.
cat > main.c <<'C'
int f(int);
int main(void) { return f(2) == 7 ? 0 : 1; }
C
"$cc" main.c a.o -o linked > l1.log 2>&1 && fail "link: lean-cc linked a frozen object" \
  || { has "frozen-AST unit" < l1.log && pass "link: lean-cc refuses a frozen object by name" || fail "link: $(tail -1 l1.log)"; }
if gcc -c main.c -o main.o 2>/dev/null && gcc main.o a.o -o gcclinked 2>/dev/null; then
  ./gcclinked && pass "run: the frozen unit computes f(2) = 7" || fail "run: the frozen unit's f(2) is not 7"
  "$cc" --check-image=gcclinked > l2.log 2>&1 && fail "check-image: accepted an image with a frozen unit" \
    || { has "frozen-AST unit" < l2.log && pass "check-image: refuses an image with a frozen unit by name" || fail "check-image: $(tail -1 l2.log)"; }
else fail "check-image: gcc cannot link the fixture"; fi
# A partial link replays no note: it neither checks nor refuses the
# frozen one, which it keeps.
"$cc" -r a.o -o part.o > l3.log 2>&1 && LC_ALL=C readelf -x .note.vcc.unit a.o > note-a.txt 2>&1 \
  && LC_ALL=C readelf -x .note.vcc.unit part.o > note-part.txt 2>&1 && has "vcc-unit-frozen" < note-part.txt && cmp -s note-a.txt note-part.txt \
  && pass "link: a partial link (-r) keeps a frozen object's note" || fail "link: -r: $(tail -1 l3.log)"
# An unchecked final link (no record among its inputs) still reads the
# output's notes, and refuses the frozen one a linker script brought in.
printf 'INPUT(a.o)\n' > in.ld
"$cc" main.o in.ld -o scripted > l4.log 2>&1 && fail "link: a frozen note from a linker script accepted" \
  || { has "did not find in its inputs before the link" < l4.log && has "frozen-AST unit" < l4.log && [ ! -e scripted ] \
       && pass "link: an unchecked final link refuses a frozen note a linker script brought in, publishing nothing" \
       || fail "link: linker script: $(tail -1 l4.log)"; }

echo "frozen-ast: $passes passed, $fails failed"
[ "$fails" -eq 0 ]
