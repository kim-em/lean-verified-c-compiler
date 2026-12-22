#!/usr/bin/env bash
# The AST-only image check (docs/design/IMAGE-CHECK.md section 6;
# docs/LVCC-COMPILE.md, *Checking an image of frozen units*): lean-cc
# --check-image replays an image's frozen units from their AST records
# (--ast-record=), never from source, and, with --certificate=, compares
# them in the image's order with an image certificate's programs and
# profiles; and the driver's checked link of frozen objects replays them
# from the records -fvcc-frozen-record= names (docs/DRIVER.md, *Frozen
# units*). The --check-image images are freestanding ld links of frozen objects with
# the startup code of tests/link-image/start.s; the frozen inputs come
# from vcc-frozen-fixture, standing in for include_c.
#
# Usage: tests/driver/image-ast.sh LEAN-CC FIXTURE-TOOL OUTDIR
set -uo pipefail
cc=$1; fx=$2; out=$3
root=$(cd "$(dirname "$0")/../.." && pwd)
case $cc in */*) ;; *) cc=$(command -v "$cc") || { echo "image-ast.sh: no command $1" >&2; exit 2; } ;; esac
case $fx in */*) ;; *) fx=$(command -v "$fx") || { echo "image-ast.sh: no command $2" >&2; exit 2; } ;; esac
case $cc in /*) ;; *) cc=$(cd "$(dirname "$cc")" && pwd)/$(basename "$cc") ;; esac
case $fx in /*) ;; *) fx=$(cd "$(dirname "$fx")" && pwd)/$(basename "$fx") ;; esac
rm -rf "$out"; mkdir -p "$out"
passes=0; fails=0
# The completion trailer tests/run.sh checks (#773): each result line adds
# a byte to this file (from a subshell too), and the last line printed is
# "image-ast: N results", N the number of result lines (each one line: a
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

# A package of the two units src/a.c (main) and src/b.c, with a dialect.
# mkpkg DIR [DIALECT]
mkpkg() {
  mkdir -p "$1/src" "$1/sys"
  printf '{"format":"cfrontend/manifest","version":1,"target":"x86_64-linux","dialect":"%s","roots":[{"name":"frontend"},{"name":"sys","system":true,"package":"sys"},{"name":"src","package":"src"}],"source":"src"}\n' "${2:-c17}" > "$1/m.json"
  cat > "$1/src/a.c" <<'C'
int g(int);
int main(void) { return g(2) == 7 ? 0 : 1; }
C
  cat > "$1/src/b.c" <<'C'
int counter = 5;
int g(int x) { return x * 3 + 1; }
C
}
# unit DIR FILE PKG OBJ [FLAGS...]: the pinned elaboration of src/FILE in
# DIR, compiled frozen at PIE level 0 (for a static link) to OBJ, with its
# AST record OBJ.vcc.json.
unit() {
  local d=$1 f=$2 p=$3 o=$4; shift 4
  "$fx" "$d/m.json" "$f" "$o.fx" > "$o.fx.log" 2>&1 \
    && "$cc" --compile-frozen --ast="$o.fx.ast.json" --pinned-record="$o.fx.record.json" --manifest="$d/m.json" \
         --package="$p" -o "$o" -fvcc-ast-record="$o.vcc.json" -fno-pie "$@" > "$o.log" 2>&1
}
# link OUT OBJ...: the freestanding static link of the objects.
link() { local o=$1; shift; ld -static --emit-relocs start.o "$@" -o "$o"; }
# cert OUT REC[:STD]...: the certificate of the records' units, in the
# order given (each its unit's canonical text and its record's profile,
# the edition replaced by STD if given).
cert() {
  py '
import json, sys
units = []
for a in sys.argv[2:]:
    rec, _, std = a.partition(":")
    r = json.load(open(rec))
    prof = r["config"]["profile"]
    if std: prof = dict(prof, std=std)
    units.append({"program": r["unit"]["document"], "profile": prof})
open(sys.argv[1], "w").write(json.dumps({"format": "vcc-image-certificate", "version": 2, "units": units}, ensure_ascii=False) + "\n")' "$@"
}
member() { py 'import json,sys; j=json.load(open(sys.argv[1]))
for k in sys.argv[2].split("."): j=j[k]
print(j)' "$@"; }
# tamper IN OUT PYTHON: a copy of the JSON file IN with `r` changed.
tamper() { py 'import json,sys; r=json.load(open(sys.argv[1])); exec(sys.argv[3]); open(sys.argv[2],"w").write(json.dumps(r, ensure_ascii=False) + "\n")' "$1" "$2" "$3"; }
# notefield IN OUT FILE K VALUE: a copy of the image IN with field K
# (0 the format word, 1 tag, 2 hash, 3 PIE, 4 level, 5 stack-clash, 6 namespace, 7 root, 8 path)
# of the frozen note of src/FILE replaced by VALUE, of the same length.
notefield() {
  py 'import sys
b = bytearray(open(sys.argv[1],"rb").read()); w = b"vcc-unit-frozen-3\x00"; k = int(sys.argv[4]); v = sys.argv[5].encode()
i = b.find(w)
while i >= 0:
    f = bytes(b[i:i + 4096]).split(b"\x00")
    if f[7:9] == [b"src", sys.argv[3].encode()] and len(f[k]) == len(v):
        o = i + sum(len(x) + 1 for x in f[:k]); b[o:o + len(v)] = v; break
    i = b.find(w, i + 1)
else: sys.exit(1)
open(sys.argv[2],"wb").write(bytes(b))' "$@" && chmod +x "$2"
}
# refused NAME TEXT LOG CMD...: the command fails, its diagnostic has TEXT.
refused() {
  local name=$1 text=$2 log=$3; shift 3
  "$@" > "$log" 2>&1 && { fail "$name: accepted"; return; }
  has -F -- "$text" < "$log" && pass "$name" || fail "$name: $(tail -1 "$log")"
}

as "$root/tests/link-image/start.s" -o start.o || fail "setup: the startup code does not assemble"
mkpkg p
unit p a.c pkg a.o && unit p b.c pkg b.o || fail "setup: the frozen units do not compile: $(cat a.o.fx.log a.o.log b.o.fx.log b.o.log 2>/dev/null | tail -3)"
link app a.o b.o || fail "setup: ld cannot link the frozen units"
./app && pass "run: the frozen units' image computes g(2) = 7" || fail "run: the image exits $?"

# --- Acceptance.
"$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json > ok1.log 2>&1 \
  && pass "check: an image of frozen units is replayed from their AST records" || fail "check: replay: $(tail -2 ok1.log)"
cert c.json a.o.vcc.json b.o.vcc.json
"$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=c.json > ok2.log 2>&1 \
  && pass "check: the image's frozen units, in order, are the certificate's" || fail "check: certificate: $(tail -2 ok2.log)"
# The order is the image's notes', not the --ast-record= arguments'.
"$cc" --check-image=app --ast-record=b.o.vcc.json --ast-record=a.o.vcc.json --certificate=c.json > ok2b.log 2>&1 \
  && pass "check: the records given in another order, the certificate in the image's, is accepted" || fail "check: records reversed: $(tail -2 ok2b.log)"
# Without the objects or the sources: the image, the records and the
# certificate alone.
mkdir -p alone && cp app a.o.vcc.json b.o.vcc.json c.json alone/
(cd alone && "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=c.json) > ok3.log 2>&1 \
  && pass "check: the replay needs neither the objects nor the sources" || fail "check: alone: $(tail -2 ok3.log)"
# The stack-clash setting (milestone 9, 7a): the sidecar replay has no
# object, so the note it rebuilds takes the setting from the record's
# config.codegen.stackClashProtection, under which it re-runs the
# dynamic-allocation gate. An image of a unit compiled under the flag is
# accepted from its record alone; that record with the setting flipped
# rebuilds another note than the image's and is refused, and one without
# the member (a current sidecar with the member deleted) is refused by name.
if unit p b.c pkg bsc.o -fstack-clash-protection && link app-sc a.o bsc.o; then
  mkdir -p alone-sc && cp app-sc a.o.vcc.json bsc.o.vcc.json alone-sc/
  (cd alone-sc && "$cc" --check-image=app-sc --ast-record=a.o.vcc.json --ast-record=bsc.o.vcc.json) > sc1.log 2>&1 \
    && pass "stack-clash: an image of a unit compiled under the flag is replayed from its record alone" || fail "stack-clash: replay: $(tail -2 sc1.log)"
  py 'import json; r=json.load(open("bsc.o.vcc.json")); r["config"]["codegen"]["stackClashProtection"]=False; json.dump(r,open("bsc-off.json","w"))'
  refused "stack-clash: the record with the setting flipped rebuilds another note than the image's" \
    "stack-clash setting on) has no AST record" sc2.log \
    "$cc" --check-image=app-sc --ast-record=a.o.vcc.json --ast-record=bsc-off.json
  py 'import json; r=json.load(open("bsc.o.vcc.json")); del r["config"]["codegen"]["stackClashProtection"]; json.dump(r,open("bsc-none.json","w"))'
  refused "stack-clash: a current record with the setting deleted is refused" \
    "config.codegen.stackClashProtection" sc3.log \
    "$cc" --check-image=app-sc --ast-record=a.o.vcc.json --ast-record=bsc-none.json
else fail "setup: the -fstack-clash-protection unit: $(cat bsc.o.log 2>/dev/null | tail -2)"; fi
# The image's order is its link order: b.o linked before a.o puts b's
# note first, and the certificate in that order is the one accepted.
link app-ba b.o a.o || fail "setup: app-ba"
LC_ALL=C readelf -p .note.vcc.unit app-ba > nba.txt 2>&1
py 'import sys; t=open(sys.argv[1]).read(); i=t.find("  b.c\n"); j=t.find("  a.c\n"); sys.exit(0 if 0 <= i < j else 1)' nba.txt \
  || fail "order: app-ba's notes are not b's then a's: $(head -5 nba.txt)"
cert c-ba.json b.o.vcc.json a.o.vcc.json
"$cc" --check-image=app-ba --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=c-ba.json > or1.log 2>&1 \
  && pass "order: an image linked b.o first is accepted with the certificate in its order (b, a)" || fail "order: app-ba: $(tail -2 or1.log)"
refused "order: the same image with the certificate in the other order (a, b) is refused" \
  "the image's frozen unit 1, src/b.c, is not the certificate's unit 1" or2.log \
  "$cc" --check-image=app-ba --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=c.json
# A malformed frozen note (its PIE level 3) is refused for what is wrong
# with it, by the frozen decoder, in both modes.
notefield app app-pie3 b.c 3 3 || fail "setup: app-pie3"
refused "notes: a frozen note with PIE level 3 is refused by the frozen decoder" "PIE level is not 0, 1 or 2" fn1.log \
  "$cc" --check-image=app-pie3 --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json
refused "notes: ... and so in the certificate's mode" "PIE level is not 0, 1 or 2" fn2.log \
  "$cc" --check-image=app-pie3 --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=c.json

# --- The binding of notes and records.
refused "binding: a frozen unit with no AST record is refused, by name" "the frozen unit src/b.c" bd1.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json
grep -q "never from source" bd1.log && pass "binding: the refusal says a frozen unit is not replayed from source" \
  || fail "binding: no-record wording: $(tail -1 bd1.log)"
unit p a.c pkg2 x.o || fail "setup: x.o"
refused "binding: a record of a unit the image does not have is refused" "is not in the image" bd2.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --ast-record=x.o.vcc.json
refused "binding: one unit's record given twice is refused" "is given twice" bd3.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --ast-record=b.o.vcc.json
# A record of another tag (another package name) does not bind the note.
refused "binding: a record of the unit under another package name (another tag) does not bind its note" \
  "the frozen unit src/a.c" bd4.log "$cc" --check-image=app --ast-record=x.o.vcc.json --ast-record=b.o.vcc.json
# A stale record (the unit rebuilt with other code) does not bind the note.
mkdir -p q && cp -r p/src p/sys p/m.json q/ && sed -i 's/x \* 3 + 1/x * 3 + 2/' q/src/b.c
unit q b.c pkg b2.o || fail "setup: b2.o"
refused "binding: a stale record (other assembly) does not bind the image's note" "the frozen unit src/b.c" bd5.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b2.o.vcc.json
# A C source's AST record is not a frozen unit's.
printf 'int k(void) { return 4; }\n' > s.c
"$cc" -c s.c -o s.o -fno-pie -fvcc-ast-record=s.rec > s.log 2>&1 || fail "setup: s.o"
refused "binding: a C source's AST record given as --ast-record= is refused" "a C source's AST record, not a frozen unit's" bd6.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --ast-record=s.rec
# The record's own checks: the pre-intake AST missing (refused by the
# record's diagnostic, not replayed from source: the source is here), and
# present but another program's (its digest right).
tamper b.o.vcc.json nb.json 'del r["ast"]["document"]'
[ -f p/src/b.c ] || fail "record: the fixture's source p/src/b.c is missing"
refused "record: a record without its pre-intake AST is refused, run where the unit's source is (src/b.c)" "ast.document" rc1.log \
  bash -c 'cd p && exec "$0" --check-image=../app --ast-record=../a.o.vcc.json --ast-record=../nb.json' "$cc"
py 'import json,hashlib,sys
r=json.load(open("b.o.vcc.json")); o=json.load(open("b2.o.vcc.json"))
r["ast"]["document"]=o["ast"]["document"]; r["ast"]["sha256"]=hashlib.sha256(o["ast"]["document"].encode()).hexdigest()
open("ib.json","w").write(json.dumps(r, ensure_ascii=False)+"\n")'
refused "record: a record whose pre-intake AST is another program's (its digest right) is refused at the intake comparison" \
  "is not the intake of its AST" rc2.log "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=ib.json

# --- The certificate.
refused "certificate: the units in another order (only the certificate changed) are refused" \
  "the image's frozen unit 1, src/a.c, is not the certificate's unit 1" ce1.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=c-ba.json
cert c-a.json a.o.vcc.json
refused "certificate: a missing unit is refused" "the image kept 2 frozen units (src/a.c, src/b.c) and the certificate has 1" ce2.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=c-a.json
cert c-abb.json a.o.vcc.json b.o.vcc.json b.o.vcc.json
refused "certificate: an extra unit is refused" "the image kept 2 frozen units (src/a.c, src/b.c) and the certificate has 3" ce3.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=c-abb.json
cert c-c99.json a.o.vcc.json:c99 b.o.vcc.json
refused "certificate: another profile (C99 for a C17 unit) is refused" "is compiled under another profile than the certificate's unit 1" ce4.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=c-c99.json
# The trailing-array level is compared too: a certificate naming level 3
# for the level-0 frozen unit a is refused.
tamper c.json c-fx3.json 'r["units"][0]["profile"]["flexArrays"]=3'
refused "certificate: another trailing-array level (3 for a level-0 unit) is refused" "is compiled under another profile than the certificate's unit 1" ce4f.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=c-fx3.json
# A changed post-intake unit with identical bytes: b3 adds an unused
# declaration, which changes its unit but not its assembly, so its note is
# the image's; the certificate of the old program is refused.
mkdir -p r && cp -r p/src p/sys p/m.json r/ && printf 'int unused_decl(int);\n' >> r/src/b.c
unit r b.c pkg b3.o || fail "setup: b3.o"
if LC_ALL=C readelf -x .note.vcc.unit b.o > nb.txt && LC_ALL=C readelf -x .note.vcc.unit b3.o > nb3.txt \
   && cmp -s <(sed 1,2d nb.txt) <(sed 1,2d nb3.txt) \
   && [ "$(member b.o.vcc.json object.asmSha256)" = "$(member b3.o.vcc.json object.asmSha256)" ] \
   && [ "$(py 'import json,sys; print(json.load(open(sys.argv[1]))["unit"]["document"] == json.load(open(sys.argv[2]))["unit"]["document"])' b.o.vcc.json b3.o.vcc.json)" = False ]; then
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b3.o.vcc.json > ce5a.log 2>&1 \
    && pass "certificate: the record of a unit with another program but the same assembly binds the note (the replay alone cannot tell)" \
    || fail "certificate: same-assembly record: $(tail -1 ce5a.log)"
  refused "certificate: a changed post-intake unit with identical bytes is refused by the certificate" \
    "the image's frozen unit 2, src/b.c, is not the certificate's unit 2" ce5.log \
    "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b3.o.vcc.json --certificate=c.json
else fail "certificate: the fixture's unused declaration changed the note, or not the unit"; fi
# An extra visible source unit: with a certificate it is refused, without
# its source replay (the source is here, so a replay would succeed: it
# does without a certificate).
printf 'int k(void);\nint g(int);\n' > k.c
link app-s a.o b.o s.o || fail "setup: app-s"
"$cc" --check-image=app-s --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json > ce6a.log 2>&1 \
  && pass "certificate: without a certificate, a source unit beside frozen ones is replayed from its source" \
  || fail "certificate: mixed image: $(tail -1 ce6a.log)"
# ... and it is that replay: with the source changed since, the same
# check is refused as stale, while the certificate's refusal, which runs
# no source replay, is unchanged.
cp s.c s.c.orig && printf 'int k(void) { return 5; }\n' > s.c
refused "certificate: without a certificate, the source unit's replay is what runs (its source changed: refused)" \
  "s.c" ce6b.log "$cc" --check-image=app-s --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json
has -i "rebuild\|recompile" < ce6b.log || fail "certificate: the stale source's refusal does not say to rebuild: $(tail -1 ce6b.log)"
refused "certificate: an image with a source unit's record is refused with a certificate, by name, without its replay" \
  "the source unit s.c" ce6.log \
  "$cc" --check-image=app-s --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=c.json
mv s.c.orig s.c
# A frozen object linked twice (a declaration-only unit beside the others):
# with a certificate, refused (one tag twice in the unit list).
printf 'int g(int);\n' > p/src/d.c
unit p d.c pkg d.o || fail "setup: d.o"
link app-dd a.o b.o d.o d.o || fail "setup: app-dd"
cert c-abdd.json a.o.vcc.json b.o.vcc.json d.o.vcc.json d.o.vcc.json
refused "certificate: a frozen object linked twice is refused" "the frozen unit src/d.c more than once" ce7.log \
  "$cc" --check-image=app-dd --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --ast-record=d.o.vcc.json --certificate=c-abdd.json
"$cc" --check-image=app-dd --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --ast-record=d.o.vcc.json > ce7a.log 2>&1 \
  && pass "certificate: without a certificate, the same image (two copies of one frozen object) is checked" \
  || fail "certificate: two copies without a certificate: $(tail -1 ce7a.log)"
# ... but two copies of a unit with internal-linkage data are refused by
# placement (its local anchor repeated), without a certificate too.
printf 'static int sd_counter = 5;\n' > p/src/sd.c
unit p sd.c pkg sd.o && nm sd.o | has sd_counter && link app-sd a.o b.o sd.o sd.o || fail "setup: app-sd: $(tail -1 sd.o.log)"
"$cc" --check-image=app-sd --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --ast-record=sd.o.vcc.json > ce7b.log 2>&1 \
  && fail "certificate: two copies of a unit with internal data are accepted without a certificate" \
  || { has -F "names several symbols of the image" < ce7b.log && pass "certificate: without a certificate, two copies of a unit with internal data are refused by placement" \
       || fail "certificate: two copies with data: $(tail -1 ce7b.log)"; }
# Two distinct notes of one tag: the declaration-only d.c compiled at
# another PIE level (its tag is its package's, manifest's and path's).
unit p d.c pkg d1.o -fPIE || fail "setup: d1.o"
link app-dt a.o b.o d.o d1.o || fail "setup: app-dt"
refused "tags: two distinct frozen notes of one tag (one unit at two PIE levels) are refused" "two lean-cc units with the tag" tg1.log \
  "$cc" --check-image=app-dt --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --ast-record=d.o.vcc.json --ast-record=d1.o.vcc.json
# The record of the PIE-level-2 build (same tag and assembly) given for
# the PIE-level-0 note: no record, and the near miss named.
refused "binding: a record of the unit at another PIE level does not bind its note, and is named" \
  "d1.o.vcc.json has its tag and hash, with PIE level 2" bd7.log \
  "$cc" --check-image=app-dd --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --ast-record=d1.o.vcc.json
# Each logical field of the note is compared: the namespace, root or path
# changed alone (tag, hash and PIE level kept) leaves the note unbound.
ns=$(member b.o.vcc.json config.unitTag.namespace)
notefield app app-ns b.c 6 "${ns%?}$( [ "${ns: -1}" = 0 ] && echo 1 || echo 0)" \
  && notefield app app-root b.c 7 srd && notefield app app-path b.c 8 b.d || fail "setup: app-ns, app-root, app-path"
refused "binding: a note of another namespace (tag, hash and PIE level kept) is not bound" "has no AST record" bd8.log \
  "$cc" --check-image=app-ns --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json
refused "binding: a note of another root is not bound" "the frozen unit srd/b.c" bd9.log \
  "$cc" --check-image=app-root --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json
refused "binding: a note of another path is not bound" "the frozen unit src/b.d" bd10.log \
  "$cc" --check-image=app-path --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json
has -F "PIE level 0, optimisation level O0, stack-clash setting off)" < bd7.log && pass "binding: the refusal gives the note's PIE and optimisation levels" || fail "binding: no PIE or optimisation level: $(tail -1 bd7.log)"
# The note's optimisation level changed alone (tag, hash and the rest
# kept): unbound, and the record's own level named as the near miss.
if notefield app app-lvl b.c 4 O1; then
  refused "binding: a note of another optimisation level is not bound, and the record's level is named" \
    "b.o.vcc.json has its tag and hash, with PIE level 0, optimisation level O0" bd11.log \
    "$cc" --check-image=app-lvl --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json
  has -F "optimisation level O1, stack-clash setting off)" < bd11.log && pass "binding: the refusal gives the note's level" || fail "binding: no note level: $(tail -1 bd11.log)"
else fail "setup: app-lvl"; fi
# A frozen unit the link discarded whole (--gc-sections), between two
# kept ones: listed, and not one of the certificate's units. (bg.c is b.c
# without its data, which --gc-sections would discard alone.)
printf 'int unused_fn(int x) { return x - 9; }\n' > p/src/e.c
printf 'int g(int x) { return x * 3 + 1; }\n' > p/src/bg.c
unit p e.c pkg e.o && unit p bg.c pkg bg.o || fail "setup: e.o, bg.o"
ld -static --emit-relocs --gc-sections start.o a.o e.o bg.o -o app-gc || fail "setup: app-gc"
cert c-abg.json a.o.vcc.json bg.o.vcc.json
"$cc" --check-image=app-gc --ast-record=a.o.vcc.json --ast-record=e.o.vcc.json --ast-record=bg.o.vcc.json --certificate=c-abg.json > gc1.log 2>&1 \
  && has "discarded frozen unit src/e.c" < gc1.log \
  && pass "discards: a frozen unit the link discarded whole is listed, and the kept ones are the certificate's" \
  || fail "discards: $(tail -2 gc1.log)"
cert c-aebg.json a.o.vcc.json e.o.vcc.json bg.o.vcc.json
refused "discards: a certificate that lists the discarded unit is refused" "the image kept 2 frozen units" gc2.log \
  "$cc" --check-image=app-gc --ast-record=a.o.vcc.json --ast-record=e.o.vcc.json --ast-record=bg.o.vcc.json --certificate=c-aebg.json
refused "discards: a discarded frozen unit's visible note still needs its AST record" "the frozen unit src/e.c" gc4.log \
  "$cc" --check-image=app-gc --ast-record=a.o.vcc.json --ast-record=bg.o.vcc.json --certificate=c-abg.json
# A frozen unit the link kept only part of (b.c's unreferenced data
# discarded) is refused.
ld -static --emit-relocs --gc-sections start.o a.o b.o -o app-gcb || fail "setup: app-gcb"
refused "discards: a frozen unit the link kept only part of is refused" "only a whole unit may be discarded" gc3.log \
  "$cc" --check-image=app-gcb --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=c.json
# The certificate's own format: another format, an unknown member, a
# program not in its canonical text, a program for another target.
tamper c.json cf1.json 'r["format"]="vcc-other"'
refused "certificate: another format is refused" "not an image certificate" cf1.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=cf1.json
tamper c.json cf2.json 'r["extra"]=1'
refused "certificate: an unknown member is refused" "not exactly" cf2.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=cf2.json
tamper c.json cf3.json 'r["units"][0]["program"]=json.dumps(json.loads(r["units"][0]["program"]), indent=1)'
refused "certificate: a program not in its canonical text is refused" "not the canonical encoding" cf3.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=cf3.json
tamper c.json cf4.json 'p=json.loads(r["units"][0]["program"]); p["target"]="aarch64-linux"; r["units"][0]["program"]=json.dumps(p, separators=(",",":"), ensure_ascii=False)'
refused "certificate: a program for another target is refused" "is for the target" cf4.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=cf4.json
# A version-1 certificate (its profiles without the trailing-array
# level, otherwise this one) is refused by its version.
tamper c.json cf5.json 'r["version"]=1; [u["profile"].pop("flexArrays") for u in r["units"]]'
refused "certificate: a version-1 certificate (no trailing-array level) is refused by its version" "an image certificate of another version than this lean-cc's (2)" cf5.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=cf5.json

# A declaration-only frozen unit alone, beside host code (main, not
# lean-cc's): nothing to compare, refused with a certificate too.
printf 'int main(void) { return 0; }\n' > hm.c
gcc -c -fno-pie hm.c -o hm.o && link app-d d.o hm.o || fail "setup: app-d"
cert c-d.json d.o.vcc.json
refused "certificate: an image whose only frozen unit is declarations alone is refused" "have no code or data" dc1.log \
  "$cc" --check-image=app-d --ast-record=d.o.vcc.json --certificate=c-d.json
# A frozen unit calling host code (no record): its declaration's arity is
# inferred, so the image is accepted, and a disagreeing --foreign= is
# refused.
mkdir -p f && cp -r p/sys p/m.json f/ && mkdir -p f/src
printf 'int host(int);\nint main(void) { return host(2) == 5 ? 0 : 1; }\n' > f/src/a.c
printf 'int host(int x) { return x + 3; }\n' > host.c
unit f a.c pkg fa.o && gcc -c -fno-pie host.c -o host.o && link app-f fa.o host.o || fail "setup: app-f"
./app-f || fail "setup: app-f exits $?"
cert c-f.json fa.o.vcc.json
"$cc" --check-image=app-f --ast-record=fa.o.vcc.json --certificate=c-f.json > fo1.log 2>&1 \
  && pass "foreign: a frozen unit's call of host code is checked with the arity its declaration gives" || fail "foreign: $(tail -2 fo1.log)"
"$cc" --check-image=app-f --ast-record=fa.o.vcc.json --certificate=c-f.json --foreign=host:2 > fo2.log 2>&1 \
  && fail "foreign: a disagreeing --foreign=host:2 is accepted" \
  || { has -F "but our units' declarations give host:1" < fo2.log && pass "foreign: a disagreeing --foreign=host:2 is refused" || fail "foreign: refusal: $(tail -1 fo2.log)"; }
"$cc" --check-image=app-f --ast-record=fa.o.vcc.json --certificate=c-f.json --foreign=host:1:sse > fo3.log 2>&1 \
  && fail "foreign: a disagreeing result class --foreign=host:1:sse is accepted" \
  || { has -F "declared as host:1:sse (--foreign, or one of our units' declarations), but our units' declarations give host:1" < fo3.log && pass "foreign: a disagreeing result class --foreign=host:1:sse is refused" || fail "foreign: result-class refusal: $(tail -1 fo3.log)"; }

# A C99 unit beside a C17 one: each replay has its record's profile, and
# the certificate of both actual profiles is accepted.
mkpkg p99 c99
unit p99 b.c pkg99 b99.o || fail "setup: b99.o: $(tail -1 b99.o.log)"
[ "$(member b99.o.vcc.json config.profile.std)" = c99 ] || fail "setup: b99.o's profile is not C99"
link app-99 a.o b99.o || fail "setup: app-99"
cert c-99.json a.o.vcc.json b99.o.vcc.json
"$cc" --check-image=app-99 --ast-record=a.o.vcc.json --ast-record=b99.o.vcc.json --certificate=c-99.json > pr1.log 2>&1 \
  && pass "certificate: a C99 frozen unit beside a C17 one is accepted with each record's profile" || fail "certificate: C99: $(tail -2 pr1.log)"

# --- The modes: the records and the certificate are of the image's own
# frozen units.
refused "modes: --certificate= with --c-unit is refused" "not with --unit, --c-unit" mo1.log \
  "$cc" --check-image=app --c-unit=k.c --certificate=c.json
refused "modes: --certificate= with --unit is refused" "not with --unit, --c-unit" mo2.log \
  "$cc" --check-image=app --unit=demo --certificate=c.json
refused "modes: --certificate= with --loader-only is refused" "not with --unit, --c-unit" mo3.log \
  "$cc" --check-image=app --loader-only --certificate=c.json
refused "modes: --ast-record= with --c-unit is refused" "not with --unit, --c-unit" mo5.log \
  "$cc" --check-image=app --c-unit=k.c --ast-record=a.o.vcc.json
refused "modes: --ast-record= with --unit is refused" "not with --unit, --c-unit" mo6.log \
  "$cc" --check-image=app --unit=demo --ast-record=a.o.vcc.json
refused "modes: --ast-record= with --loader-only is refused" "not with --unit, --c-unit" mo7.log \
  "$cc" --check-image=app --loader-only --ast-record=a.o.vcc.json
refused "modes: --ast-record= with --emit-unit is refused" "not with --unit, --c-unit" mo8.log \
  "$cc" --emit-unit=demo --ast-record=a.o.vcc.json
refused "modes: --certificate= with --emit-unit is refused" "not with --unit, --c-unit" mo9.log \
  "$cc" --emit-unit=demo --certificate=c.json
refused "modes: --certificate= given twice is refused" "given more than once" mo4.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=c.json --certificate=c.json

# --- The link and the image: what the C units' link and the image check
# refuse, after the replay.
mkdir -p w && cp -r p/src p/sys p/m.json w/
printf 'int g(unsigned x) { return (int)x * 3 + 1; }\n' > w/src/b.c
unit w b.c pkg bw.o && link app-w a.o bw.o || fail "setup: app-w"
refused "link: units whose declarations do not link as C (g(int) against g(unsigned)) are refused" "the C units do not link" li1.log \
  "$cc" --check-image=app-w --ast-record=a.o.vcc.json --ast-record=bw.o.vcc.json
cert c-w.json a.o.vcc.json bw.o.vcc.json
refused "link: ... and so with the certificate of those two units" "the C units do not link" li1c.log \
  "$cc" --check-image=app-w --ast-record=a.o.vcc.json --ast-record=bw.o.vcc.json --certificate=c-w.json
printf 'extern int arr[2];\nint main(void) { return arr[0]; }\n' > w/src/a.c
printf 'int arr[1];\n' > w/src/b.c
unit w a.c pkg aa.o && unit w b.c pkg ab.o && link app-arr aa.o ab.o || fail "setup: app-arr"
refused "link: an array declared with another length (arr[2] against arr[1]) is refused" "the C units do not link" li2.log \
  "$cc" --check-image=app-arr --ast-record=aa.o.vcc.json --ast-record=ab.o.vcc.json
# A flipped byte of an initialised object (counter = 5) in the image.
py '
import struct, sys
b = bytearray(open("app","rb").read())
shoff, = struct.unpack_from("<Q", b, 0x28); shentsize, shnum, shstrndx = struct.unpack_from("<HHH", b, 0x3a)
def sh(i): return struct.unpack_from("<IIQQQQIIQQ", b, shoff + i * shentsize)
strtab = sh(shstrndx)[4]
for i in range(shnum):
    s = sh(i); name = b[strtab + s[0]: b.index(0, strtab + s[0])].decode()
    if name == ".data": b[s[4]] ^= 0xff; break
else: sys.exit(1)
open("app-flip","wb").write(bytes(b))' && chmod +x app-flip || fail "setup: app-flip"
refused "image: a flipped byte of an initialised object is refused after a successful replay" "ImageError.data" im1.log \
  "$cc" --check-image=app-flip --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json --certificate=c.json

# --- Another build's record (#293's eighteenth review, P3 3), made by
# editing this build's: ov1 substitutes the assembly digest (and the
# producer digest), and is refused at the replay, which compiles the unit
# to other assembly; ov2 substitutes only the producer digest, and passes,
# since the replay, not the producer, decides.  The trusted premise
# (docs/LVCC-COMPILE.md) is the replaying checker's correspondence with
# the consumer's definitions.
tamper b.o.vcc.json ov1.json 'r["object"]["asmSha256"]="0"*64; r["producer"]["executableSha256"]="a"*64'
refused "build: a simulated assembly-digest mismatch (ov1) is refused at the replay" \
  "compiles to other assembly than the record names" ov1.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=ov1.json
tamper b.o.vcc.json ov2.json 'r["producer"]["executableSha256"]="a"*64'
"$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=ov2.json > ov2.log 2>&1 \
  && pass "build: a producer-digest-only substitution (ov2) is accepted (the trusted premise's case)" \
  || fail "build: producer-digest-only substitution: $(tail -1 ov2.log)"

# --- The driver's checked link of frozen objects (docs/DRIVER.md,
# *Frozen units*): each frozen note the image carries is replayed from its
# AST record, given with -fvcc-frozen-record=, never from source.
fr() { local a; for a in "$@"; do printf -- '-fvcc-frozen-record=%s\n' "$a"; done; }
"$cc" -nostdlib a.o b.o -o lk1 $(fr a.o.vcc.json b.o.vcc.json) > lk1.log 2>&1 && ./lk1 && ! has "was not run" < lk1.log \
  && pass "driver: a freestanding link of frozen objects is checked, from their AST records, and runs" || fail "driver: freestanding: $(tail -2 lk1.log)"
refused "driver: a frozen object without its AST record is refused, by name" "the frozen unit src/b.c" lk2.log \
  "$cc" -nostdlib a.o b.o -o lk2 $(fr a.o.vcc.json)
has -F "has no AST record among the -fvcc-frozen-record= files" < lk2.log && [ ! -e lk2 ] \
  && pass "driver: the refusal names the option, and nothing is published" || fail "driver: missing record: $(tail -1 lk2.log)"
"$cc" -no-pie a.o b.o -o lk3 $(fr a.o.vcc.json b.o.vcc.json) > lk3.log 2>&1 && ./lk3 && ! has "was not run" < lk3.log \
  && pass "driver: a hosted link of frozen objects is checked" || fail "driver: hosted: $(tail -2 lk3.log)"
refused "driver: a stale AST record (the unit rebuilt with other code) does not bind the frozen note" "the frozen unit src/b.c" lk4.log \
  "$cc" -nostdlib a.o b.o -o lk4 $(fr a.o.vcc.json b2.o.vcc.json)
# Source and frozen units in one link: g from a C source compiled here.
printf 'int g(int x) { return x * 3 + 1; }\n' > gs.c
"$cc" -nostdlib a.o gs.c -o lk5 $(fr a.o.vcc.json) > lk5.log 2>&1 && ./lk5 \
  && pass "driver: a frozen object and a C source compiled here link, checked" || fail "driver: mixed: $(tail -2 lk5.log)"
"$cc" -nostdlib a.o bw.o -o lk5w $(fr a.o.vcc.json bw.o.vcc.json) > lk5w.log 2>&1 && fail "driver: g(int) against g(unsigned) accepted" \
  || { has "the C units do not link" < lk5w.log && pass "driver: frozen units whose declarations do not link as C are refused" || fail "driver: C link: $(tail -1 lk5w.log)"; }
# A frozen unit the link discarded whole is listed by its record, on
# standard output.
"$cc" -nostdlib -Wl,--gc-sections a.o e.o bg.o -o lk6 $(fr a.o.vcc.json e.o.vcc.json bg.o.vcc.json) > lk6.out 2> lk6.err \
  && has "discarded frozen unit src/e.c" < lk6.out && ./lk6 \
  && pass "driver: a frozen unit the link discarded whole is listed on standard output" || fail "driver: discards: $(tail -2 lk6.err)"
# The checked link binds the frozen note by its stack-clash setting too
# (milestone 9, 7a): the record of the unit compiled under the flag
# binds it; the same record with the Boolean flipped (the same assembly)
# does not, and the link is refused.
if [ -s bsc.o.vcc.json ] && [ -s bsc-off.json ]; then
  "$cc" -nostdlib a.o bsc.o -o lk-sc $(fr a.o.vcc.json bsc.o.vcc.json) > lk-sc.log 2>&1 \
    && pass "driver: a frozen unit compiled under -fstack-clash-protection is bound by its record" || fail "driver: stack-clash record: $(tail -2 lk-sc.log)"
  refused "driver: the record with the stack-clash setting flipped does not bind the note" \
    "stack-clash setting on) has no AST record" lk-sc2.log \
    "$cc" -nostdlib a.o bsc.o -o lk-sc2 $(fr a.o.vcc.json bsc-off.json)
else fail "setup: the stack-clash records for the checked link"; fi
# An object note of the previous frozen format (vcc-unit-frozen-2, no
# stack-clash field) with a current record: the checked link and the
# image check refuse it by its format's name (milestone 9, 7a).
if LC_ALL=C objcopy --dump-section .note.vcc.unit=b-note.bin b.o b-dump.o && py 'import sys,struct
b=open(sys.argv[1],"rb").read(); nsz,dsz,ty=struct.unpack("<III",b[:12]); off=12+((nsz+3)//4)*4
d=b[off:off+dsz].split(b"\0"); assert d[0]==b"vcc-unit-frozen-3" and len(d)==10
d=[b"vcc-unit-frozen-2"]+d[1:5]+d[6:]; nd=b"\0".join(d)
open(sys.argv[2],"wb").write(struct.pack("<III",nsz,len(nd),ty)+b[12:off]+nd+b"\0"*(-len(nd)%4))' b-note.bin b-note-old.bin \
   && LC_ALL=C objcopy --update-section .note.vcc.unit=b-note-old.bin b.o b-old.o && link app-old a.o b-old.o; then
  refused "driver: the checked link refuses a frozen note of the previous format by name" \
    "format 'vcc-unit-frozen-2'" lk-old.log "$cc" -nostdlib a.o b-old.o -o lk-old $(fr a.o.vcc.json b.o.vcc.json)
  refused "check: the image check refuses a frozen note of the previous format by name" \
    "format 'vcc-unit-frozen-2'" ck-old.log "$cc" --check-image=app-old --ast-record=a.o.vcc.json --ast-record=b.o.vcc.json
else fail "setup: an object note of the previous frozen format"; fi
# A record of a unit the link did not include (an archive member it took
# no symbol from, say) is not used.
"$cc" -nostdlib a.o b.o -o lk7 $(fr a.o.vcc.json b.o.vcc.json x.o.vcc.json) > lk7.log 2>&1 \
  && pass "driver: an AST record of a unit the link does not include is not used" || fail "driver: unused record: $(tail -1 lk7.log)"
# Two packages, one path each (src/u.c): under distinct manifests their
# tags differ, and the link is checked; under identical manifests (one
# package name) the two units have one tag, and the link is refused.
for d in u1 u2 u3; do mkpkg $d; done
mkpkg u3 c99
printf 'int u_one(void) { return 1; }\n' > u1/src/u.c
printf 'int u_two(void) { return 2; }\n' > u2/src/u.c
printf 'int u_two(void) { return 2; }\n' > u3/src/u.c
unit u1 u.c pkg u1.o && unit u2 u.c pkg u2.o && unit u3 u.c pkg u3.o || fail "setup: u1.o, u2.o, u3.o"
"$cc" -nostdlib a.o b.o u1.o u3.o -o lk8 $(fr a.o.vcc.json b.o.vcc.json u1.o.vcc.json u3.o.vcc.json) > lk8.log 2>&1 \
  && pass "driver: two packages' units of one path under distinct manifests are checked together" || fail "driver: two packages: $(tail -2 lk8.log)"
refused "driver: two packages' units of one path under identical manifests (one tag) are refused" "two lean-cc units with the tag" lk9.log \
  "$cc" -nostdlib a.o b.o u1.o u2.o -o lk9 $(fr a.o.vcc.json b.o.vcc.json u1.o.vcc.json u2.o.vcc.json)
# The option is of a final link.
refused "driver: -fvcc-frozen-record= with -c is refused" "only in a final link" lk10.log \
  "$cc" -c gs.c -o gs.o -fvcc-frozen-record=a.o.vcc.json
refused "driver: -fvcc-frozen-record= with -r is refused" "only in a final link" lk11.log \
  "$cc" -r a.o -o lkr.o -fvcc-frozen-record=a.o.vcc.json
refused "driver: -fvcc-frozen-record= with no file name is refused" "needs a file name" lk12.log \
  "$cc" -nostdlib a.o b.o -o lk12 -fvcc-frozen-record=
refused "driver: one unit's AST record given twice is refused" "is given twice" lk13.log \
  "$cc" -nostdlib a.o b.o -o lk13 $(fr a.o.vcc.json b.o.vcc.json b.o.vcc.json)
# The optimisation level: an -O1 frozen object links, checked, from its
# own record; the -O0 record of the same unit (one tag) does not bind its
# note, and the refusal names the note's level.
if unit p b.c pkg bo1.o -O1 && member bo1.o.vcc.json config.codegen.optLevel | has -x O1; then
  "$cc" -nostdlib a.o bo1.o -o lk14 $(fr a.o.vcc.json bo1.o.vcc.json) > lk14.log 2>&1 && ./lk14 && ! has "was not run" < lk14.log \
    && pass "driver: an -O1 frozen object is checked from its -O1 AST record" || fail "driver: -O1: $(tail -2 lk14.log)"
  refused "driver: the -O0 record does not bind an -O1 frozen note" "optimisation level O1, stack-clash setting off) has no AST record" lk15.log \
    "$cc" -nostdlib a.o bo1.o -o lk15 $(fr a.o.vcc.json b.o.vcc.json)
else fail "setup: bo1.o at -O1: $(tail -2 bo1.o.log bo1.o.fx.log)"; fi
# A level-sensitive frozen unit (p[i]'s scaled-index lea at -O1, which
# -O0 does not emit): the -O1 object, its record replayed at O1, is
# checked by the driver's link and by --check-image (with a certificate)
# alike, and runs.
mkpkg lp
cat > lp/src/b.c <<'C'
long tab[2] = { 2, 0 };
long at(long *p, long i) { return p[i]; }
int g(int x) { return (int)at(tab, x - 2) * 3 + 1; }
C
if unit lp a.c pkg la.o && unit lp b.c pkg lb1.o -O1 && member lb1.o.vcc.json config.codegen.optLevel | has -x O1 \
   && LC_ALL=C objdump -d lb1.o | has 'lea .*,8),'; then
  "$cc" -nostdlib la.o lb1.o -o lk16 $(fr la.o.vcc.json lb1.o.vcc.json) > lk16.log 2>&1 && ./lk16 && ! has "was not run" < lk16.log \
    && pass "driver: a level-sensitive -O1 frozen object is checked from its record and runs" || fail "driver: level-sensitive -O1: $(tail -2 lk16.log)"
  if link applv la.o lb1.o; then
    cert clv.json la.o.vcc.json lb1.o.vcc.json
    "$cc" --check-image=applv --ast-record=la.o.vcc.json --ast-record=lb1.o.vcc.json --certificate=clv.json > lk17.log 2>&1 \
      && pass "check: an image of a level-sensitive -O1 frozen unit is replayed at O1 and is the certificate's" || fail "check: level-sensitive -O1: $(tail -2 lk17.log)"
  else fail "setup: ld cannot link la.o lb1.o"; fi
else fail "setup: lb1.o at -O1: $(tail -2 lb1.o.log lb1.o.fx.log)"; fi
# An AST record of an earlier version (6, before the trailing-array level),
# otherwise valid, is refused by version in both the image check and the
# checked link.
py 'import sys; s=open(sys.argv[1]).read(); assert "\"version\":7," in s; open(sys.argv[2],"w").write(s.replace("\"version\":7,", "\"version\":6,", 1))' b.o.vcc.json bv6.json || fail "setup: bv6.json"
refused "check: a version-6 AST record is refused" "another version" lk18.log \
  "$cc" --check-image=app --ast-record=a.o.vcc.json --ast-record=bv6.json
refused "driver: a version-6 AST record is refused" "another version" lk19.log \
  "$cc" -nostdlib a.o b.o -o lk19 $(fr a.o.vcc.json bv6.json)

echo "image-ast: $passes passed, $fails failed"
wc -c < "$results" > /dev/null || { echo "FAIL the result counter $results cannot be read"; exit 2; }
echo "image-ast: $(wc -c < "$results" | tr -d ' ') results"
[ "$fails" -eq 0 ]
