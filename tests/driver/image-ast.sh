#!/usr/bin/env bash
# The AST-only image check (docs/design/IMAGE-CHECK.md section 6;
# docs/LVCC-COMPILE.md, *Checking an image of frozen units*): lean-cc
# --check-image replays an image's frozen units from their AST records
# (--ast-record=), never from source, and, with --certificate=, compares
# them in the image's order with an image certificate's programs and
# profiles. The images are freestanding ld links of frozen objects with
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
pass() { passes=$((passes+1)); echo "PASS $1"; }
fail() { fails=$((fails+1)); echo "FAIL $1"; }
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
open(sys.argv[1], "w").write(json.dumps({"format": "vcc-image-certificate", "version": 1, "units": units}, ensure_ascii=False) + "\n")' "$@"
}
member() { py 'import json,sys; j=json.load(open(sys.argv[1]))
for k in sys.argv[2].split("."): j=j[k]
print(j)' "$@"; }
# tamper IN OUT PYTHON: a copy of the JSON file IN with `r` changed.
tamper() { py 'import json,sys; r=json.load(open(sys.argv[1])); exec(sys.argv[3]); open(sys.argv[2],"w").write(json.dumps(r, ensure_ascii=False) + "\n")' "$1" "$2" "$3"; }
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
py 'import sys
b = bytearray(open("app","rb").read()); w = b"vcc-unit-frozen-1\x00"; i = b.find(w)
while i >= 0:
    f = bytes(b[i:i + 4096]).split(b"\x00")
    if f[5:7] == [b"src", b"b.c"] and f[3] == b"0":
        b[i + sum(len(x) + 1 for x in f[:3])] = ord("3"); break
    i = b.find(w, i + 1)
else: sys.exit(1)
open("app-pie3","wb").write(bytes(b))' || fail "setup: app-pie3"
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
has -F "PIE level 0)" < bd7.log && pass "binding: the refusal gives the note's PIE level" || fail "binding: no PIE level: $(tail -1 bd7.log)"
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
  || { has -F "but our units' prototype has 1" < fo2.log && pass "foreign: a disagreeing --foreign=host:2 is refused" || fail "foreign: refusal: $(tail -1 fo2.log)"; }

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

echo "image-ast: $passes passed, $fails failed"
[ "$fails" -eq 0 ]
