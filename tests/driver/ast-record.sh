#!/usr/bin/env bash
# Not POSIX mode, whose ulimit -f counts 512-byte blocks (the short-write
# fixture below counts 1024-byte ones).
set +o posix
# lean-cc -c with -fvcc-ast-record= and --check-ast-record= (docs/LVCC-COMPILE.md,
# issue #290): the record of a small scalar unit (FNV-1a of a word) is
# written, is deterministic, and checks against its object; a mismatched
# object, a tampered record, a stale record and another AST are refused;
# the invocations the record does not support are refused before
# anything is written; and publication failures after the object is
# written keep the old record.
#
# Usage: tests/driver/ast-record.sh LEAN-CC OUTDIR
set -uo pipefail
cc=$1; out=$2
# The compiler by an absolute path (the fixtures run in OUTDIR).
case $cc in */*) cc=$(cd "$(dirname "$cc")" && pwd)/$(basename "$cc") ;; esac
rm -rf "$out"; mkdir -p "$out"
passes=0; fails=0
# The completion trailer tests/run.sh checks (#773): each result line adds
# a byte to this file (from a subshell too), and the last line printed is
# "ast-record: N results", N the number of result lines (each one line: a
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
# has GREP-ARGS: grep -q of standard input that reads all of it (#58).
has() { local r; grep -q "$@"; r=$?; cat > /dev/null; return $r; }
# py SCRIPT ARGS: python3 in isolated mode (no user site directory, no
# current directory on the path, no PYTHON* variables), in UTF-8 mode
# whatever the locale.
py() { python3 -I -X utf8 -c "$@"; }

cd "$out" || exit 2
cat > fnv1a.c <<'C'
/* FNV-1a (64-bit) of the eight bytes of w, least significant first. */
unsigned long long fnv1a_word(unsigned long long w) {
  unsigned long long h = 0xcbf29ce484222325ULL;
  for (int i = 0; i < 8; i++) {
    h ^= (w >> (8 * i)) & 0xff;
    h *= 0x100000001b3ULL;
  }
  return h;
}
C
cat > fnv1a_std.c <<'C'
#include <stdint.h>
uint64_t fnv1a_word(uint64_t w) {
  uint64_t h = 0xcbf29ce484222325ULL;
  for (int i = 0; i < 8; i++) {
    h ^= (w >> (8 * i)) & 0xff;
    h *= 0x100000001b3ULL;
  }
  return h;
}
C
cat > other.c <<'C'
unsigned long long other_word(unsigned long long w) { return w ^ 0x5555ULL; }
C

# --- The record is written, and is deterministic.
if "$cc" -c fnv1a.c -o fnv1a.o -fvcc-ast-record=fnv1a.rec > c1.log 2>&1 && [ -s fnv1a.o ] && [ -s fnv1a.rec ]; then
  pass "record: -c writes the object and the record"
else fail "record: -c with -fvcc-ast-record= ($(tail -3 c1.log))"; fi
cp fnv1a.o fnv1a.o.1; cp fnv1a.rec fnv1a.rec.1
"$cc" -c fnv1a.c -o fnv1a.o -fvcc-ast-record=fnv1a.rec > c2.log 2>&1 \
  && cmp -s fnv1a.o fnv1a.o.1 && cmp -s fnv1a.rec fnv1a.rec.1 \
  && pass "record: a second compile writes the same object and record bytes" \
  || fail "record: not deterministic"
# Its members, in order, with digests that Python's hashlib recomputes.
if py '
import json, sys, hashlib
r = json.load(open("fnv1a.rec"))
keys = ["format","version","producer","toolchain","pins","ast","intakeInputs","unit","config","object","source"]
assert list(r) == keys, list(r)
assert open("fnv1a.rec","rb").read().endswith(b"}\n"), "no final newline"
assert r["format"] == "vcc-ast-record" and r["version"] == 7
# The FNV fixture includes no file: the preprocessor read none.
assert r["source"]["reads"] == [], r["source"]["reads"]
# Nor tested whether a file exists (__has_include).
assert r["source"]["lookups"] == [], r["source"]["lookups"]
assert (r["config"]["codegen"]["debugLevel"], r["config"]["codegen"]["dwarfVersion"]) == (0, 0)
assert r["config"]["codegen"]["debugPrefixMap"] == [] and r["source"]["compDir"] == ""
assert r["producer"]["input"] == "c-source" and r["ast"]["encoding"] == "cfrontend/ast"
assert r["unit"]["sha256"] == hashlib.sha256(r["unit"]["document"].encode()).hexdigest()
assert r["object"]["sha256"] == hashlib.sha256(open("fnv1a.o","rb").read()).hexdigest()
assert r["object"]["size"] == len(open("fnv1a.o","rb").read())
assert set(r["config"]["unitTag"]) == {"tag","namespace","root","path"}
assert r["config"]["profile"]["overflow"] == "undefined"
assert r["config"]["profile"]["std"] == "c17"
assert r["config"]["profile"]["flexArrays"] == 0
assert "LeanCFrontend" in r["pins"]
assert r["ast"]["sha256"] == hashlib.sha256(r["ast"]["document"].encode()).hexdigest()
# Nothing is pruned from the FNV fixture: its AST is its unit.
assert r["ast"]["sha256"] == r["unit"]["sha256"]
'; then pass "record: members, order and digests"; else fail "record: members or digests"; fi
# The assembly digest, against the assembly lean-cc -S prints, without
# the unit record note it appends.
if "$cc" -S fnv1a.c -o fnv1a.s > s.log 2>&1 && py '
import json, hashlib
s = open("fnv1a.s").read(); i = s.find("\n\t.section .note.vcc.unit,")
assert i > 0
assert json.load(open("fnv1a.rec"))["object"]["asmSha256"] == hashlib.sha256(s[:i].encode()).hexdigest()
'; then pass "record: object.asmSha256 is that of the -S assembly before the note"
else fail "record: asmSha256 ($(tail -2 s.log))"; fi
[ "$(py 'import json; print(json.load(open("fnv1a.rec"))["producer"]["executableSha256"])')" = \
  "$(sha256sum < "$(command -v "$cc" || echo "$cc")" | cut -c1-64)" ] \
  && pass "record: producer.executableSha256 is the lean-cc executable's" \
  || fail "record: executable digest"

# --- The check accepts the record with its object.
"$cc" --check-ast-record=fnv1a.rec fnv1a.o > k1.log 2>&1 && has "matches fnv1a.o" < k1.log \
  && pass "check: the record matches its object" || fail "check: rejects its own object ($(tail -2 k1.log))"
# A unit of the C99 edition (`-std=c99`): its profile names it, and the
# check accepts it.
"$cc" -std=c99 -c fnv1a.c -o fnv1a99.o -fvcc-ast-record=fnv1a99.rec > c99.log 2>&1 \
  && [ "$(py 'import json; print(json.load(open("fnv1a99.rec"))["config"]["profile"]["std"])')" = c99 ] \
  && "$cc" --check-ast-record=fnv1a99.rec fnv1a99.o > k99.log 2>&1 && has "matches fnv1a99.o" < k99.log \
  && pass "check: a C99 unit's record names the C99 edition and matches its object" \
  || fail "check: the C99 unit's record ($(tail -2 c99.log) $(tail -2 k99.log))"
# A unit at trailing-array level 3 (`-fstrict-flex-arrays=3`, S2a): its
# profile names the level, as a number, and the check accepts it; the
# default record names level 0.
"$cc" -fstrict-flex-arrays=3 -c fnv1a.c -o fnv1a3.o -fvcc-ast-record=fnv1a3.rec > fx3.log 2>&1 \
  && [ "$(py 'import json; print(repr(json.load(open("fnv1a3.rec"))["config"]["profile"]["flexArrays"]))')" = 3 ] \
  && [ "$(py 'import json; print(repr(json.load(open("fnv1a.rec"))["config"]["profile"]["flexArrays"]))')" = 0 ] \
  && "$cc" --check-ast-record=fnv1a3.rec fnv1a3.o > kfx3.log 2>&1 && has "matches fnv1a3.o" < kfx3.log \
  && pass "check: a level-3 unit's record names level 3 and matches its object" \
  || fail "check: the level-3 unit's record ($(tail -2 fx3.log) $(tail -2 kfx3.log))"
# With the AST given: the record's elaborated AST.
py 'import json; open("fnv1a.ast.json","w").write(json.load(open("fnv1a.rec"))["ast"]["document"])'
"$cc" --check-ast-record=fnv1a.rec fnv1a.o --ast=fnv1a.ast.json > k2.log 2>&1 && has "and the AST given" < k2.log \
  && pass "check: the record matches the AST given" || fail "check: rejects its AST ($(tail -2 k2.log))"
# Non-default dialect and preprocessing: recorded, and the pair checks.
cat > opts.c <<'C'
#ifndef WORD_MUL
#error WORD_MUL undefined
#endif
unsigned long long scaled(unsigned long long w) { return w * WORD_MUL; }
C
if "$cc" -std=c17 -DWORD_MUL=7 -c opts.c -o opts.o -fvcc-ast-record=opts.rec > r.log 2>&1 \
   && py 'import json; r = json.load(open("opts.rec")); s = r["source"]; assert s["std"] == "c17", s; assert "-DWORD_MUL=7" in s["cppArgs"], s' \
   && "$cc" --check-ast-record=opts.rec opts.o > k.log 2>&1 && has "matches opts.o" < k.log; then
  pass "check: -std=c17 with -D, recorded in source and checked"
else fail "check: -std=c17 with -D ($(tail -2 r.log k.log))"; fi
if "$cc" -std=c17 -DWORD_MUL=8 -c opts.c -o opts8.o -fvcc-ast-record=opts8.rec > r.log 2>&1 \
   && "$cc" --check-ast-record=opts8.rec opts8.o > k.log 2>&1 \
   && py 'import json; a = json.load(open("opts.rec"))["unit"]["document"]; b = json.load(open("opts8.rec"))["unit"]["document"]; assert a != b' \
   && ! cmp -s opts.o opts8.o; then
  pass "check: -DWORD_MUL=7 and -DWORD_MUL=8 give different units, each checked"
else fail "check: -DWORD_MUL=8 ($(tail -2 r.log k.log))"; fi
# The same AST, pretty-printed: the check compares canonical encodings.
py 'import json; open("fnv1a.ast.pretty.json","w").write(json.dumps(json.loads(json.load(open("fnv1a.rec"))["ast"]["document"]), indent=2, ensure_ascii=False))'
"$cc" --check-ast-record=fnv1a.rec fnv1a.o --ast=fnv1a.ast.pretty.json > r.log 2>&1 && has "and the AST given" < r.log \
  && pass "check: the record matches its AST pretty-printed" || fail "check: rejects its AST pretty-printed ($(tail -2 r.log))"
# The record with its members sorted: the same record.
py '
import json
r = json.load(open("fnv1a.rec"))
open("sorted.rec","w").write(json.dumps(r, sort_keys=True, ensure_ascii=False) + "\n")'
"$cc" --check-ast-record=sorted.rec fnv1a.o > r.log 2>&1 && has "matches fnv1a.o" < r.log \
  && pass "check: the record with its members sorted" || fail "check: rejects its sorted record ($(tail -2 r.log))"
# ... but it is not replaced as a destination (no lean-cc prefix), its bytes kept.
cp sorted.rec sorted.keep; rm -f sorted.o
if "$cc" -c fnv1a.c -o sorted.o -fvcc-ast-record=sorted.rec > r.log 2>&1; then fail "record: a re-serialized record replaced"
elif cmp -s sorted.rec sorted.keep && has "is not an AST record; it is not replaced" < r.log; then pass "record: a re-serialized record is not replaced, its bytes kept"
else fail "record: re-serialized destination: $(tail -2 r.log)"; fi
# A unit with a system header: intakeInputs lists it, and the check passes.
if "$cc" -c fnv1a_std.c -o fnv1a_std.o -fvcc-ast-record=fnv1a_std.rec > c3.log 2>&1 \
   && "$cc" --check-ast-record=fnv1a_std.rec fnv1a_std.o > k3.log 2>&1 \
   && py 'import json; r = json.load(open("fnv1a_std.rec")); assert any(f.endswith("stdint.h") for f in r["intakeInputs"]["systemFiles"])'; then
  pass "check: a unit including <stdint.h>, with its system files recorded"
else fail "check: unit with <stdint.h> ($(tail -2 c3.log k3.log))"; fi
# The files the preprocessor read: the system header among them, sorted,
# each once, the main file not.
if py 'import json; r = json.load(open("fnv1a_std.rec")); rs = r["source"]["reads"]; assert any(f.endswith("stdint.h") for f in rs), rs; assert rs == sorted(set(rs)), rs; assert not any(f.endswith("fnv1a_std.c") for f in rs), rs'; then
  pass "record: the files the preprocessor read (source.reads)"
else fail "record: source.reads of the unit with <stdint.h>"; fi
# A quoted header holding macros only: the preprocessor read it, so it is
# in source.reads, but no token of the unit comes from a system file of
# it, so it is not in intakeInputs.systemFiles (the two lists differ:
# reads are files opened, C17 6.10.2p3; systemFiles are tokens' files).
printf '#define MQ_K 7u\n' > mq.h
# Read twice (it has no guard) and after a header named later in order
# (zq.h before aq.h): the list holds each file once, sorted.
printf '#define ZQ 1\n' > zq.h; printf '#define AQ 1\n' > aq.h
printf '#include "zq.h"\n#include "mq.h"\n#include "mq.h"\n#include "aq.h"\nunsigned mq(void) { return MQ_K + ZQ + AQ; }\n' > mq.c
if "$cc" -c mq.c -o mq.o -fvcc-ast-record=mq.rec > c5.log 2>&1 \
   && py 'import json; r = json.load(open("mq.rec")); rs = r["source"]["reads"]; sf = r["intakeInputs"]["systemFiles"]; q = [f for f in rs if f.endswith(("mq.h", "zq.h", "aq.h"))]; assert len(q) == 3 and q == sorted(q) and q[0].endswith("aq.h") and q[2].endswith("zq.h"), rs; assert rs == sorted(set(rs)), rs; assert not any(f.endswith(("mq.h", "zq.h", "aq.h")) for f in sf), sf'; then
  pass "record: quoted headers of macros only are in source.reads, each once (one read twice) and sorted (one read later named earlier), not in intakeInputs.systemFiles"
else fail "record: quoted headers of macros only ($(tail -2 c5.log))"; fi
# Found by the system search (lean-cc takes no -isystem with C input
# yet): <stdbool.h>, a header of macros only, read, so in source.reads,
# but not in intakeInputs.systemFiles, beside <stdint.h>, whose
# declaration the unit uses, so in both (both are system headers by
# their search; only the one tokens come from is listed).
printf '#include <stdbool.h>\n#include <stdint.h>\nuint32_t sm(void) { return true; }\n' > sm.c
if "$cc" -c sm.c -o sm.o -fvcc-ast-record=sm.rec > c7.log 2>&1 \
   && py 'import json; r = json.load(open("sm.rec")); rs = r["source"]["reads"]; sf = r["intakeInputs"]["systemFiles"]; assert any(f.endswith("/stdbool.h") for f in rs) and any(f.endswith("/stdint.h") for f in rs), rs; assert any(f.endswith("int.h") or "/bits/" in f for f in sf), sf; assert not any(f.endswith("/stdbool.h") for f in sf), sf'; then
  pass "record: a system header of macros only (<stdbool.h>) is in source.reads, not systemFiles; one whose declaration is used (<stdint.h>) is read and gives system files"
else fail "record: system headers of macros only and of declarations ($(tail -2 c7.log))"; fi
# A unit whose system header has unused definitions (glibc's static inline
# byte swaps): the intake prunes them, so the elaborated AST is not the
# unit, and the check replays the pruning.
cat > bswap.c <<'C'
#include <byteswap.h>
unsigned long long twice(unsigned long long w) { return w * 2; }
C
# The stack-clash setting (milestone 9, 7a): a -fstack-clash-protection
# record names it, its note too, and checks; the Boolean flipped alone
# (the same assembly) is refused by the note, and so is a record without
# it or with another type.
printf 'int scs(int x) { return x + 1; }\n' > scs.c
if "$cc" -fstack-clash-protection -c scs.c -o lvsc.o -fvcc-ast-record=lvsc.rec > r.log 2>&1 \
   && py 'import json; r = json.load(open("lvsc.rec")); assert r["config"]["codegen"]["stackClashProtection"] is True' \
   && "$cc" --check-ast-record=lvsc.rec lvsc.o > k.log 2>&1 && has "matches lvsc.o" < k.log \
   && py 'import json; r = json.load(open("lvsc.rec")); r["config"]["codegen"]["stackClashProtection"] = False; json.dump(r, open("lvscf.rec", "w"))' \
   && ! "$cc" --check-ast-record=lvscf.rec lvsc.o > k.log 2>&1 && has "stack-clash setting, debug setting, compilation directory, preprocessing or date and time of translation than the record" < k.log \
   && py 'import json; r = json.load(open("lvsc.rec")); del r["config"]["codegen"]["stackClashProtection"]; json.dump(r, open("lvscd.rec", "w"))' \
   && ! "$cc" --check-ast-record=lvscd.rec lvsc.o > k.log 2>&1 && has "no member 'config.codegen.stackClashProtection'" < k.log \
   && py 'import json; r = json.load(open("lvsc.rec")); r["config"]["codegen"]["stackClashProtection"] = None; json.dump(r, open("lvscn.rec", "w"))' \
   && ! "$cc" --check-ast-record=lvscn.rec lvsc.o > k.log 2>&1 && has "stack-clash setting is not a boolean" < k.log \
   && py 'import json; r = json.load(open("lvsc.rec")); r["config"]["codegen"]["stackClashProtection"] = "true"; json.dump(r, open("lvscs.rec", "w"))' \
   && ! "$cc" --check-ast-record=lvscs.rec lvsc.o > k.log 2>&1 && has "stack-clash setting is not a boolean" < k.log; then
  pass "check: a -fstack-clash-protection record names it and checks; flipped, missing or not a Boolean it is refused"
else fail "check: stack-clash record ($(tail -2 r.log k.log))"; fi
if "$cc" -c bswap.c -o bswap.o -fvcc-ast-record=bswap.rec > c6.log 2>&1 \
   && py 'import json, hashlib; r = json.load(open("bswap.rec")); assert r["ast"]["sha256"] != r["unit"]["sha256"]; assert r["ast"]["sha256"] == hashlib.sha256(r["ast"]["document"].encode()).hexdigest(); assert r["unit"]["sha256"] == hashlib.sha256(r["unit"]["document"].encode()).hexdigest(); open("bswap.ast.json","w").write(r["ast"]["document"]); open("bswap.unit.json","w").write(r["unit"]["document"])' \
   && "$cc" --check-ast-record=bswap.rec bswap.o --ast=bswap.ast.json > k6.log 2>&1 && has "and the AST given" < k6.log \
   && has "unit SHA-256 $(py 'import json; print(json.load(open("bswap.rec"))["unit"]["sha256"])')" < k6.log; then
  pass "check: a unit whose header definitions are pruned, with its elaborated AST given; the unit digest printed"
else fail "check: pruned header unit ($(tail -2 c6.log k6.log))"; fi

# --- Mismatches are refused.
"$cc" -c other.c -o other.o -fvcc-ast-record=other.rec > c4.log 2>&1
expect_refused() {  # NAME PATTERN CHECK-ARGS...
  local name=$1 pat=$2; shift 2
  if "$cc" "$@" > r.log 2>&1; then fail "mismatch: $name accepted"
  elif has -- "$pat" < r.log; then pass "mismatch: $name refused"
  else fail "mismatch: $name refused for another reason: $(tail -2 r.log)"; fi
}
expect_refused "another unit's object" "the object is not the one the record names" \
  --check-ast-record=fnv1a.rec other.o
expect_refused "another unit's AST" "the AST given is not the one the record names" \
  --check-ast-record=fnv1a.rec fnv1a.o --ast=<(py 'import json; print(json.load(open("other.rec"))["unit"]["document"], end="")')
# The pruned unit given as the AST: not the elaborated AST the record names.
expect_refused "the post-intake unit given as the AST" "the AST given is not the one the record names" \
  --check-ast-record=bswap.rec bswap.o --ast=bswap.unit.json
# The system files emptied: the replayed intake prunes nothing.
py '
import json
r = json.load(open("bswap.rec")); r["intakeInputs"]["systemFiles"] = []
open("nosys.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
expect_refused "a record whose system files are emptied" "not the intake of its AST" \
  --check-ast-record=nosys.rec bswap.o
# The object's note with another assembly hash, the record's object
# digests made to match: the note is not the replayed compilation's.
py '
import json, hashlib
b = bytearray(open("fnv1a.o","rb").read())
i = b.index(b"vcc-unit-10\0")
fs = i
for _ in range(5): fs = b.index(b"\0", fs) + 1
assert all(chr(c) in "0123456789abcdef" for c in b[fs:fs+16]) and b[fs+16] == 0
b[fs] = ord("0") if b[fs] != ord("0") else ord("1")
open("tampered.o","wb").write(b)
r = json.load(open("fnv1a.rec"))
r["object"]["sha256"] = hashlib.sha256(b).hexdigest(); r["object"]["size"] = len(b)
open("tampered.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
expect_refused "an object whose note names other assembly" "names another tag, optimisation level or assembly" \
  --check-ast-record=tampered.rec tampered.o
# The optimisation level (version 4): recorded in config.codegen.optLevel,
# which the identity names and the check recompiles at. A record of an
# -O1 compile whose level is edited to O0 is refused: for a unit whose
# code depends on the level (p[i]'s indexed lea), by the replayed
# assembly; for one whose code does not, by the object's note, which
# records the level.
printf 'long at(long *p, long i) { return p[i]; }\n' > lvs.c
printf 'int one(void) { return 1; }\n' > lvf.c
if "$cc" -O1 -c lvs.c -o lvs.o -fvcc-ast-record=lvs.rec > r.log 2>&1 && "$cc" -O1 -c lvf.c -o lvf.o -fvcc-ast-record=lvf.rec >> r.log 2>&1 \
   && py 'import json; assert json.load(open("lvs.rec"))["config"]["codegen"]["optLevel"] == "O1"' \
   && "$cc" --check-ast-record=lvs.rec lvs.o > k.log 2>&1 && has "matches lvs.o" < k.log \
   && "$cc" -O0 -c lvs.c -o lvs0.o -fvcc-ast-record=lvs0rec.rec > r.log 2>&1 \
   && py 'import json; a = json.load(open("lvs.rec")); b = json.load(open("lvs0rec.rec")); assert b["config"]["codegen"]["optLevel"] == "O0"; assert a["object"]["asmSha256"] != b["object"]["asmSha256"]'; then
  pass "check: an -O1 record names its level and checks, and its assembly (before the note) differs from the -O0 one's"
else fail "check: -O1 record ($(tail -2 r.log k.log))"; fi
# The debug settings (version 5, D1b3a): a -g -gdwarf-4 record names
# level 2 at DWARF 4 and an identity with line rows (debugLines), and
# checks, with its level and version spelled 2.0 and 40e-1 too; its
# level edited to 0 is refused by the replayed assembly (the
# rows), its level edited to 1 (the same assembly) and its version edited
# by the object's note, and a level 3 or a
# version at level 0 as not a debug setting.
dbgrec() {  # IN OUT PYTHON-EDIT: IN's record with r edited
  py 'import json, sys; r = json.load(open(sys.argv[1])); c = r["config"]["codegen"]; exec(sys.argv[3]); json.dump(r, open(sys.argv[2], "w"))' "$@"
}
if "$cc" -g -gdwarf-4 -c lvs.c -o lvg.o -fvcc-ast-record=lvg.rec > r.log 2>&1 \
   && py 'import json; c = json.load(open("lvg.rec"))["config"]["codegen"]; assert (c["debugLevel"], c["dwarfVersion"]) == (2, 4), c' \
   && "$cc" --check-ast-record=lvg.rec lvg.o > k.log 2>&1 && has "matches lvg.o" < k.log \
   && py 's = open("lvg.rec").read()
for k, v in [("\"debugLevel\":2,", "\"debugLevel\":2.0,"), ("\"dwarfVersion\":4", "\"dwarfVersion\":40e-1")]:
    assert s.count(k) == 1, k; s = s.replace(k, v)
open("lvgn.rec", "w").write(s)' \
   && "$cc" --check-ast-record=lvgn.rec lvg.o > k.log 2>&1 && has "matches lvg.o" < k.log \
   && dbgrec lvg.rec lvg0.rec 'c["debugLevel"] = 0; c["dwarfVersion"] = 0' \
   && ! "$cc" --check-ast-record=lvg0.rec lvg.o > k.log 2>&1 && has "compiles to other assembly than the record names" < k.log \
   && dbgrec lvg.rec lvgl.rec 'c["debugLevel"] = 1' \
   && ! "$cc" --check-ast-record=lvgl.rec lvg.o > k.log 2>&1 && has "debug setting" < k.log \
   && dbgrec lvg.rec lvgv.rec 'c["dwarfVersion"] = 5' \
   && ! "$cc" --check-ast-record=lvgv.rec lvg.o > k.log 2>&1 && has "debug setting" < k.log \
   && dbgrec lvg.rec lvg3.rec 'c["debugLevel"] = 3' \
   && ! "$cc" --check-ast-record=lvg3.rec lvg.o > k.log 2>&1 && has "debug level is not 0, 1 or 2" < k.log \
   && dbgrec lvs.rec lvs05.rec 'c["dwarfVersion"] = 5' \
   && ! "$cc" --check-ast-record=lvs05.rec lvs.o > k.log 2>&1 && has "DWARF version is not 0 at debug level 0" < k.log; then
  pass "check: a -g -gdwarf-4 record names level 2 at DWARF 4 and checks (spelled 2.0 and 40e-1 too); its level or version edited, a level 3 and a version at level 0 are refused"
else fail "check: -g record ($(tail -2 r.log k.log))"; fi
# The debug prefix maps (version 6, D1b3b): a -g record of the unit by
# its absolute path under -fdebug-prefix-map=$PWD=/m names the maps in
# config.codegen.debugPrefixMap and the mapped compilation directory in
# source.compDir, and checks; its maps edited away are refused by the
# replayed assembly (the line table's file name), a map added that
# matches no name (the same assembly) and its compilation directory
# edited by the object's note, and maps at level 0 as naming no name.
here=$(pwd -P)
if "$cc" -g -fdebug-prefix-map="$here=/m" -c "$here/lvs.c" -o lvm.o -fvcc-ast-record=lvm.rec > r.log 2>&1 \
   && py 'import json, sys; r = json.load(open("lvm.rec")); assert r["config"]["codegen"]["debugPrefixMap"] == [[sys.argv[1], "/m"]], r["config"]["codegen"]; assert r["source"]["compDir"] == "/m", r["source"]' "$here" \
   && py 'import json; r = json.load(open("lvs.rec")); assert r["config"]["codegen"]["debugPrefixMap"] == [] and r["source"]["compDir"] == "", r' \
   && "$cc" --check-ast-record=lvm.rec lvm.o > k.log 2>&1 && has "matches lvm.o" < k.log \
   && dbgrec lvm.rec lvmx.rec 'c["debugPrefixMap"] = []' \
   && ! "$cc" --check-ast-record=lvmx.rec lvm.o > k.log 2>&1 && has "compiles to other assembly than the record names" < k.log \
   && dbgrec lvm.rec lvmu.rec 'c["debugPrefixMap"] = c["debugPrefixMap"] + [["/vcc-no-such-prefix", "/x"]]' \
   && ! "$cc" --check-ast-record=lvmu.rec lvm.o > k.log 2>&1 && has "debug setting, compilation directory, preprocessing or date and time of translation" < k.log \
   && dbgrec lvm.rec lvmd.rec 'r["source"]["compDir"] = "/elsewhere"' \
   && ! "$cc" --check-ast-record=lvmd.rec lvm.o > k.log 2>&1 && has "debug setting, compilation directory, preprocessing or date and time of translation" < k.log \
   && dbgrec lvs.rec lvs0m.rec 'c["debugPrefixMap"] = [["/a", "/b"]]' \
   && ! "$cc" --check-ast-record=lvs0m.rec lvs.o > k.log 2>&1 && has "debug prefix maps at debug level 0" < k.log; then
  pass "check: a -g -fdebug-prefix-map= record names its maps and compilation directory and checks; its maps or directory edited, and maps at level 0, are refused"
else fail "check: -g record with prefix maps ($(tail -2 r.log k.log))"; fi
# The level and the visibility together: an -O1 -fvisibility=hidden
# record of the level-sensitive unit names both (the settings, the
# identity), and checks; its visibility or its level edited alone is
# refused.
if "$cc" -O1 -fvisibility=hidden -c lvs.c -o lvsh.o -fvcc-ast-record=lvsh.rec > r.log 2>&1 \
   && py 'import json; r = json.load(open("lvsh.rec")); c = r["config"]["codegen"]; assert (c["optLevel"], c["visibility"]) == ("O1", "hidden"), c' \
   && "$cc" --check-ast-record=lvsh.rec lvsh.o > k.log 2>&1 && has "matches lvsh.o" < k.log \
   && py 'import json; r = json.load(open("lvsh.rec")); r["config"]["codegen"]["visibility"] = "default"; json.dump(r, open("lvshv.rec", "w"))' \
   && ! "$cc" --check-ast-record=lvshv.rec lvsh.o > k.log 2>&1 && has "compiles to other assembly than the record names" < k.log \
   && py 'import json; r = json.load(open("lvsh.rec")); r["config"]["codegen"]["optLevel"] = "O0"; json.dump(r, open("lvshl.rec", "w"))' \
   && ! "$cc" --check-ast-record=lvshl.rec lvsh.o > k.log 2>&1 && has "compiles to other assembly than the record names" < k.log; then
  pass "check: an -O1 -fvisibility=hidden record names both and checks; either edited alone is refused"
else fail "check: -O1 hidden record ($(tail -2 r.log k.log))"; fi
# The level and an explicit PIE level together: -O1 -fpie and -O1
# -fno-pie records of the level-sensitive unit each name both, and check;
# the -fpie one's PIE level edited to 0 is refused (the note records 1).
if "$cc" -O1 -fpie -c lvs.c -o lvsp1.o -fvcc-ast-record=lvsp1.rec > r.log 2>&1 && "$cc" -O1 -fno-pie -c lvs.c -o lvsp0.o -fvcc-ast-record=lvsp0.rec >> r.log 2>&1 \
   && py 'import json; a = json.load(open("lvsp1.rec"))["config"]["codegen"]; b = json.load(open("lvsp0.rec"))["config"]["codegen"]; assert (a["optLevel"], a["pie"], b["optLevel"], b["pie"]) == ("O1", 1, "O1", 0)' \
   && "$cc" --check-ast-record=lvsp1.rec lvsp1.o > k.log 2>&1 && has "matches lvsp1.o" < k.log \
   && "$cc" --check-ast-record=lvsp0.rec lvsp0.o > k.log 2>&1 && has "matches lvsp0.o" < k.log \
   && py 'import json; r = json.load(open("lvsp1.rec")); r["config"]["codegen"]["pie"] = 0; json.dump(r, open("lvsp1x.rec", "w"))' \
   && ! "$cc" --check-ast-record=lvsp1x.rec lvsp1.o > k.log 2>&1 && has "PIE or PIC level, visibility, stack-clash setting, debug setting, compilation directory, preprocessing or date and time of translation than the record" < k.log; then
  pass "check: -O1 -fpie and -O1 -fno-pie records name the level and the PIE level and check; another PIE level is refused"
else fail "check: -O1 with an explicit PIE level ($(tail -2 r.log k.log))"; fi
# The level and the PIC-only model together: a -fPIC -O1 record of a
# unit whose code depends on both (p[i]'s indexed lea at -O1, the alias
# call of its own function under pic) names pic 2, PIE level 0 and O1,
# and checks. Each setting edited alone is refused by the check that
# reads it: the code model's PIC level (config.codegen.pic 0, nonPic, no
# alias) and the level (O0) by the replayed assembly, the provenance's
# PIC level (source.pic 0) by the object's note.
printf 'long at(long *p, long i) { return p[i]; }\nlong use(long *p, long i) { return at(p, i); }\n' > lvc.c
if "$cc" -O1 -fPIC -c lvc.c -o lvc.o -fvcc-ast-record=lvc.rec > r.log 2>&1 \
   && py 'import json; c = json.load(open("lvc.rec"))["config"]["codegen"]; s = json.load(open("lvc.rec"))["source"]; assert (c["optLevel"], c["pie"], c["pic"], s["pie"], s["pic"]) == ("O1", 0, 2, 0, 2), (c, s)' \
   && "$cc" --check-ast-record=lvc.rec lvc.o > k.log 2>&1 && has "matches lvc.o" < k.log \
   && py 'import json; r = json.load(open("lvc.rec")); r["config"]["codegen"]["pic"] = 0; json.dump(r, open("lvcp.rec", "w"))' \
   && ! "$cc" --check-ast-record=lvcp.rec lvc.o > k.log 2>&1 && has "compiles to other assembly than the record names" < k.log \
   && py 'import json; r = json.load(open("lvc.rec")); r["source"]["pic"] = 0; json.dump(r, open("lvcs.rec", "w"))' \
   && ! "$cc" --check-ast-record=lvcs.rec lvc.o > k.log 2>&1 && has "PIE or PIC level, visibility, stack-clash setting, debug setting, compilation directory, preprocessing or date and time of translation than the record" < k.log \
   && py 'import json; r = json.load(open("lvc.rec")); r["config"]["codegen"]["optLevel"] = "O0"; json.dump(r, open("lvcl.rec", "w"))' \
   && ! "$cc" --check-ast-record=lvcl.rec lvc.o > k.log 2>&1 && has "compiles to other assembly than the record names" < k.log; then
  pass "check: a -fPIC -O1 record names pic 2, PIE level 0 and O1 and checks; its code model, its level or its provenance PIC level edited alone is refused"
else fail "check: -fPIC -O1 record ($(tail -2 r.log k.log))"; fi
# Every spelling records its own level (the writer's, and the note's, which
# the check compares): -O is O1, the last level given wins.
lvok=1
for sp in "-O0:O0" "-O:O1" "-O1:O1" "-O2:O2" "-O3:O3" "-Os:Os" "-Og:Og" "-O1 -O0:O0" "-O0 -O3:O3"; do
  flags=${sp%:*}; want=${sp##*:}
  # shellcheck disable=SC2086
  if "$cc" $flags -c lvf.c -o lvsp.o -fvcc-ast-record=lvsp.rec > r.log 2>&1 \
     && py 'import json, sys; assert json.load(open("lvsp.rec"))["config"]["codegen"]["optLevel"] == sys.argv[1]' "$want" \
     && "$cc" --check-ast-record=lvsp.rec lvsp.o > k.log 2>&1; then :
  else lvok=0; fail "record: '$flags' does not record $want ($(tail -1 r.log k.log))"; fi
done
[ $lvok = 1 ] && pass "record: each level spelling (-O0, -O, -O1 … -Og, the last given) records its level, and the record checks"
# The level-independent unit: the untouched record checks, and its O0 and
# O1 assembly agree, so only the level in the JSON differs below.
if "$cc" --check-ast-record=lvf.rec lvf.o > k.log 2>&1 && has "matches lvf.o" < k.log \
   && "$cc" -O0 -c lvf.c -o lvf0.o -fvcc-ast-record=lvf0rec.rec > r.log 2>&1 \
   && py 'import json; a = json.load(open("lvf.rec")); b = json.load(open("lvf0rec.rec")); assert a["object"]["asmSha256"] == b["object"]["asmSha256"]'; then
  pass "check: the level-independent unit's -O1 record checks, and its -O0 and -O1 assembly agree"
else fail "check: level-independent control ($(tail -2 r.log k.log))"; fi
for u in lvs lvf; do py '
import json, sys
r = json.load(open(sys.argv[1] + ".rec")); r["config"]["codegen"]["optLevel"] = "O0"
open(sys.argv[1] + "0.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")' $u; done
expect_refused "a level-dependent unit's record at another level" "compiles to other assembly than the record names" \
  --check-ast-record=lvs0.rec lvs.o
expect_refused "a level-independent unit's record at another level" "names another tag, optimisation level or assembly" \
  --check-ast-record=lvf0.rec lvf.o
# Between two nonzero levels too (O1 edited to O2, whose assembly is the
# same): the note's exact level is compared.
py '
import json
r = json.load(open("lvf.rec")); r["config"]["codegen"]["optLevel"] = "O2"
open("lvf2.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
expect_refused "a level-independent unit's O1 record edited to O2" "names another tag, optimisation level or assembly" \
  --check-ast-record=lvf2.rec lvf.o
# A level missing, of another type, or not one lean-cc knows (O4, o1).
for m in 'del:has no member '"'"'config.codegen.optLevel'"'"'' 'num:'"'"'config.codegen.optLevel'"'"' is not a string' \
         'null:'"'"'config.codegen.optLevel'"'"' is not a string' 'O4:optimisation level is not one this lean-cc compiles at' \
         'o1:optimisation level is not one this lean-cc compiles at'; do
  k=${m%%:*}; py '
import json, sys
r = json.load(open("lvf.rec")); cg = r["config"]["codegen"]; k = sys.argv[1]
if k == "del": del cg["optLevel"]
else: cg["optLevel"] = {"num": 1, "null": None}.get(k, k)
open("lvbad.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")' "$k"
  expect_refused "a record whose level is $k" "${m#*:}" --check-ast-record=lvbad.rec lvf.o
done
# Provenance the note does not have: another dialect.
py '
import json
r = json.load(open("fnv1a.rec")); r["source"]["std"] = "c89"
open("otherstd.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
expect_refused "a record naming another dialect" "another source, directory, dialect" \
  --check-ast-record=otherstd.rec fnv1a.o
# mutate SRC OUT PY: OUT is SRC's record with the Python statement PY
# applied to it (`r`; a caller that needs the object's bytes opens the
# object itself), written as lean-cc writes records. Fails, writing no
# OUT, if PY does.
mutate() {
  rm -f "$2"
  py "
import json, hashlib
r = json.load(open('$1')); $3
open('$2','w').write(json.dumps(r, separators=(',',':'), ensure_ascii=False) + '\n')"
}
# refused_by NAME PATTERN SRC OBJ PY: a fresh mutation of SRC (`mutate`)
# checked against OBJ is refused for PATTERN; a mutation that fails is a
# failure of the fixture, not a pass.
nm=0
refused_by() {
  local name=$1 pat=$2 src=$3 obj=$4 m; nm=$((nm+1)); m=m$nm.rec
  if mutate "$src" "$m" "$5" && [ -s "$m" ]; then
    expect_refused "$name" "$pat" --check-ast-record="$m" "$obj"
  else fail "mismatch: $name: the fixture could not be made"; fi
}
# Each format and producer gate on its own, on an otherwise valid record.
refused_by "another format" "not an AST record" fnv1a.rec fnv1a.o 'r["format"] = "vcc-other-record"'
refused_by "another producer tool" "another producer" fnv1a.rec fnv1a.o 'r["producer"]["tool"] = "other-cc"'
refused_by "a c-source record claiming the frozen producer" "intake inputs are of an unknown kind" fnv1a.rec fnv1a.o 'r["producer"]["input"] = "frozen-ast"'
refused_by "another producer input" "another producer" fnv1a.rec fnv1a.o 'r["producer"]["input"] = "other"'
# The intake inputs come before the AST (check 4, then 5).
refused_by "an unknown intake kind before a missing AST" "intake inputs are of an unknown kind" fnv1a.rec fnv1a.o 'r["intakeInputs"]["kind"] = "other"; del r["ast"]'
refused_by "another producer version" "producer values (lean-cc version, executable SHA-256) are not this lean-cc's" fnv1a.rec fnv1a.o 'r["producer"]["version"] = "0.0.0-other"'
# The other producer's members are refused (check 4).
refused_by "a frozen member in a c-source record" "members of the other producer's" fnv1a.rec fnv1a.o 'r["frozen"] = {"noteFormat": "vcc-unit-frozen-3", "manifest": "0" * 64, "main": "src/m.c"}'
refused_by "pinned-record inputs in a c-source record" "members of the other producer's" fnv1a.rec fnv1a.o 'r["intakeInputs"]["manifest"] = "{}"'
refused_by "a pinned record input alone in a c-source record" "other producer's (a frozen unit's record's intake input \`record\`)" fnv1a.rec fnv1a.o 'r["intakeInputs"]["record"] = "{}"'
# A missing or unexpected intake input is named.
refused_by "a c-source record without its system files" "intake inputs lack \`systemFiles\`" fnv1a.rec fnv1a.o 'del r["intakeInputs"]["systemFiles"]'
refused_by "an unexpected intake input in a c-source record" "unexpected member \`extra\`" fnv1a.rec fnv1a.o 'r["intakeInputs"]["extra"] = 0'
refused_by "another toolchain" "another toolchain or other pins" fnv1a.rec fnv1a.o 'r["toolchain"]["pinned"] = "leanprover/lean4:v0"'
refused_by "another pin" "another toolchain or other pins" fnv1a.rec fnv1a.o 'r["pins"]["LeanCFrontend"] = "0" * 40'
refused_by "the right object digest with another size" "the object is not the one the record names" fnv1a.rec fnv1a.o 'r["object"]["size"] += 1'
refused_by "a unit document not in canonical form (digest right)" "unit document is not the canonical encoding" fnv1a.rec fnv1a.o 'd = json.dumps(json.loads(r["unit"]["document"]), indent=1); r["unit"]["document"] = d; r["unit"]["sha256"] = hashlib.sha256(d.encode()).hexdigest()'
refused_by "intake inputs of another kind" "intake inputs are of an unknown kind" fnv1a.rec fnv1a.o 'r["intakeInputs"]["kind"] = "origins"'
# The files read: null (the host preprocessor) is a form the check takes;
# a list not sorted, repeating a name or of another type is refused.
refused_by "files read not sorted" "not sorted, each once" fnv1a_std.rec fnv1a_std.o 'r["source"]["reads"] = ["b.h", "a.h"]'
refused_by "a file read twice" "not sorted, each once" fnv1a_std.rec fnv1a_std.o 'r["source"]["reads"] = ["a.h", "a.h"]'
refused_by "files read of another type" "files the preprocessor read are not" fnv1a_std.rec fnv1a_std.o 'r["source"]["reads"] = [1]'
refused_by "files read missing" "no member 'source.reads'" fnv1a_std.rec fnv1a_std.o 'del r["source"]["reads"]'
if mutate fnv1a_std.rec nullreads.rec 'r["source"]["reads"] = None' \
   && "$cc" --check-ast-record=nullreads.rec fnv1a_std.o > k4.log 2>&1; then
  pass "check: files read null (the host preprocessor) is accepted"
else fail "check: files read null refused ($(tail -2 k4.log))"; fi
# The file lookups (__has_include, __has_include_next, __has_embed; #1482)
# likewise: null is accepted; entries
# out of order, repeated, not in their canonical form (a member missing,
# reordered or of another type, another operator, a start that is no
# natural number) or a member that is no list are refused, and so is a
# record without the member.
lk_a='{"op": "__has_include", "name": "a.h", "quoted": True, "dir": "", "start": 0, "found": "a.h"}'
lk_b='{"op": "__has_include", "name": "b.h", "quoted": False, "dir": None, "start": 0, "found": None}'
lk_e='{"op": "__has_embed", "name": "e.bin", "quoted": True, "dir": "", "start": 0, "found": "e.bin"}'
lk_refused="file lookups (__has_include, __has_include_next, __has_embed) are not lookups in their canonical form"
refused_by "lookups not sorted" "$lk_refused" fnv1a_std.rec fnv1a_std.o "r['source']['lookups'] = [$lk_b, $lk_a]"
refused_by "a lookup twice" "$lk_refused" fnv1a_std.rec fnv1a_std.o "r['source']['lookups'] = [$lk_a, $lk_a]"
refused_by "a lookup without its found member" "$lk_refused" fnv1a_std.rec fnv1a_std.o "l = $lk_a; del l['found']; r['source']['lookups'] = [l]"
refused_by "a lookup with its members reordered" "$lk_refused" fnv1a_std.rec fnv1a_std.o "l = $lk_a; r['source']['lookups'] = [dict(reversed(list(l.items())))]"
refused_by "a lookup by another operator" "$lk_refused" fnv1a_std.rec fnv1a_std.o "l = $lk_a; l['op'] = '#embed'; r['source']['lookups'] = [l]"
refused_by "a __has_embed lookup with an extra member" "$lk_refused" fnv1a_std.rec fnv1a_std.o "l = $lk_e; l['answer'] = 1; r['source']['lookups'] = [l]"
refused_by "__has_embed lookups out of order" "$lk_refused" fnv1a_std.rec fnv1a_std.o "r['source']['lookups'] = [$lk_a, $lk_e]"
refused_by "a __has_embed lookup twice" "$lk_refused" fnv1a_std.rec fnv1a_std.o "r['source']['lookups'] = [$lk_e, $lk_e]"
refused_by "a __has_embed lookup whose quoted is a string" "$lk_refused" fnv1a_std.rec fnv1a_std.o "l = $lk_e; l['quoted'] = 'yes'; r['source']['lookups'] = [l]"
refused_by "a lookup whose start is negative" "$lk_refused" fnv1a_std.rec fnv1a_std.o "l = $lk_a; l['start'] = -1; r['source']['lookups'] = [l]"
refused_by "a lookup whose found is a number" "$lk_refused" fnv1a_std.rec fnv1a_std.o "l = $lk_a; l['found'] = 1; r['source']['lookups'] = [l]"
refused_by "lookups of another type" "__has_embed) are not a list" fnv1a_std.rec fnv1a_std.o "r['source']['lookups'] = {}"
refused_by "lookups missing" "no member 'source.lookups'" fnv1a_std.rec fnv1a_std.o "del r['source']['lookups']"
if mutate fnv1a_std.rec nulllookups.rec 'r["source"]["lookups"] = None' \
   && "$cc" --check-ast-record=nulllookups.rec fnv1a_std.o > k4.log 2>&1 \
   && mutate fnv1a_std.rec twolookups.rec "r['source']['lookups'] = [$lk_e, $lk_a, $lk_b]" \
   && "$cc" --check-ast-record=twolookups.rec fnv1a_std.o > k4.log 2>&1; then
  pass "check: lookups null (the host preprocessor), or canonical (a __has_embed one, a found and an absent __has_include), are accepted"
else fail "check: lookups null or canonical refused ($(tail -2 k4.log))"; fi
refused_by "a code-generation setting of another type" "code-generation settings are not all present" fnv1a.rec fnv1a.o 'r["config"]["codegen"]["functionSections"] = "yes"'
refused_by "a dataSections of another type" "code-generation settings are not all present" fnv1a.rec fnv1a.o 'r["config"]["codegen"]["dataSections"] = "yes"'
refused_by "an optLevel that is not one of its spellings" "optimisation level is not one this lean-cc compiles at" fnv1a.rec fnv1a.o 'r["config"]["codegen"]["optLevel"] = "O4"'
refused_by "another profile value" "profile is not one this lean-cc compiles under" fnv1a.rec fnv1a.o 'r["config"]["profile"]["overflow"] = "wrapping"'
refused_by "a profile with no edition" "profile is not one this lean-cc compiles under" fnv1a.rec fnv1a.o 'del r["config"]["profile"]["std"]'
refused_by "a profile of an unknown edition" "profile is not one this lean-cc compiles under" fnv1a.rec fnv1a.o 'r["config"]["profile"]["std"] = "c23"'
refused_by "a profile of another edition than its dialect's (C99 for GNU17)" "another edition of C than its dialect selects" fnv1a.rec fnv1a.o 'r["config"]["profile"]["std"] = "c99"'
refused_by "a profile of another edition than its dialect's (C17 for C99)" "another edition of C than its dialect selects" fnv1a99.rec fnv1a99.o 'r["config"]["profile"]["std"] = "c17"'
# The trailing-array level (S2a): a record without it or at level 4 is
# refused, and one at a valid level that is not the object's unit
# record's is refused by name (the same assembly at both levels).
refused_by "a profile with no trailing-array level" "profile is not one this lean-cc compiles under" fnv1a.rec fnv1a.o 'del r["config"]["profile"]["flexArrays"]'
refused_by "a profile at trailing-array level 4" "profile is not one this lean-cc compiles under" fnv1a.rec fnv1a.o 'r["config"]["profile"]["flexArrays"] = 4'
refused_by "a profile at level 3 for an object at level 0" "the record's profile names trailing-array level 3 (-fstrict-flex-arrays), the object's unit record level 0" fnv1a.rec fnv1a.o 'r["config"]["profile"]["flexArrays"] = 3'
refused_by "a profile at level 0 for an object at level 3" "the record's profile names trailing-array level 0 (-fstrict-flex-arrays), the object's unit record level 3" fnv1a3.rec fnv1a3.o 'r["config"]["profile"]["flexArrays"] = 0'
# The level by value, as the other numeric members: 3.0 is level 3, and
# 4.0 no level.
if mutate fnv1a3.rec fx30.rec 'r["config"]["profile"]["flexArrays"] = 3.0' && has -F '"flexArrays":3.0}' < fx30.rec \
   && "$cc" --check-ast-record=fx30.rec fnv1a3.o > fx30.log 2>&1 && has "matches fnv1a3.o" < fx30.log; then
  pass "check: a level spelled 3.0 is level 3"
else fail "check: the level spelled 3.0 ($(tail -2 fx30.log))"; fi
refused_by "a profile at trailing-array level 4.0" "profile is not one this lean-cc compiles under" fnv1a3.rec fnv1a3.o 'r["config"]["profile"]["flexArrays"] = 4.0'
# Each provenance field the note records, changed alone.
for f in path canonical cwd noWarnings cppArgs cpath cIncludePath compDir transDate transTime; do
  case $f in noWarnings) v='True' ;; cppArgs) v='["-DX"]' ;; *) v='"/elsewhere"' ;; esac
  refused_by "a record naming another source.$f" "another source, directory, dialect" fnv1a.rec fnv1a.o "r['source']['$f'] = $v"
done
py '
r = open("fnv1a.rec").read()
open("nested.rec","w").write(r.replace("\"pinned\":", "\"pinned\":\"x\",\"pinned\":", 1))'
expect_refused "a record repeating a nested member" "repeats a member name" --check-ast-record=nested.rec fnv1a.o
# The numeric members by value: each spelled 7.0-style passes (the
# trailing-array level too, 0.0); a fractional PIE level does not.
if mutate fnv1a.rec num.rec 'pass' && py '
s = open("num.rec").read()
import json, re
r = json.loads(s)
for k, v in [("\"version\":7,", "\"version\":7.0,"), ("\"size\":%d" % r["object"]["size"], "\"size\":%d.0" % r["object"]["size"]),
             ("\"encodingVersion\":1,", "\"encodingVersion\":10e-1,"), ("\"pie\":%d," % r["source"]["pie"], "\"pie\":%d.0," % r["source"]["pie"]),
             ("\"flexArrays\":0}", "\"flexArrays\":0.0}")]:
    assert k in s, k; s = s.replace(k, v)
open("num.rec","w").write(s)' && "$cc" --check-ast-record=num.rec fnv1a.o > r.log 2>&1 && has "matches fnv1a.o" < r.log; then
  pass "check: the numeric members spelled otherwise (7.0, 10e-1) pass"
else fail "check: numeric members by value ($(tail -2 r.log))"; fi
if mutate fnv1a.rec huge.rec 'pass' && py '
s = open("huge.rec").read(); assert "\"version\":7," in s
open("huge.rec","w").write(s.replace("\"version\":7,", "\"version\":7e1000000000,", 1))'; then
  expect_refused "a version spelled with a huge exponent (not expanded)" "another version" --check-ast-record=huge.rec fnv1a.o
else fail "mismatch: the huge-exponent fixture"; fi
refused_by "a fractional PIE level in source" "another source, directory, dialect, PIE or PIC level" fnv1a.rec fnv1a.o 'r["source"]["pie"] = r["source"]["pie"] + 0.5'
refused_by "a fractional PIE level in codegen" "the record's PIE level is not 0, 1 or 2" fnv1a.rec fnv1a.o 'r["config"]["codegen"]["pie"] = r["config"]["codegen"]["pie"] + 0.5'
refused_by "PIE level 3 in codegen" "the record's PIE level is not 0, 1 or 2" fnv1a.rec fnv1a.o 'r["config"]["codegen"]["pie"] = 3'
# Each level's record, explicitly (not the host default's): both of its
# levels are the flag's, and the record checks against its object.
for lv in "-fno-pie:0" "-fpie:1" "-fPIE:2"; do
  fl=${lv%%:*}; n=${lv##*:}
  rm -f lv$n.log lv$n.chk
  if "$cc" "$fl" -c fnv1a.c -o lv$n.o -fvcc-ast-record=lv$n.rec > lv$n.log 2>&1 && [ -s lv$n.rec ] &&
     py "import json; r = json.load(open('lv$n.rec')); assert r['config']['codegen']['pie'] == $n and r['source']['pie'] == $n, (r['config']['codegen']['pie'], r['source']['pie'])" &&
     "$cc" --check-ast-record=lv$n.rec lv$n.o > lv$n.chk 2>&1 && has "matches lv$n.o" < lv$n.chk; then
    pass "check: a $fl record (both levels $n) and its object"
  else fail "check: a $fl record ($(tail -2 lv$n.log; [ -e lv$n.chk ] && tail -2 lv$n.chk))"; fi
done
# The PIC levels (CODE-MODELS.md section 10, PR 6a): a -fpic and a
# -fPIC record (PIE level 0, PIC level 1 or 2; the unit defines an
# external function, so its assembly has the pic model's aliases), each
# checked; then each field at its boundaries, the order of check 6, and
# check 7's comparisons of each field alone.
for pc in "-fpic:1" "-fPIC:2"; do
  fl=${pc%%:*} n=${pc##*:}
  rm -f pc$n.log pc$n.chk
  if "$cc" "$fl" -c fnv1a.c -o pc$n.o -fvcc-ast-record=pc$n.rec > pc$n.log 2>&1 && [ -s pc$n.rec ] &&
     py "import json; r = json.load(open('pc$n.rec')); c, s = r['config']['codegen'], r['source']; assert (c['pie'], c['pic'], s['pie'], s['pic']) == (0, $n, 0, $n), (c, s)" &&
     "$cc" "$fl" -S fnv1a.c -o pc$n.s >> pc$n.log 2>&1 && grep -qE '^\.Lv[^ ]*_a:' pc$n.s &&
     "$cc" --check-ast-record=pc$n.rec pc$n.o > pc$n.chk 2>&1 && has "matches pc$n.o" < pc$n.chk; then
    pass "check: a $fl record (PIE level 0, PIC level $n, both fields; aliases in its assembly) and its object"
  else fail "check: a $fl record ($(tail -2 pc$n.log; [ -e pc$n.chk ] && tail -2 pc$n.chk))"; fi
done
refused_by "no PIC level in codegen" "the record has no member 'config.codegen.pic'" pc2.rec pc2.o 'del r["config"]["codegen"]["pic"]'
refused_by "a fractional PIC level in codegen" "the record's PIC level is not 0, 1 or 2" pc2.rec pc2.o 'r["config"]["codegen"]["pic"] = 1.5'
refused_by "PIC level null in codegen" "the record's PIC level is not 0, 1 or 2" pc2.rec pc2.o 'r["config"]["codegen"]["pic"] = None'
refused_by "PIC level \"2\" in codegen" "the record's PIC level is not 0, 1 or 2" pc2.rec pc2.o 'r["config"]["codegen"]["pic"] = "2"'
refused_by "PIC level 3 in codegen" "the record's PIC level is not 0, 1 or 2" pc2.rec pc2.o 'r["config"]["codegen"]["pic"] = 3'
refused_by "PIC level -1 in codegen" "the record's PIC level is not 0, 1 or 2" pc2.rec pc2.o 'r["config"]["codegen"]["pic"] = -1'
refused_by "PIC level true in codegen" "the record's PIC level is not 0, 1 or 2" pc2.rec pc2.o 'r["config"]["codegen"]["pic"] = True'
refused_by "PIC level 2 with PIE level 1 in codegen" "the record's nonzero PIC level needs PIE level 0" pc2.rec pc2.o 'r["config"]["codegen"]["pie"] = 1'
# The levels are checked before the assembly digest.
refused_by "PIC level 3 and another assembly digest" "the record's PIC level is not 0, 1 or 2" pc2.rec pc2.o 'r["config"]["codegen"]["pic"] = 3; r["object"]["asmSha256"] = "0" * 64'
# Another PIC level, the same model and assembly: check 7 compares each
# field with the object's unit record, alone.
refused_by "PIC level 1 in codegen, the object's 2" "another source, directory, dialect, PIE or PIC level" pc2.rec pc2.o 'assert r["config"]["codegen"]["pic"] == 2; r["config"]["codegen"]["pic"] = 1'
refused_by "source.pic 1, the object's 2" "another source, directory, dialect, PIE or PIC level" pc2.rec pc2.o 'assert r["source"]["pic"] == 2; r["source"]["pic"] = 1'
refused_by "no source.pic" "another source, directory, dialect, PIE or PIC level" pc2.rec pc2.o 'del r["source"]["pic"]'
refused_by "source.pic \"2\"" "another source, directory, dialect, PIE or PIC level" pc2.rec pc2.o 'r["source"]["pic"] = "2"'
refused_by "a fractional source.pic" "another source, directory, dialect, PIE or PIC level" pc2.rec pc2.o 'r["source"]["pic"] = 2.5'
# The PIC levels by value: 2.0 and 20e-1 are 2.
rm -f r.log
if mutate pc2.rec pcnum.rec 'pass' && py '
s = open("pcnum.rec").read()
for k, v in [("\"pic\":2,", "\"pic\":2.0,"), ("\"pic\":2,", "\"pic\":20e-1,")]:
    assert k in s, k; s = s.replace(k, v, 1)
open("pcnum.rec","w").write(s)' && "$cc" --check-ast-record=pcnum.rec pc2.o > r.log 2>&1 && has "matches pc2.o" < r.log; then
  pass "check: the PIC levels spelled otherwise (2.0, 20e-1) pass"
elif [ -e r.log ]; then fail "check: PIC levels by value ($(tail -2 r.log))"
else fail "check: PIC levels by value: the record could not be respelled (its \"pic\":2, members not found)"; fi
# The PIE level missing from codegen: refused, not defaulted.
refused_by "no PIE level in codegen" "the record has no member 'config.codegen.pie'" lv0.rec lv0.o 'del r["config"]["codegen"]["pie"]'
# A string or Boolean level is not taken for 1.
refused_by "PIE level \"1\" in codegen" "the record's PIE level is not 0, 1 or 2" lv1.rec lv1.o 'r["config"]["codegen"]["pie"] = "1"'
refused_by "PIE level true in codegen" "the record's PIE level is not 0, 1 or 2" lv1.rec lv1.o 'r["config"]["codegen"]["pie"] = True'
# A negative or null level is not taken for 0.
refused_by "PIE level -1 in codegen" "the record's PIE level is not 0, 1 or 2" lv0.rec lv0.o 'r["config"]["codegen"]["pie"] = -1'
refused_by "PIE level null in codegen" "the record's PIE level is not 0, 1 or 2" lv0.rec lv0.o 'r["config"]["codegen"]["pie"] = None'
# The level is checked before the assembly digest.
refused_by "PIE level 3 and another assembly digest" "the record's PIE level is not 0, 1 or 2" lv0.rec lv0.o 'r["config"]["codegen"]["pie"] = 3; r["object"]["asmSha256"] = "0" * 64'
# A valid level the object's note disagrees with, and another assembly
# digest: the digest (check 6) is refused before the note (check 7).
refused_by "PIE level 2 (the object's 1) and another assembly digest" "the record's unit compiles to other assembly than the record names" lv1.rec lv1.o 'r["config"]["codegen"]["pie"] = 2; r["object"]["asmSha256"] = "0" * 64'
# A -fno-pie compile that defines __PIE__ itself: the recorded level is
# the flag's, 0, not the macro's.
printf 'int f(void) {\n#if __PIE__ == 2\n  return 77;\n#else\n  return 33;\n#endif\n}\n' > dpie.c
rm -f dpie.log dpie.chk
if "$cc" -fno-pie -D__PIE__=2 -c dpie.c -o dpie.o -fvcc-ast-record=dpie.rec > dpie.log 2>&1 && [ -s dpie.rec ] &&
   py "import json; r = json.load(open('dpie.rec')); assert r['config']['codegen']['pie'] == 0 and r['source']['pie'] == 0, (r['config']['codegen']['pie'], r['source']['pie'])" &&
   "$cc" -fno-pie -D__PIE__=2 -S dpie.c -o dpie.s >> dpie.log 2>&1 && grep -q '\$77' dpie.s && ! grep -q '\$33' dpie.s &&
   "$cc" --check-ast-record=dpie.rec dpie.o > dpie.chk 2>&1 && has "matches dpie.o" < dpie.chk; then
  pass "check: -fno-pie -D__PIE__=2 records level 0 (both fields) and checks"
else fail "check: -fno-pie -D__PIE__=2 ($(tail -2 dpie.log; [ -e dpie.chk ] && tail -2 dpie.chk))"; fi
# source.pie alone changed (to another valid level): the object's unit
# record differs.
refused_by "source.pie 2, the object's 1" "another source, directory, dialect, PIE or PIC level" lv1.rec lv1.o 'assert r["source"]["pie"] == 1; r["source"]["pie"] = 2'
# Another supported level in codegen with the same code model and
# assembly (the -fpie record above, its level 1 made 2): check 7 refuses it.
refused_by "another PIE level in codegen, the same code model" "another source, directory, dialect, PIE or PIC level" lv1.rec lv1.o 'assert r["config"]["codegen"]["pie"] == 1; r["config"]["codegen"]["pie"] = 2'
# Both of the record's levels changed: the object's unit record still differs.
refused_by "both PIE levels 2, the object's 1" "another source, directory, dialect, PIE or PIC level" lv1.rec lv1.o 'r["config"]["codegen"]["pie"] = 2; r["source"]["pie"] = 2'
refused_by "both PIE levels 0 (another code model), the object's 1" "another source, directory, dialect, PIE or PIC level" lv1.rec lv1.o 'r["config"]["codegen"]["pie"] = 0; r["source"]["pie"] = 0'
# The unit ill typed (the canonical text edited in place, its digest and
# the AST's made to match): check 4's checker refuses it.
refused_by "a unit that is not well typed" "the record's unit is not well typed" fnv1a.rec fnv1a.o '
u = json.loads(r["unit"]["document"]); f = u["functions"][0]; v = f["body"]["params"][0]["var"]
old = json.dumps(v, separators=(",",":"), ensure_ascii=False); assert r["unit"]["document"].count(old) == 1
other = next(i for i, t in enumerate(u["types"]) if i != v["type"] and t.get("kind") == "int" and t.get("k") != u["types"][v["type"]].get("k"))
d = r["unit"]["document"].replace(old, json.dumps(dict(v, type=other), separators=(",",":"), ensure_ascii=False))
for k in ("unit", "ast"): r[k]["document"] = d; r[k]["sha256"] = hashlib.sha256(d.encode()).hexdigest()'
# The elaborated AST ill typed in a helper the pruning removes: the
# pre-prune check refuses it (a parameter of a pruned function given
# another integer type, the canonical text edited in place).
refused_by "an elaborated AST ill typed in a pruned helper" "the record's AST is not well typed" bswap.rec bswap.o '
a = json.loads(r["ast"]["document"]); kept = {f["name"] for f in json.loads(r["unit"]["document"])["functions"]}
f = next(f for f in a["functions"] if f["name"] not in kept and f.get("body") and f["body"]["params"]); v = f["body"]["params"][0]["var"]
old = json.dumps(v, separators=(",",":"), ensure_ascii=False); assert r["ast"]["document"].count(old) == 1
other = next(i for i, t in enumerate(a["types"]) if i != v["type"] and t.get("kind") == "int" and t.get("k") != a["types"][v["type"]].get("k"))
d = r["ast"]["document"].replace(old, json.dumps(dict(v, type=other), separators=(",",":"), ensure_ascii=False))
r["ast"]["document"] = d; r["ast"]["sha256"] = hashlib.sha256(d.encode()).hexdigest()'
# Two unit records in one object (two units relinked with ld -r), its
# digest matching: refused.
if ld -r fnv1a.o other.o -o two.o 2> r.log && mutate fnv1a.rec two.rec 'b = open("two.o","rb").read(); r["object"]["sha256"] = hashlib.sha256(b).hexdigest(); r["object"]["size"] = len(b)'; then
  expect_refused "an object with two unit records" "carries 2 lean-cc unit records" --check-ast-record=two.rec two.o
else fail "mismatch: the two-record fixture ($(tail -2 r.log))"; fi
# The ELF header, with the object's digest made to match: another machine,
# another type.
for t in "18 3e00 b700:another machine" "16 0100 0200:another type"; do
  rm -f hdr.o hdr.rec
  py "
import json, hashlib
off, old, new = '${t%%:*}'.split()
b = bytearray(open('fnv1a.o','rb').read()); off = int(off)
assert b[off:off+len(bytes.fromhex(old))] == bytes.fromhex(old)
b[off:off+len(bytes.fromhex(new))] = bytes.fromhex(new)
open('hdr.o','wb').write(b)
r = json.load(open('fnv1a.rec')); r['object']['sha256'] = hashlib.sha256(b).hexdigest(); r['object']['size'] = len(b)
open('hdr.rec','w').write(json.dumps(r, separators=(',',':'), ensure_ascii=False) + '\n')"
  if [ -s hdr.rec ]; then
    expect_refused "an object with ${t#*:} (digest matching)" "not an ELF64 x86-64 relocatable object" --check-ast-record=hdr.rec hdr.o
  else fail "mismatch: ${t#*:}: the fixture could not be made"; fi
done
# An embedded AST with its digest right but not in canonical form.
py '
import json, hashlib
r = json.load(open("fnv1a.rec")); d = json.dumps(json.loads(r["ast"]["document"]), indent=1)
r["ast"]["document"] = d; r["ast"]["sha256"] = hashlib.sha256(d.encode()).hexdigest()
open("noncanon.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
expect_refused "an embedded AST not in canonical form (digest right)" "not the canonical encoding of its AST" \
  --check-ast-record=noncanon.rec fnv1a.o
py '
import json
r = json.load(open("fnv1a.rec")); r["ast"]["sha256"] = "0" * 64
open("astdigest.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
expect_refused "an AST digest that is not the document's" "does not have the record's AST SHA-256" \
  --check-ast-record=astdigest.rec fnv1a.o
# Repeated members: JSON readers differ on which they take.
py '
r = open("fnv1a.rec").read()
open("repeat.rec","w").write(r.replace("{\"format\":", "{\"unit\":{\"sha256\":\"0\",\"document\":\"x\"},\"format\":", 1))'
expect_refused "a record repeating a member" "repeats a member name" --check-ast-record=repeat.rec fnv1a.o
# Checks 1 and 2's format, version, repeated names and producer tool and
# input are decided before the executable is hashed: with no sha256sum
# on PATH, a c-source record failing one is refused by its own
# diagnostic (and a valid one, the control, cannot be checked).
notool() {  # NAME PATTERN REC
  if (PATH=/nonexistent "$cc" --check-ast-record="$3" fnv1a.o) > r.log 2>&1; then fail "no sha256sum: $1 accepted"
  elif has -- "$2" < r.log; then pass "no sha256sum: $1 refused by its own diagnostic"
  else fail "no sha256sum: $1 refused for another reason: $(tail -2 r.log)"; fi
}
notool "a valid c-source record (the control)" "file: sha256sum" fnv1a.rec
if mutate fnv1a.rec nt1.rec 'r["format"] = "vcc-other-record"' && [ -s nt1.rec ]; then notool "another format" "not an AST record" nt1.rec; else fail "no sha256sum: another format: the fixture could not be made"; fi
if mutate fnv1a.rec nt2.rec 'r["version"] = 1' && [ -s nt2.rec ]; then notool "another version" "another version than this lean-cc" nt2.rec; else fail "no sha256sum: another version: the fixture could not be made"; fi
if mutate fnv1a.rec nt3.rec 'r["producer"]["tool"] = "other-cc"' && [ -s nt3.rec ]; then notool "another producer tool" "another producer" nt3.rec; else fail "no sha256sum: another producer tool: the fixture could not be made"; fi
notool "a repeated member" "repeats a member name" repeat.rec
# Another AST encoding version.
py '
import json
r = json.load(open("fnv1a.rec")); r["ast"]["encodingVersion"] = 2
open("otherenc.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
expect_refused "an AST in another encoding version" "another encoding" --check-ast-record=otherenc.rec fnv1a.o
# Another AST encoding name (the version and the document kept).
py '
import json
r = json.load(open("fnv1a.rec")); r["ast"]["encoding"] = "other"
open("otherencname.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
expect_refused "an AST under another encoding name" "another encoding" --check-ast-record=otherencname.rec fnv1a.o
# A namespace on a C source unit's tag.
py '
import json
r = json.load(open("fnv1a.rec")); r["config"]["unitTag"]["namespace"] = "Foo"
open("ns.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
expect_refused "a C source unit tag with a namespace" "namespace and root must be null" --check-ast-record=ns.rec fnv1a.o
refused_by "a C source unit tag with a root" "namespace and root must be null" fnv1a.rec fnv1a.o 'r["config"]["unitTag"]["root"] = "src"'
# The tag rederived from the source path: the canonical path changed
# alike in the record and in the object's note (the object's digest and
# size refreshed, the tag and the assembly's hashes kept), so every
# comparison of note and record agrees, and only the rederivation
# refuses it.
if objcopy --dump-section .note.vcc.unit=tg.n fnv1a.o tg.dump > /dev/null 2>&1 && cp fnv1a.o tg.o && py '
import json, hashlib, subprocess
r = json.load(open("fnv1a.rec")); c = r["source"]["canonical"]; c2 = c[:-len("fnv1a.c")] + "fnv1z.c"
n = open("tg.n", "rb").read(); assert n.count(c.encode()) == 1
open("tg.n", "wb").write(n.replace(c.encode(), c2.encode()))
subprocess.run(["objcopy", "--update-section", ".note.vcc.unit=tg.n", "tg.o"], check=True)
b = open("tg.o", "rb").read()
r["source"]["canonical"] = c2; r["config"]["unitTag"]["path"] = c2
r["object"]["sha256"] = hashlib.sha256(b).hexdigest(); r["object"]["size"] = len(b)
open("tg.rec", "w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'; then
  expect_refused "a C source unit tag that is not its (consistently changed) source path's" "not the one lean-cc derives from its source path" --check-ast-record=tg.rec tg.o
else fail "check: rederived tag: the fixture could not be made"; fi
# The profile's members in another order: the same profile.
py '
import json
r = json.load(open("fnv1a.rec")); r["config"]["profile"] = dict(reversed(list(r["config"]["profile"].items())))
open("reorder.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
"$cc" --check-ast-record=reorder.rec fnv1a.o > r.log 2>&1 && has "matches fnv1a.o" < r.log \
  && pass "check: the profile's members in another order" || fail "check: reordered profile ($(tail -2 r.log))"
# An informational code-generation setting missing.
py '
import json
r = json.load(open("fnv1a.rec")); del r["config"]["codegen"]["functionSections"]
open("nocg.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
expect_refused "a record missing a code-generation setting" "code-generation settings are not all present" \
  --check-ast-record=nocg.rec fnv1a.o
# The visibility missing, or another than the replay compiles under: it
# is a theorem input (Opts.hiddenDefault, #245).
py '
import json
r = json.load(open("fnv1a.rec")); del r["config"]["codegen"]["visibility"]
open("novis.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")
r = json.load(open("fnv1a.rec")); r["config"]["codegen"]["visibility"] = "hidden"
open("hidvis.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
expect_refused "a record missing its visibility" "no member 'config.codegen.visibility'" \
  --check-ast-record=novis.rec fnv1a.o
expect_refused "a record claiming a hidden compile of a default one" "compiles to other assembly" \
  --check-ast-record=hidvis.rec fnv1a.o
# A hidden compile: recorded as such, other assembly than the default
# one, and replayed under -fvisibility=hidden (#245).
if "$cc" -fvisibility=hidden -c fnv1a.c -o fnvh.o -fvcc-ast-record=fnvh.rec > ch.log 2>&1 \
   && py '
import json
a = json.load(open("fnv1a.rec")); h = json.load(open("fnvh.rec"))
assert h["config"]["codegen"]["visibility"] == "hidden" and a["config"]["codegen"]["visibility"] == "default"
assert h["object"]["asmSha256"] != a["object"]["asmSha256"]' \
   && "$cc" --check-ast-record=fnvh.rec fnvh.o > r.log 2>&1 && has "matches fnvh.o" < r.log; then
  pass "check: a -fvisibility=hidden record is replayed under it"
else fail "check: the hidden record ($(tail -2 ch.log r.log))"; fi
# A unit whose definitions all have an explicit visibility compiles to
# the same assembly either way: the note's visibility is compared.
cat > expdef.c <<'C'
__attribute__((visibility("default"))) unsigned expdef(unsigned x) { return x + 1u; }
C
if "$cc" -c expdef.c -o expdef.o -fvcc-ast-record=expdef.rec > ce.log 2>&1; then
  mutate expdef.rec expdefh.rec 'r["config"]["codegen"]["visibility"] = "hidden"'
  expect_refused "a record whose visibility is not its note's" "PIE or PIC level, visibility, stack-clash setting, debug setting, compilation directory, preprocessing or date and time of translation than the record" \
    --check-ast-record=expdefh.rec expdef.o
else fail "record: expdef.c ($(tail -2 ce.log))"; fi
# A record whose unit is another unit's, with every digest made consistent:
# the replayed compilation is not the object's.
py '
import json, hashlib
r = json.load(open("fnv1a.rec")); o = json.load(open("other.rec"))
r["unit"] = o["unit"]; r["ast"] = o["ast"]
open("swapped.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
expect_refused "a record naming another unit (digests consistent)" "compiles to other assembly" \
  --check-ast-record=swapped.rec fnv1a.o
# A unit document whose digest is not the record's.
py '
import json
r = json.load(open("fnv1a.rec")); r["unit"]["sha256"] = "0" * 64
open("baddigest.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
expect_refused "a unit digest that is not the document's" "does not have the record's unit SHA-256" \
  --check-ast-record=baddigest.rec fnv1a.o
# Another lean-cc, as the record says.
py '
import json
r = json.load(open("fnv1a.rec")); r["producer"]["executableSha256"] = "0" * 64
open("otherexe.rec","w").write(json.dumps(r, separators=(",",":"), ensure_ascii=False) + "\n")'
expect_refused "a record of another lean-cc" "producer values" \
  --check-ast-record=otherexe.rec fnv1a.o
# A stale record: the source edited in place and the object rebuilt at
# the same path without the record.
cp fnv1a.c stale.c
"$cc" -c stale.c -o stale.o -fvcc-ast-record=stale.rec > c5.log 2>&1 && cp stale.o stale.o.1
sed -i 's/0xff/0x7f/' stale.c
if "$cc" -c stale.c -o stale.o >> c5.log 2>&1 \
   && "$cc" --check-ast-record=stale.rec stale.o.1 > /dev/null 2>&1 && ! cmp -s stale.o stale.o.1; then
  expect_refused "a stale record" "the object is not the one the record names" \
    --check-ast-record=stale.rec stale.o
else fail "mismatch: the stale-record fixture ($(tail -2 c5.log))"; fi
expect_refused "a file that is not a record" "not JSON" --check-ast-record=fnv1a.c fnv1a.o
expect_refused "another format version" "another version" \
  --check-ast-record=<(sed 's/"version":7,/"version":8,/' fnv1a.rec) fnv1a.o
expect_refused "the format version before the trailing-array level" "another version" \
  --check-ast-record=<(sed 's/"version":7,/"version":6,/' fnv1a.rec) fnv1a.o
expect_refused "the format version before the debug prefix maps" "another version" \
  --check-ast-record=<(sed 's/"version":7,/"version":5,/' fnv1a.rec) fnv1a.o
expect_refused "the format version before the debug settings" "another version" \
  --check-ast-record=<(sed 's/"version":7,/"version":4,/' fnv1a.rec) fnv1a.o
expect_refused "the format version before the level in the identity" "another version" \
  --check-ast-record=<(sed 's/"version":7,/"version":3,/' fnv1a.rec) fnv1a.o
expect_refused "the format version before the visibility" "another version" \
  --check-ast-record=<(sed 's/"version":7,/"version":2,/' fnv1a.rec) fnv1a.o
expect_refused "the format version before the edition" "another version" \
  --check-ast-record=<(sed 's/"version":7,/"version":1,/' fnv1a.rec) fnv1a.o

# --- Invocations the record does not support are refused before anything
# is written.
refused_inv() {  # NAME PATTERN ARGS...
  local name=$1 pat=$2; shift 2
  local outs="inv.rec inv.o inv.d inv.s inv.out inv.o.d fnv1a.o fnv1a.o.d fnv1a.d fnv1a.i fnv1a.s a.out" f made=""
  mv fnv1a.o fnv1a.o.keep
  rm -f $outs
  "$cc" "$@" > r.log 2>&1; local rc=$?
  for f in $outs; do [ -e "$f" ] && made="$made $f"; done
  rm -f fnv1a.o; mv fnv1a.o.keep fnv1a.o
  if [ $rc -eq 0 ]; then fail "invocation: $name accepted"
  elif has -- "$pat" < r.log && [ -z "$made" ]; then
    pass "invocation: $name refused, nothing written"
  else fail "invocation: $name: $(tail -2 r.log)"; fi
}
refused_inv "-S" "only with -c" -S fnv1a.c -o inv.s -fvcc-ast-record=inv.rec
refused_inv "a link" "only with -c" fnv1a.c -o inv.out -fvcc-ast-record=inv.rec
refused_inv "two inputs" "exactly one input" -c fnv1a.c other.c -fvcc-ast-record=inv.rec
refused_inv "no -o" "must be named with -o" -c fnv1a.c -fvcc-ast-record=inv.rec
refused_inv "-###" "-###" -### -c fnv1a.c -o inv.o -fvcc-ast-record=inv.rec
refused_inv "-MD" "dependency output" -c fnv1a.c -o inv.o -MD -fvcc-ast-record=inv.rec
refused_inv "-save-temps" "-save-temps" -c fnv1a.c -o inv.o -save-temps -fvcc-ast-record=inv.rec
refused_inv "an empty name" "needs a file name" -c fnv1a.c -o inv.o -fvcc-ast-record=
refused_inv "the name -" "needs a file name" -c fnv1a.c -o inv.o -fvcc-ast-record=-
refused_inv "-fsyntax-only" "-fsyntax-only" -fsyntax-only -c fnv1a.c -o inv.o -fvcc-ast-record=inv.rec
refused_inv "a query" "query" -print-search-dirs -c fnv1a.c -o inv.o -fvcc-ast-record=inv.rec
refused_inv "--time-report" "--time-report" -c fnv1a.c -o inv.o --time-report=inv.d -fvcc-ast-record=inv.rec
refused_inv "-o -" "must be named with -o" -c fnv1a.c -o - -fvcc-ast-record=inv.rec
refused_inv "an empty -o" "must be named with -o" -c fnv1a.c -o '' -fvcc-ast-record=inv.rec
refused_inv "-H" "preprocessor output options" -c fnv1a.c -o inv.o -H -fvcc-ast-record=inv.rec
printf '\t.text\n' > inv.asm.s
refused_inv "an assembly input" "a C file" -c inv.asm.s -o inv.o -fvcc-ast-record=inv.rec
refused_inv "the object to a device" "not a regular file" -c fnv1a.c -o /dev/null -fvcc-ast-record=inv.rec
rm -f inv.o
if "$cc" -c fnv1a.c -o inv.o -fvcc-ast-record=/dev/null > r.log 2>&1; then fail "invocation: the record to a device accepted"
elif has -- "not a regular file" < r.log && [ ! -e inv.o ]; then pass "invocation: the record to a device refused, no object written"
else fail "invocation: the record to a device: $(tail -2 r.log)"; fi
# Aliasing a file the build reads or writes: refused, the file intact.
cp fnv1a.c alias.c
alias_refused() {  # NAME FILE ARGS...
  local name=$1 f=$2; shift 2
  local obj="" prev="" a
  for a in "$@"; do [ "$prev" = -o ] && obj=$a; prev=$a; done
  cp "$f" "$f.keep"; rm -f "$obj"
  if "$cc" "$@" > r.log 2>&1; then fail "alias: $name accepted"
  elif cmp -s "$f" "$f.keep" && [ ! -e "$obj" ]; then pass "alias: $name refused, intact, no object written"
  else fail "alias: $name changed the file or wrote $obj"; fi
}
alias_refused "the record over the source" alias.c -c alias.c -o alias.o -fvcc-ast-record=alias.c
echo '#define UNUSED 1' > hdr.h
alias_refused "the record over an included header" hdr.h -c fnv1a.c -include hdr.h -o hdr.o -fvcc-ast-record=hdr.h
# Symbolic links at either destination: refused, their targets unchanged.
echo 'target' > target.txt
ln -sf target.txt link.rec; ln -sf target.txt link.o; rm -f lk.o lk.rec
if "$cc" -c fnv1a.c -o lk.o -fvcc-ast-record=link.rec > r.log 2>&1; then fail "alias: the record to a symbolic link accepted"
elif [ "$(cat target.txt)" = target ] && [ -L link.rec ] && [ ! -e lk.o ] && has "not a regular file" < r.log; then pass "alias: the record to a symbolic link refused, its target intact, no object written"
else fail "alias: the record to a symbolic link: $(tail -2 r.log)"; fi
if "$cc" -c fnv1a.c -o link.o -fvcc-ast-record=lk.rec > r.log 2>&1; then fail "alias: the object to a symbolic link accepted"
elif [ "$(cat target.txt)" = target ] && [ -L link.o ] && [ ! -e lk.rec ] && has "not a regular file" < r.log; then pass "alias: the object to a symbolic link refused, its target intact"
else fail "alias: the object to a symbolic link: $(tail -2 r.log)"; fi
# --- Publication: a replaced record's mode, and failures after the object
# is written.
# A replaced record is a new file, with a new file's mode (as GNU ld's
# output), and no private directory is left.
# Its mode is compared with that of an ordinary file made in the same
# directory under the same umask (so a default ACL there counts for both);
# the old record has another mode.
mkdir -p noacl; chmod 700 noacl
rm -f noacl/ref; (umask 077; : > noacl/ref); want=$(stat -c %a noacl/ref)
old=644; [ "$want" = 644 ] && old=400
cp fnv1a.rec noacl/perm.rec; chmod "$old" noacl/perm.rec
if (umask 077; "$cc" -c fnv1a.c -o perm.o -fvcc-ast-record=noacl/perm.rec) > r.log 2>&1 && [ "$(stat -c %a noacl/perm.rec)" = "$want" ] \
   && "$cc" --check-ast-record=noacl/perm.rec perm.o > /dev/null 2>&1 && ! ls -d noacl/.lean-cc-* > /dev/null 2>&1; then
  pass "record: a replaced record has a new file's mode (umask 077: $want, as a new file there), no private directory left"
else fail "record: mode $(stat -c %a noacl/perm.rec) ($(tail -2 r.log))"; fi
# An injected synchronisation failure (a `sync` on PATH that fails): the
# record is refused and the old one kept.
mkdir -p failsync; printf '#!/bin/sh\necho "sync: Disk quota exceeded" >&2\nexit 1\n' > failsync/sync; chmod +x failsync/sync
cp fnv1a.rec fs.rec; cp fs.rec fs.keep
if PATH=$PWD/failsync:$PATH "$cc" -c fnv1a.c -o fs.o -fvcc-ast-record=fs.rec > r.log 2>&1; then fail "record: a failing synchronisation accepted"
elif cmp -s fs.rec fs.keep && has "the record cannot be written: sync: Disk quota exceeded" < r.log && ! ls -d .lean-cc-* > /dev/null 2>&1; then
  pass "record: a write error at synchronisation refuses, the old record kept, nothing left"
else fail "record: failing synchronisation: $(tail -2 r.log)"; fi
# A synchronisation that succeeds after the staged file was changed (a
# `sync` on PATH that appends to it): the read-back refuses, the old record
# kept, the object written, nothing left.
mkdir -p badsync; printf '#!/bin/sh\n[ "$1" = -- ] && shift; printf x >> "$1"; exit 0\n' > badsync/sync; chmod +x badsync/sync
cp fnv1a.rec bs.rec; printf ' ' >> bs.rec; cp bs.rec bs.keep; rm -f bs.o
if PATH=$PWD/badsync:$PATH "$cc" -c fnv1a.c -o bs.o -fvcc-ast-record=bs.rec > r.log 2>&1; then fail "record: a changed staged file accepted"
elif cmp -s bs.rec bs.keep && [ -s bs.o ] && has "it reads back otherwise" < r.log && ! ls -d .lean-cc-* > /dev/null 2>&1; then
  pass "record: a staged file that reads back otherwise refuses, the old record kept, the object written, nothing left"
else fail "record: read-back: $(tail -2 r.log)"; fi
# A record that cannot be written in full (a file size limit below its
# size, above the assembly's): the compile fails, the old record intact.
cp fnv1a.rec lim.rec
lim=$(( ($(stat -c %s fnv1a.rec) - 1) / 1024 ))
if (trap '' XFSZ; ulimit -f "$lim"; "$cc" -c fnv1a.c -o lim.o -fvcc-ast-record=lim.rec) > r.log 2>&1; then
  fail "record: a short write accepted"
elif cmp -s lim.rec fnv1a.rec && has -- "lim.rec: the record cannot be written" < r.log && ! ls -d .lean-cc-* > /dev/null 2>&1 \
     && "$cc" --check-ast-record=fnv1a.rec lim.o > /dev/null 2>&1; then
  pass "record: a short write fails, the old record intact, no staging file left, the new object written"
else fail "record: short write: $(tail -2 r.log)"; fi
# Only the record left from an earlier compile: the host's dependency
# scan, which the record does not need, is no condition of the rebuild
# (GCC takes a branch the frontend does not, and fails in it).
cat > gnuc.c <<'C'
#if __GNUC__ > 4
#include "no-such-header.h"
#endif
int gnuc(void) { return 1; }
C
rm -f gnuc.o gnuc.rec
if "$cc" -c gnuc.c -o gnuc.o -fvcc-ast-record=gnuc.rec > r.log 2>&1 && rm -f gnuc.o \
   && "$cc" -c gnuc.c -o gnuc.o -fvcc-ast-record=gnuc.rec > r2.log 2>&1 \
   && "$cc" --check-ast-record=gnuc.rec gnuc.o > /dev/null 2>&1; then
  pass "record: a rebuild with only the record left needs no host dependency scan"
else fail "record: rebuild with the record left ($(tail -2 r.log r2.log))"; fi
# A record into a directory others can change: written, as a checked
# link's output is (no check of the directory for other users, #324),
# nothing else left there.
mkdir -p gw; chmod 775 gw
rm -f gw.o
if "$cc" -c fnv1a.c -o gw.o -fvcc-ast-record=gw/x.rec > r.log 2>&1 && [ "$(ls -A gw)" = x.rec ] \
   && "$cc" --check-ast-record=gw/x.rec gw.o > /dev/null 2>&1; then
  pass "record: into a group-writable directory written and checks, nothing else left there"
else fail "record: group-writable directory: $(tail -2 r.log); $(ls -A gw)"; fi
# A directory's default access control list is the published record's.
# (The ACL tools run without POSIXLY_CORRECT, under which getfacl takes no -c.)
if command -v setfacl > /dev/null && mkdir -p acl && chmod 700 acl && env -u POSIXLY_CORRECT setfacl -d -m u:65534:r acl 2> /dev/null; then
  if "$cc" -c fnv1a.c -o acl.o -fvcc-ast-record=acl/x.rec > r.log 2>&1 && env -u POSIXLY_CORRECT getfacl -cne acl/x.rec 2> /dev/null | has -E "^user:65534:r--[[:space:]]+#effective:r"; then
    pass "record: the directory's default ACL is the published record's"
  else fail "record: default ACL ($(env -u POSIXLY_CORRECT getfacl -c acl/x.rec 2>&1 | tr '\n' ' '); $(tail -2 r.log))"; fi
else skip "record: default ACL (no setfacl, or ACLs unsupported here)"; fi
echo 'not a record' > notes.txt
alias_refused "the record over a file that is not a record" notes.txt -c fnv1a.c -o notes.o -fvcc-ast-record=notes.txt
rm -f fresh.o
mkdir -p sub
if "$cc" -c fnv1a.c -o fresh.o -fvcc-ast-record=sub/../fresh.o > r.log 2>&1; then fail "alias: the record and the object at one absent path, spelled otherwise, accepted"
elif [ ! -e fresh.o ] && has "the record and the object (-o) name one file" < r.log; then pass "alias: the record and the object at one absent path, spelled otherwise, refused, nothing written"
else fail "alias: the record and the object spelled otherwise: $(tail -2 r.log)"; fi
if "$cc" -c fnv1a.c -o fresh.o -fvcc-ast-record=fresh.o > r.log 2>&1; then fail "alias: the record and the object at one absent path accepted"
elif [ ! -e fresh.o ] && has "the record and the object (-o) name one file" < r.log; then pass "alias: the record and the object at one absent path refused, nothing written"
else fail "alias: the record and the object at one absent path wrote it"; fi
# Through a symbolic link to a directory: the same file, refused.
mkdir -p actual; ln -sfn actual alias; rm -f actual/fresh.o
if "$cc" -c fnv1a.c -o actual/fresh.o -fvcc-ast-record=alias/fresh.o > r.log 2>&1; then fail "alias: the record through a symbolic link to the object's directory accepted"
elif [ ! -e actual/fresh.o ] && has "the record and the object (-o) name one file" < r.log; then pass "alias: the record through a symbolic link to the object's directory refused, nothing written"
else fail "alias: the record through a symbolic link: $(tail -2 r.log)"; fi
#   Distinct leaves through the same symbolic link: written, and it checks
#   (#378's seventeenth review).
rm -f actual/fresh.o actual/fresh.rec
if "$cc" -c fnv1a.c -o actual/fresh.o -fvcc-ast-record=alias/fresh.rec > r.log 2>&1 \
   && "$cc" --check-ast-record=actual/fresh.rec actual/fresh.o > c.log 2>&1; then
  pass "alias: a record through a symbolic link to the object's directory, another leaf, is written and checks"
else fail "alias: a record through a symbolic link, another leaf: $(tail -2 r.log; tail -2 c.log)"; fi
# Through /proc/self/cwd, this process's directory: the same file,
# refused, nothing written (#378's ninth review).
if [ -d /proc/self/cwd ]; then
  rm -f fresh.o
  if "$cc" -c fnv1a.c -o fresh.o -fvcc-ast-record=/proc/self/cwd/fresh.o > r.log 2>&1; then fail "alias: the record as /proc/self/cwd/OBJ accepted"
  elif [ ! -e fresh.o ] && has "the record and the object (-o) name one file" < r.log; then pass "alias: the record as /proc/self/cwd/OBJ refused, nothing written"
  else fail "alias: the record as /proc/self/cwd/OBJ: $(tail -2 r.log)"; fi
else skip "alias: /proc/self/cwd (no procfs)"; fi
# A name that cannot be written now (a trailing /, a regular file as a
# directory, also after a missing one; an existing directory), given as
# the record or as the object, is refused with a diagnostic naming it,
# not as naming the object (#378's seventh to ninth reviews).
mkdir -p dd; long=$(printf 'x%.0s' $(seq 256))
for t in "fresh.o|fresh.o/|-fvcc-ast-record=fresh.o/: the name names no file" \
         "fresh.o/|fresh.o|can't create fresh.o/" \
         "fresh.o|notes.txt/../fresh.o|the directory notes.txt/.. cannot be resolved" \
         "fresh.o|missing/../notes.txt/../fresh.o|the directory missing/../notes.txt/.. cannot be resolved" \
         "missing/../notes.txt/../fresh.o|fresh.o|can't create missing/../notes.txt/../fresh.o" \
         "dd|./dd|'dd' exists and is not a regular file" "$long|$long|can't create $long"; do
  IFS='|' read -r o rec want <<< "$t"; rm -f fresh.o
  "$cc" -c fnv1a.c -o "$o" -fvcc-ast-record="$rec" > r.log 2>&1; rc=$?
  if [ "$rc" -eq 0 ]; then fail "record: -o ${o:0:40} -fvcc-ast-record=${rec:0:40} accepted"
  elif has "name one file" < r.log; then fail "record: -o ${o:0:40} -fvcc-ast-record=${rec:0:40} reported as one file: $(tail -1 r.log)"
  elif has -F -- "$want" < r.log && { [ ! -f fresh.o ] || ! has -F '"format":"vcc-ast-record"' < fresh.o; }; then
    pass "record: -o ${o:0:40} -fvcc-ast-record=${rec:0:40} refused (exit $rc) by its own diagnostic, not as naming one file"
  else fail "record: -o ${o:0:40} -fvcc-ast-record=${rec:0:40}: exit $rc, $(tail -2 r.log | cut -c1-200)"; fi
done
cp fnv1a.o same.o; cp same.o same.o.keep
if "$cc" -c fnv1a.c -o same.o -fvcc-ast-record=same.o > r.log 2>&1; then fail "alias: the record over the object accepted"
elif cmp -s same.o same.o.keep; then pass "alias: the record over the object refused, the object intact"
else fail "alias: the record over the object changed it"; fi
# An existing genuine record named as both: the record prefix rule would
# pass it, so the refusal is the comparison's, the bytes intact (#378's
# eleventh review).
cp fnv1a.rec both.rec; cp both.rec both.keep
if "$cc" -c fnv1a.c -o both.rec -fvcc-ast-record=both.rec > r.log 2>&1; then fail "alias: an existing record named as the object and the record accepted"
elif cmp -s both.rec both.keep && has "the record and the object (-o) name one file" < r.log; then pass "alias: an existing record named as the object and the record refused as one file, intact"
else fail "alias: an existing record as both: $(tail -2 r.log)"; fi
# A genuine earlier record that the unit #embeds, as the destination:
# refused, its bytes intact.
cp fnv1a.rec earlier.rec; cp earlier.rec earlier.keep; rm -f emb.o
printf 'unsigned char data[] = {\n#embed "earlier.rec"\n};\nint emb(void) { return data[0]; }\n' > emb.c
if "$cc" -c emb.c -o emb.o -fvcc-ast-record=earlier.rec > r.log 2>&1; then fail "alias: the record over a file the unit #embeds accepted"
elif cmp -s earlier.rec earlier.keep && has "the compile read this file" < r.log; then pass "alias: the record over a file the unit #embeds refused, intact"
else fail "alias: #embed of the record: $(tail -2 r.log)"; fi
# The same read through /dev/stdin, a hard link of the destination on
# standard input: refused, intact.
cp fnv1a.rec in.rec; ln -f in.rec in2.rec; cp in.rec in.keep; rm -f stdin.o
printf 'unsigned char d2[] = {\n#embed "/dev/stdin"\n};\nint sti(void) { return d2[0]; }\n' > stdin.c
if "$cc" -c stdin.c -o stdin.o -fvcc-ast-record=in.rec < in2.rec > r.log 2>&1; then fail "alias: the record over a file read through /dev/stdin accepted"
elif cmp -s in.rec in.keep && has "the compile read this file" < r.log; then pass "alias: the record over a file read through /dev/stdin refused, intact"
else fail "alias: /dev/stdin: $(tail -2 r.log)"; fi
# The directory the frontend writes its own headers into: a record there is
# refused before the compile, and an ordinary directory beside it is not.
mkdir -p xdg; rm -f xh.o
XDG_CACHE_HOME=$PWD/xdg "$cc" -c fnv1a.c -o xh.o > r.log 2>&1
hd=$(dirname "$(find xdg -name '*.h' | head -1)")
if [ -d "$hd" ] && ! XDG_CACHE_HOME=$PWD/xdg "$cc" -c fnv1a.c -o xh.o -fvcc-ast-record="$hd/x.rec" > r.log 2>&1 \
   && [ ! -e "$hd/x.rec" ] && has "the frontend writes its own headers into" < r.log \
   && XDG_CACHE_HOME=$PWD/xdg "$cc" -c fnv1a.c -o xh.o -fvcc-ast-record=xdg/x.rec > /dev/null 2>&1; then
  pass "record: refused in the frontend's header directory, accepted beside it"
else fail "record: the frontend's header directory: $(tail -2 r.log)"; fi
# The same with a fresh cache, spelled absolutely in the environment (with a
# trailing slash) and relatively in the option: refused before the compile, no object written.
rm -rf xdg2 xh2.o; hn=$(basename "$hd")
if ! XDG_CACHE_HOME=$PWD/xdg2/ "$cc" -c fnv1a.c -o xh2.o -fvcc-ast-record="xdg2/cfrontend/$hn/stddef.h" > r.log 2>&1 \
   && [ ! -e xh2.o ] && [ ! -e xdg2 ] && has "the frontend writes its own headers into" < r.log; then
  pass "record: refused in a header directory not yet made, before the compile"
else fail "record: a fresh header directory: $(tail -2 r.log)"; fi
# The cache spelled through a directory not yet made and `..`, with an
# earlier record at a header's name there: refused before the compile,
# the record's bytes intact.
rm -rf xdg4; mkdir -p "xdg4/cfrontend/$hn"; cp fnv1a.rec "xdg4/cfrontend/$hn/stddef.h"; cp fnv1a.rec x4.keep; rm -f x4.o
if ! XDG_CACHE_HOME=$PWD/xdg4/missing/.. "$cc" -c fnv1a.c -o x4.o -fvcc-ast-record="xdg4/cfrontend/$hn/stddef.h" > r.log 2>&1 \
   && [ ! -e x4.o ] && [ ! -e xdg4/missing ] && cmp -s "xdg4/cfrontend/$hn/stddef.h" x4.keep && has "the frontend writes its own headers into" < r.log; then
  pass "record: a cache spelled with missing/.. refused before the compile, the record intact"
else fail "record: a cache spelled with missing/..: $(tail -2 r.log)"; fi
# Long header paths under a small argument limit (a 512 KiB stack gives
# 128 KiB): the file identities are taken in batches small enough.
rm -rf long; d=long
for k in 1 2 3; do d=$d/$(printf 'd%.0s' $(seq 1 240)); done; mkdir -p "$d"; : > long.c
for i in $(seq 1 200); do printf 'int l%d(void);\n' "$i" > "$d/h$i.h"; printf '#include "%s/h%d.h"\n' "$d" "$i" >> long.c; done
printf 'int lng(void) { return 1; }\n' >> long.c
if "$cc" -c long.c -o long.o -fvcc-ast-record=long.rec > r.log 2>&1 \
   && (ulimit -s 512; "$cc" -c long.c -o long.o -fvcc-ast-record=long.rec) > r.log 2>&1 \
   && "$cc" --check-ast-record=long.rec long.o > /dev/null 2>&1; then
  pass "record: 200 long header paths, rebuilt over the record under a small argument limit"
else fail "record: long header paths: $(tail -2 r.log)"; fi
# A unit of 300 headers: rebuilding over its earlier record replaces it.
rm -rf many; mkdir many; : > many.c
for i in $(seq 1 300); do printf 'int h%d(void);\n' "$i" > "many/h$i.h"; printf '#include "many/h%d.h"\n' "$i" >> many.c; done
printf 'int many(void) { return 1; }\n' >> many.c
if "$cc" -c many.c -o many.o -fvcc-ast-record=many.rec > r.log 2>&1 \
   && "$cc" -c many.c -o many.o -fvcc-ast-record=many.rec > r.log 2>&1 \
   && "$cc" --check-ast-record=many.rec many.o > /dev/null 2>&1; then
  pass "record: a unit of 300 headers rebuilt over its earlier record"
else fail "record: 300 headers: $(tail -2 r.log)"; fi
# A unit that embeds standard input from a pipe: rebuilt over its earlier
# record (a pipe is no file the record could be).
printf 'unsigned char d3[] = {\n#embed "/dev/stdin"\n};\nint pip(void) { return d3[0]; }\n' > pipe.c
# (The second compile is over both earlier outputs: the driver runs no
# host dependency pass, which a gcc before 15, having no #embed, would
# fail.)
rm -f pipe.o pipe.rec
if printf 'x' | "$cc" -c pipe.c -o pipe.o -fvcc-ast-record=pipe.rec > r.log 2>&1 \
   && printf 'x' | "$cc" -c pipe.c -o pipe.o -fvcc-ast-record=pipe.rec > r.log 2>&1 \
   && "$cc" --check-ast-record=pipe.rec pipe.o > /dev/null 2>&1; then
  pass "record: a unit embedding piped standard input rebuilt over its earlier record"
else fail "record: piped standard input: $(tail -2 r.log)"; fi
# Only a file the compile read counts: a record probed by __has_include
# but not read is replaced as usual. The record lists the lookups
# (source.lookups, #1482), the found one (the record itself) and the
# absent ones (an angled name, by __has_include_next too), each once
# (probed.rec is tested twice), sorted, and not as reads.
cp fnv1a.rec probed.rec; rm -f probed.o probed-absent.h
printf '#if __has_include("probed.rec")\nint probed(void) { return 1; }\n#endif\n#if __has_include("probed.rec") && !__has_include(<probed-absent.h>) && !__has_include_next(<probed-absent.h>)\nint probed2(void) { return 2; }\n#endif\n' > probed.c
if "$cc" -c probed.c -o probed.o -fvcc-ast-record=probed.rec > r.log 2>&1 \
   && "$cc" --check-ast-record=probed.rec probed.o > /dev/null 2>&1 \
   && py '
import json
r = json.load(open("probed.rec"))
ls = r["source"]["lookups"]
keys = ["op", "name", "quoted", "dir", "start", "found"]
assert all(list(l) == keys for l in ls), ls
assert [json.dumps(l, separators=(",", ":")) for l in ls] == sorted({json.dumps(l, separators=(",", ":")) for l in ls}), ls
found = [l for l in ls if l["found"] is not None]
assert [(l["op"], l["name"], l["quoted"], l["dir"], l["found"]) for l in found] == [("__has_include", "probed.rec", True, "", "probed.rec")], ls
absent = sorted((l["op"], l["name"], l["quoted"], l["dir"]) for l in ls if l["found"] is None)
assert absent == [("__has_include", "probed-absent.h", False, None), ("__has_include_next", "probed-absent.h", False, None)], ls
assert not any(f.endswith(("probed.rec", "probed-absent.h")) for f in r["source"]["reads"]), r["source"]["reads"]
'; then
  pass "alias: a record only probed by __has_include is replaced; source.lookups lists the found lookup and the absent ones, each once, sorted"
else fail "alias: a probed record: $(tail -2 r.log)"; fi
# __has_embed's lookups are listed too (#1482): a resource found and read
# (supported parameters: also in source.reads), one absent, and one found
# with a parameter the preprocessor does not support (answered 0, not
# read: a record there, probed only so, is replaced as usual).
cp fnv1a.rec embedu.rec; printf 'xy' > embedf.bin; rm -f embeds.o embed-absent.bin
printf '#if __has_embed("embedf.bin")\nint ef(void) { return 1; }\n#endif\n#if !__has_embed("embed-absent.bin")\nint ea(void) { return 2; }\n#endif\n#if !__has_embed("embedu.rec" vendor::unsupported(1))\nint eu(void) { return 3; }\n#endif\n' > embeds.c
if "$cc" -std=gnu17 -c embeds.c -o embeds.o -fvcc-ast-record=embedu.rec > r.log 2>&1 \
   && "$cc" --check-ast-record=embedu.rec embeds.o > /dev/null 2>&1 \
   && py '
import json
r = json.load(open("embedu.rec"))
ls = r["source"]["lookups"]
assert all(list(l) == ["op", "name", "quoted", "dir", "start", "found"] for l in ls), ls
assert [json.dumps(l, separators=(",", ":")) for l in ls] == sorted({json.dumps(l, separators=(",", ":")) for l in ls}), ls
got = [(l["op"], l["name"], l["quoted"], l["dir"], l["start"], l["found"]) for l in ls]
assert got == [("__has_embed", "embed-absent.bin", True, "", 0, None), ("__has_embed", "embedf.bin", True, "", 0, "embedf.bin"),
               ("__has_embed", "embedu.rec", True, "", 0, "embedu.rec")], got
rs = r["source"]["reads"]
assert any(f.endswith("embedf.bin") for f in rs) and not any(f.endswith(("embedu.rec", "embed-absent.bin")) for f in rs), rs
'; then
  pass "record: source.lookups lists __has_embed lookups (a resource found and read, one absent, one found with an unsupported parameter and not read, whose record is replaced)"
else fail "record: __has_embed lookups: $(tail -2 r.log)"; fi
# Which conditions report a lookup (#1482): an #elif after an untaken
# #if is evaluated (its lookup listed); an #elif after a taken arm, and
# any condition inside a skipped outer group, are not (their sentinels
# absent). A __has_include_next in a header found through the first of
# two -I directories goes on from the next entry (start 1) and finds the
# second's copy. A lookup of a header already read (served from the
# frontend's contents cache) is listed, the header read once.
rm -rf lkd1 lkd2; mkdir -p lkd1 lkd2; rm -f lkc.o lkc.rec
printf '#if __has_include_next(<lknext.h>)\nint lk_next(void) { return 1; }\n#endif\n' > lkd1/lknext.h
printf '/* the second copy */\n' > lkd2/lknext.h
printf 'int lk_cached;\n' > lkcached.h
printf '#include <lknext.h>\n#include "lkcached.h"\n#if __has_include("lkcached.h")\nint lk_c(void) { return 2; }\n#endif\n#if 0\n#elif __has_include("lk-elif-eligible.h")\n#endif\n#if 1\n#elif __has_include("lk-elif-after-taken.h")\n#endif\n#if 0\n#if __has_include("lk-skipped-inner.h")\n#elif __has_include("lk-skipped-inner-elif.h")\n#endif\n#endif\n' > lkc.c
if "$cc" -std=gnu17 -Ilkd1 -Ilkd2 -c lkc.c -o lkc.o -fvcc-ast-record=lkc.rec > r.log 2>&1 \
   && "$cc" --check-ast-record=lkc.rec lkc.o > /dev/null 2>&1 \
   && py '
import json
r = json.load(open("lkc.rec"))
ls = r["source"]["lookups"]
got = {l["name"]: (l["op"], l["quoted"], l["dir"], l["start"], l["found"]) for l in ls}
assert len(ls) == 3 and set(got) == {"lknext.h", "lkcached.h", "lk-elif-eligible.h"}, ls
assert got["lknext.h"] == ("__has_include_next", False, None, 1, "lkd2/lknext.h"), got
assert got["lkcached.h"] == ("__has_include", True, "", 0, "lkcached.h"), got
assert got["lk-elif-eligible.h"] == ("__has_include", True, "", 0, None), got
rs = r["source"]["reads"]
assert "lkcached.h" in rs and "lkd1/lknext.h" in rs and "lkd2/lknext.h" not in rs, rs
'; then
  pass "record: source.lookups lists an #elif after an untaken #if, not one after a taken arm nor any in a skipped group; a __has_include_next from the first -I goes on at start 1 and finds the second; a lookup of a header already read is listed, the header among the reads"
else fail "record: which conditions report lookups, start, cached lookup: $(tail -2 r.log)"; fi
# A header that is a FIFO is read once, as an ordinary compile reads it.
rm -f fifo.h fifo.o fifo.rec; mkfifo fifo.h
printf '#include "fifo.h"\nint fifo(void) { return FIFO_V; }\n' > fifo.c
( printf '#define FIFO_V 3\n' > fifo.h ) &
if timeout 60 "$cc" -c fifo.c -o fifo.o -fvcc-ast-record=fifo.rec > r.log 2>&1 \
   && "$cc" --check-ast-record=fifo.rec fifo.o > /dev/null 2>&1; then
  pass "record: a unit including a FIFO header, read once"
else fail "record: a FIFO header: $(tail -2 r.log)"; fi
kill %1 2>/dev/null; wait; rm -f fifo.h
# A compile that fails leaves a matching pair as it was.
cp fnv1a.c keep.c; "$cc" -c keep.c -o keep.o -fvcc-ast-record=keep.rec > r.log 2>&1
cp keep.o keep.o.1; cp keep.rec keep.rec.1
printf 'int broken(void) { return ; ) }\n' >> keep.c
if "$cc" -c keep.c -o keep.o -fvcc-ast-record=keep.rec > r.log 2>&1; then fail "record: a failing compile accepted"
elif has "error" < r.log && cmp -s keep.o keep.o.1 && cmp -s keep.rec keep.rec.1 \
     && "$cc" --check-ast-record=keep.rec keep.o > /dev/null 2>&1; then
  pass "record: a failing compile leaves the object and record as they were, still a matching pair"
else fail "record: failing compile: $(tail -2 r.log)"; fi

# --- The round trip (#480): a program the round trip refuses gets no
# record; without -fvcc-ast-record= it compiles. The pinned codec gives
# no program its structural comparison refuses (tests/lean/FrozenTests.lean
# reaches it with another decoder). Here the type-tree bound: a
# pointer type of 4097 nodes (4096 pointer levels), synthetic (settled
# ruling 9 of #483).
py 'print("extern int " + "*" * 4096 + "p;\nint f(void) { return 7; }")' > deep.c
"$cc" -c deep.c -o deep.o > r6.log 2>&1 || fail "round trip: the C source path does not compile deep.c without a record: $(tail -1 r6.log)"
"$cc" -c deep.c -o deep2.o -fvcc-ast-record=deep2.rec > r7.log 2>&1 && fail "round trip: the C source path recorded a program over the type-tree bound" \
  || { has "more than 4096 nodes as a tree" < r7.log && [ ! -e deep2.rec ] && cmp -s deep.o deep2.o \
       && pass "round trip: -fvcc-ast-record refuses a program over the type-tree bound, after writing its object" \
       || fail "round trip: c-source: $(tail -1 r7.log)"; }
# An earlier record at the destination is kept.
cp fnv1a.rec deep3.rec
"$cc" -c deep.c -o deep3.o -fvcc-ast-record=deep3.rec > r8.log 2>&1 && fail "round trip: replaced an earlier record" \
  || { has "more than 4096 nodes as a tree" < r8.log && cmp -s deep.o deep3.o && cmp -s fnv1a.rec deep3.rec \
       && pass "round trip: the refusal, after the object, keeps an earlier record's bytes" || fail "round trip: earlier record: $(tail -1 r8.log)"; }

echo "ast-record: $passes passed, $fails failed"
wc -c < "$results" > /dev/null || { echo "FAIL the result counter $results cannot be read"; exit 2; }
echo "ast-record: $(wc -c < "$results" | tr -d ' ') results"
[ "$fails" -eq 0 ]
