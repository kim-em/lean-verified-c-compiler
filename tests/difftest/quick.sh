#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# tests/difftest/quick.sh: the quick mode of the differential harness and
# its self-tests (docs/TESTING.md), run by tests/run.sh. Prints one
# PASS/FAIL/SKIP line per test; exits non-zero if any test fails.
#   - unit tests of the harness's pieces (harness_test.py);
#   - the generator is seed-reproducible and stays in the first slice
#     (lexically, and under the real slice check whenever lean-cc has it);
#   - gcc-vs-gcc (and gcc -O2, clang when present) agree on every seed;
#   - each injected fault (tests/difftest/fault_cc.py) is detected, also
#     when only the compiler's own link (the delivery path) is faulty;
#   - the interpreter hook: set membership, unique verdicts, malformed
#     replies, inconclusive verdicts, and coverage reported as pending
#     when no interpreter is connected;
#   - a disagreement is reduced to a smaller reproducer that still
#     fails with the faulty compiler and passes with gcc, and a reduction
#     cannot leave the slice;
#   - a program with undefined behaviour is rejected as invalid, even when
#     its sanitizer run exits like the reference;
#   - the corpus mode, on a local corpus, on c-testsuite (when fetched)
#     and on the frontend corpus (when lean-c-frontend is a dependency);
#   - the compiler under test ($CC_UNDER_TEST, else lean-cc) passes the
#     quick seed range and the corpora; it is skipped only while lean-cc
#     gives one of its two documented refusals of C input (before the
#     frontend; frontend and slice check but no code generation).
set -uo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
here="$root/tests/difftest"
out="$root/tests/out/difftest-quick"
rm -rf "$out"; mkdir -p "$out"
export TMPDIR=${TMPDIR:-/tmp}
fails=0
# The completion trailer tests/run.sh checks (#649): each result line adds
# a byte to this file (from a subshell too), and the last line printed is
# "difftest: N results", N the number of result lines.
results="$out/results.count"; : > "$results"
pass() { printf . >> "$results"; printf 'PASS difftest: %s\n' "${1//$'\n'/ }"; }
# A failure's text on one line: tests/run.sh keeps only the result lines
# of this script's output, so a later line of a quoted log would be lost.
# as_text: standard input as ASCII, whatever the locale: each byte that
# is not part of valid UTF-8, and each ASCII control character but newline
# and tab (NUL, a carriage return, DEL), shown as \xNN, and each character of valid
# UTF-8 past ASCII as \uNNNN (or \UNNNNNNNN), so that a FAIL line is
# readable text in any locale (tests/run.sh's sub_harness reads the
# result lines with grep -a, as text, so no line is dropped as binary) and
# a name keeps its identity. A backslash already in the input is left as it is.
as_text() { python3 -I -c 'import sys
t = sys.stdin.buffer.read().decode("utf-8", "backslashreplace")
sys.stdout.buffer.write("".join("\\x%02x" % ord(c) if (c < " " and c not in "\n\t") or c == "\x7f" else c if c < "\x80" else "\\u%04x" % ord(c) if c <= "\uffff" else "\\U%08x" % ord(c) for c in t).encode("ascii"))'; }
fail() { printf . >> "$results"; fails=$((fails+1)); printf 'FAIL difftest: %s\n' "${1//$'\n'/ }" | as_text; }
# cut_text N: standard input (as_text's ASCII) cut to its first N bytes,
# but never inside one of as_text's escapes: an escape that the cut would
# split is left out whole. Only an escape that straddles the cut is left
# out (the input after the cut decides), so a literal backslash or "\u"
# before the cut is kept.
cut_text() { python3 -I -c 'import re, sys
t, n = sys.stdin.read(), int(sys.argv[1])
k = t.rfind("\\", max(0, n - 9), n)
m = re.match(r"\\(x[0-9a-f]{2}|u[0-9a-f]{4}|U[0-9a-f]{8})", t[k:]) if k >= 0 else None
sys.stdout.write(t[:k] if m and k + m.end() > n else t[:n])' "$1"; }

# log_reasons LOG [DROP] [SHOWN]: a failed step's log for its FAIL line:
# every non-empty line, in order, joined by " | ", but those matching the
# extended regular expression DROP; past 1400 bytes it is cut, never
# inside one of as_text's escapes, and says so and where the whole log
# is (SHOWN, the log's name for a reader, default LOG). The log is made
# ASCII as it is read (as_text, before the shell holds any of it, so a
# NUL is shown, not dropped), so that grep reads every line as text in
# any locale and the line stays text. A line of only spaces or tabs is
# not empty, and is kept. No
# line is chosen or dropped by guessing what it means, so no reason is
# lost or moved to another. A log that is missing, not a regular file or
# cannot be read says so.
log_reasons() {
  local f=$1 drop=${2:-'^$'} shown=${3:-$1} c t
  declare +x c t # not exported, even if the caller's c or t is
  if [ ! -f "$f" ] || [ ! -r "$f" ] || ! c=$(as_text 2>/dev/null < "$f"); then
    printf 'the log %s is missing or cannot be read\n' "$shown"; return
  fi
  t=$(printf '%s\n' "$c" | grep -avE -e "$drop" | grep -av '^$' | awk 'NR > 1 { printf " | " } { printf "%s", $0 }')
  if [ "$(printf '%s' "$t" | wc -c)" -gt 1400 ]; then
    t="$(printf '%s' "$t" | cut_text 1400) ... (cut; the whole log: $shown)"
  fi
  printf '%s\n' "${t:-the log $shown has no line to report}"
}
# The informational line every corpus run prints for each exclusion of
# tests/MANIFEST, which used to fill the FAIL line, is the one dropped.
corpus_drop='^difftest: corpus: excluded by tests/MANIFEST: '
skip() { printf . >> "$results"; printf 'SKIP difftest: %s\n' "${1//$'\n'/ }"; }
py() { python3 -I "$@"; }
# The self-tests assume a two-way comparison (or bring their own stand-in
# interpreter), so a configured $INTERP_UNDER_TEST is kept out of them; it
# applies only to the runs of the compiler under test (dtc).
dt() { env -u INTERP_UNDER_TEST python3 -I "$here/difftest.py" "$@"; }
dtc() { py "$here/difftest.py" "$@"; }
summary() { # dir python-expression-over-d
  py -c 'import json,sys
d = json.load(open(sys.argv[1] + "/summary.json"))
sys.exit(0 if eval(sys.argv[2]) else 1)' "$1" "$2"
}
field() { py -c 'import json,sys; print(eval(sys.argv[2], {"d": json.load(open(sys.argv[1] + "/summary.json"))}))' "$1" "$2"; }
# corpus_pass NAME DIR: the PASS line of a corpus run of gcc that exited
# 0 (its summary in DIR, its log DIR.log, NAME the corpus's name in both):
# the slice counts and the class counts of the summary. Exit 0 means no
# failing case, not that every case ran against the reference: a
# compile-only or reference-rejects case exits 0 too (#748), so the line
# counts each class rather than claiming agreement. The evidence is
# checked first: the summary's tally of NAME must be the log's, its
# counts positive integers of passing or inconclusive classes only
# (difftest.py's PASSES and INCONCLUSIVE) summing to the cases in the
# slice, with no failures; otherwise it is a failure, not a PASS line.
corpus_pass() {
  local text
  if text=$(py - "$1" "$2" 2>/dev/null <<'PY'
import json, re, sys
name, d = sys.argv[1], sys.argv[2]
s = json.load(open(d + "/summary.json"))
log = open(d + ".log", encoding="utf-8", errors="replace").read()
# The tally is read from the aggregate record only (not an exclusion
# line, whose reason is free text from tests/MANIFEST).
recs = re.findall(r"^difftest: corpus: (?!excluded by tests/MANIFEST: )(.*?); (\d+) tested, (\d+) failing ", log, re.M)
assert len(recs) == 1
per, tested, failing = recs[0]
m = re.findall(rf"(?:^|, ){re.escape(name)}: (\d+) of (\d+) in the slice \((\d+) excluded by the (real|lexical) slice check\)", per)
assert len(m) == 1
excl, mode = m[0][2], m[0][3]
m = [m[0][:2]]
# The record's other fields agree with the summary: every selected file
# tested, none failing, the exclusions and the slice check its own.
assert int(tested) == len(s["selected"]) and failing == "0" and int(excl) == s["not_in_slice"][name]
assert {"real": "frontend", "lexical": "lexical"}[mode] == s["slice_check"]
c, t = s["counts"], s["corpora"][name]
ok = ("agree", "compile-only", "interp-inconclusive", "reference-rejects", "uninit-dependent")
assert m == [(str(t["in_slice"]), str(t["candidates"]))] and s["slice_check"] in ("frontend", "lexical")
# The class counts are the summary's, so it must hold this corpus alone.
assert set(s["corpora"]) == {name}
assert s["failures"] == 0 and isinstance(c, dict) and all(k in ok and type(v) is int and v > 0 for k, v in c.items())
assert sum(c.values()) == sum(v["in_slice"] for v in s["corpora"].values())
print(f"{name}: {m[0][0]} of {m[0][1]} in the slice ({s['slice_check']} check), zero failing cases: "
      + (", ".join(f"{v} {k}" for k, v in sorted(c.items())) or "none tested"))
PY
)
  then pass "corpus $text"
  else fail "corpus $1 with gcc exited 0 without consistent evidence (the log's slice tally, and a summary.json with that tally, no failures and only passing or inconclusive classes)"; fi
}
SEEDS=${DIFFTEST_QUICK_SEEDS:-0:60}
nseeds=$(( ${SEEDS#*:} - ${SEEDS%:*} ))
fcc="python3 -I $here/fault_cc.py"
icc="python3 -I $here/fake_interp.py"

# --- Unit tests.
py "$here/harness_test.py" > "$out/unit.log" 2>&1; urc=$?
grep -aE '^(PASS|FAIL|SKIP) ' "$out/unit.log" | sed 's/^\(PASS\|FAIL\|SKIP\) difftest unit: /\1 difftest: unit: /'
# unit_count LOG: the number of result lines (PASS, FAIL and SKIP) in LOG.
unit_count() { grep -acE '^(PASS|FAIL|SKIP) ' -- "$1"; }
nunit=$(unit_count "$out/unit.log")
head -c "$nunit" /dev/zero | tr '\0' . >> "$results"
fails=$((fails + $(grep -ac '^FAIL ' "$out/unit.log")))
# unit_unfinished LOG RC: why the unit tests' run (LOG, exit RC, N
# result lines, unit_count) did not finish, as tests/run.sh's sub_harness
# asks of a sub-harness (#773), or nothing: a non-zero exit needs a FAIL
# line, N >= 1 (SKIPs included), and LOG's last line is the completion
# trailer, "difftest unit: N results".
unit_unfinished() {
  local log=$1 rc=$2 n
  n=$(unit_count "$log")
  if [ "$rc" -ne 0 ] && ! grep -aq '^FAIL ' "$log"; then echo "unit tests exited $rc: $(tail -3 "$log" | tr '\n\000' '  ')"
  elif [ "$n" -lt 1 ]; then echo "unit tests ran nothing: no PASS, FAIL or SKIP line (exit $rc): $(tail -3 "$log" | tr '\n\000' '  ')"
  elif ! printf 'difftest unit: %s results\n' "$n" | cmp -s - <(tail -n 1 -- "$log"); then
    echo "unit tests did not finish: their last line is not \"difftest unit: $n results\": $(tail -3 "$log" | tr '\n\000' '  ')"; fi
}
why=$(unit_unfinished "$out/unit.log" "$urc"); [ -z "$why" ] || fail "$why"
# Its cases: an empty exit 0, a trailer with no result, results with no
# trailer, a miscounted trailer, a trailer with no newline, a crash with
# no FAIL line fail; a finished run, SKIPs counted (alone too), passes,
# and so does a finished one that failed (exit 1, its FAIL line).
uu() { printf "$1" > "$out/uu.log"; [ -n "$(unit_unfinished "$out/uu.log" "$2")" ]; }
if uu '' 0 && uu 'difftest unit: 0 results\n' 0 && uu 'PASS difftest unit: a\n' 0 \
   && uu 'PASS difftest unit: a\ndifftest unit: 2 results\n' 0 \
   && uu 'PASS difftest unit: a\ndifftest unit: 1 results\n' 2 \
   && ! uu 'PASS difftest unit: a\nSKIP difftest unit: b\ndifftest unit: 2 results\n' 0 \
   && ! uu 'SKIP difftest unit: b\ndifftest unit: 1 results\n' 0 \
   && ! uu 'PASS difftest unit: a\nFAIL difftest unit: b\ndifftest unit: 2 results\n' 1 \
   && uu 'PASS difftest unit: a\ndifftest unit: 1 results' 0; then
  pass "unit tests: a run that ran nothing, stopped early, miscounts or crashed is unfinished; a finished one is not"
else fail "unit tests: unit_unfinished misjudges a case"; fi

# --- The compiler under test, and the slice check. The real slice check
#     (lean-cc -fsyntax-only) is required as soon as lean-cc has a
#     frontend: from then on every generated program is checked with it.
cut=${CC_UNDER_TEST:-$root/.lake/build/bin/lean-cc}
probe=$(dt probe --cc "$cut" 2>&1); prc=$?
lean_probe=$(dt probe --cc "$root/.lake/build/bin/lean-cc" 2>&1); lrc=$?
if [ "$lrc" -eq 0 ] || [ "$lrc" -eq 4 ] || [ -n "${SLICE_CHECK:-}" ]; then SL="--slice on"; real_slice=1
else SL="--slice auto"; real_slice=0; fi

# --- The generator.
py "$here/gen_slice.py" --seed 7 > "$out/g1.c"; py "$here/gen_slice.py" --seed 7 > "$out/g2.c"
py "$here/gen_slice.py" --seed 8 > "$out/g3.c"
if cmp -s "$out/g1.c" "$out/g2.c" && ! cmp -s "$out/g1.c" "$out/g3.c"; then pass "generator is seed-reproducible"
else fail "generator is not seed-reproducible"; fi
mkdir -p "$out/slice"
for s in $(seq 0 39); do
  for size in small medium large; do py "$here/gen_slice.py" --seed "$s" --size $size > "$out/slice/$s-$size.c"; done
done
if py "$here/check_slice.py" "$out"/slice/*.c > "$out/slice.log"; then pass "120 generated programs stay in the first slice (lexical check)"
else fail "generated programs leave the first slice: $(head -3 "$out/slice.log")"; fi
py "$here/gen_slice.py" --seed 3 --features +fnptr > "$out/fnptr.c"
if ! py "$here/check_slice.py" "$out/fnptr.c" >/dev/null && py "$here/check_slice.py" --allow fnptr "$out/fnptr.c" >/dev/null
then pass "slice checker admits function pointers only with --allow fnptr (opt-in feature fnptr)"; else fail "slice checker on function pointers"; fi
py "$here/gen_slice.py" --seed 3 --features +bits --size large > "$out/bits.c"
if grep -q '__builtin_' "$out/bits.c" && ! py "$here/check_slice.py" "$out/bits.c" >/dev/null \
   && py "$here/check_slice.py" --allow bits "$out/bits.c" >/dev/null
then pass "feature bits: the byte swaps and bit counts, admitted lexically only with --allow bits"; else fail "feature bits: generator or lexical check"; fi
py "$here/gen_slice.py" --seed 3 --features +memcpy --size large > "$out/memcpy.c"
if grep -q '__builtin_memcpy' "$out/memcpy.c" && ! py "$here/check_slice.py" "$out/memcpy.c" >/dev/null \
   && py "$here/check_slice.py" --allow memcpy "$out/memcpy.c" >/dev/null
then pass "feature memcpy: __builtin_memcpy, admitted lexically only with --allow memcpy"; else fail "feature memcpy: generator or lexical check"; fi
py "$here/gen_slice.py" --seed 3 --features +const --size large > "$out/const.c"
if grep -q 'const int \*' "$out/const.c" && grep -q 'restrict' "$out/const.c" && ! py "$here/check_slice.py" "$out/const.c" >/dev/null \
   && py "$here/check_slice.py" --allow const "$out/const.c" >/dev/null
then pass "feature const: const and restrict, admitted lexically only with --allow const"; else fail "feature const: generator or lexical check"; fi
# A cast to a qualified pointer other than `const int *` (here `const void
# *`, outside the slice) stays a lexical violation with --allow const.
# Nor a cast of a nonzero integer constant to `const int *`, however
# parenthesised or signed, nor a qualified function-pointer declarator.
# A cast of a zero literal, a null pointer constant however spelt, passes.
printf 'int f(int *p) { return (const void *)p == 0; }\nint g(int *p) { return *(int *const)p; }\nint h(void) { return (const int *)1 == 0; }\nint h2(void) { return (const int *)(1) == 0; }\nint h3(void) { return (const int *)-1 == 0; }\nint h4(void) { return (const int *)(0 + 1) == 0; }\nint h5(int *p) { return (const int *)(!0) == p; }\nint h6(int *p) { return (const int *)(p != 0) == p; }\nint h7(int *p) { return (const void (*))p != 0; }\nint h8(int *p) { return (const int *)(0)[p] == 0; }\nint h9(int *p) { return (const int (*)[1])p != 0; }\nint a[2];\nint h10(int *p) { return (const int (*)[a[0]])p != 0; }\n' > "$out/constcast.c"
printf 'int z(void) { return (const int *)0x0 == (const int *)(0) && (const int *)-0 == (const int *)00; }\n' > "$out/constnull.c"
printf 'int f(void);\nint g(void) { int (*const p)(void) = f; return 0; }\nint g2(void) { int (*const (p))(void) = f; return 0; }\nint g3(void) { int (*const p[1])(void) = {f}; return 0; }\nint g4(void) { int (*const p[1 + 1])(void) = {f, f}; return 0; }\nint g5(void) { int ((*const p))(void) = f; return 0; }\nint (*const factory(void))(void);\nint g6(int (*const)(void));\nint *restrict ((*const fp))(int n);\n' > "$out/constfp.c"
if [ "$(py "$here/check_slice.py" --allow const "$out/constcast.c" | grep -c ': cast$')" -eq 12 ] \
   && py "$here/check_slice.py" --allow const "$out/constnull.c" \
   && [ "$(py "$here/check_slice.py" --allow const "$out/constfp.c" | grep -c 'function-pointer declarator')" -eq 8 ] \
   && printf 'int f(int *p) { if ((*p)) (p = 0); while ((*p)) (p = 0); return 0; }\n' > "$out/wrapcond.c" \
   && py "$here/check_slice.py" "$out/wrapcond.c" && py "$here/check_slice.py" --allow const "$out/wrapcond.c"
then pass "feature const: the lexical check refuses casts to qualified pointer types other than const int *, of a nonzero integer to const int *, and qualified function-pointer declarators, and admits null pointer constants cast to const int *"
else fail "feature const: the lexical check on qualified casts and function pointers"; fi
# A malformed number after the cast is reported, not a crash of the check,
# and so is a decimal literal too long for Python's int conversion.
{ printf 'int *p;\nint f(void) { return (const int *).5 == p; }\nint g(void) { return (const int *)08 == p; }\n'
  printf 'int h(void) { return (const int *)%s == p; }\n' "$(printf '1%.0s' $(seq 5000))"; } > "$out/constnum.c"
py "$here/check_slice.py" --allow const "$out/constnum.c" > "$out/constnum.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && [ "$(grep -c 'not a plain int literal' "$out/constnum.log")" -eq 2 ] \
   && [ "$(grep -c ': cast$' "$out/constnum.log")" -eq 3 ] && ! grep -q Traceback "$out/constnum.log"
then pass "feature const: the lexical check reports malformed numbers after a const int * cast"
else fail "feature const: the lexical check on malformed numbers after a cast (exit $rc): $(head -3 "$out/constnum.log")"; fi
# The generation succeeds; the base check refuses (status 1, a lexical
# diagnostic, no traceback) and the allowance admits (status 0).
py "$here/gen_slice.py" --seed 3 --features +strinit --size large > "$out/strinit.c"; grc=$?
py "$here/check_slice.py" "$out/strinit.c" > "$out/strinit-base.log" 2>&1; brc=$?
py "$here/check_slice.py" --allow strinit "$out/strinit.c" > "$out/strinit-allow.log" 2>&1; arc=$?
if [ "$grc" -eq 0 ] && grep -q 'char s[0-9]*\[[0-9]*\] = "' "$out/strinit.c" && grep -q 'sizeof "' "$out/strinit.c" \
   && [ "$brc" -eq 1 ] && grep -q 'string or character literal' "$out/strinit-base.log" && ! grep -q Traceback "$out/strinit-base.log" \
   && [ "$arc" -eq 0 ]
then pass "feature strinit: char arrays initialised from string literals, admitted lexically only with --allow strinit"; else fail "feature strinit: generator or lexical check"; fi
# The lexical check on the programs the real slice check sees below
# (seeds 0-119, large, +strinit,+loops,+switch): the fallback must take
# every generated strinit form (the coordinator's ruling on #226).
rm -f "$out/strinit-lex.log"; mkdir -p "$out/strinit-lex"; genok=1
for s in $(seq 0 119); do
  # A failed or empty generation fails the batch, never passes it.
  py "$here/gen_slice.py" --seed "$s" --size large --features +strinit,+loops,+switch > "$out/strinit-lex/$s.c" \
    && [ -s "$out/strinit-lex/$s.c" ] || { genok=0; echo "seed $s: generation failed" >> "$out/strinit-lex.log"; }
done
if [ "$genok" -eq 1 ] && py "$here/check_slice.py" --allow strinit "$out"/strinit-lex/*.c >> "$out/strinit-lex.log"
then pass "120 large +strinit,+loops,+switch programs pass the lexical check (the seed range the real slice check takes below when it is available)"
else fail "the strinit lexical batch failed (a generation or the lexical check): $(head -3 "$out/strinit-lex.log")"; fi
py "$here/gen_slice.py" --seed 3 --features +voidptr --size large > "$out/voidptr.c"; grc=$?
py "$here/check_slice.py" "$out/voidptr.c" > "$out/voidptr-noallow.log" 2>&1; rc=$?
# Each line with an explicit (void *) cast must be among those the check
# reports as a cast without --allow voidptr.
vlines=$(grep -n '(void \*)' "$out/voidptr.c" | cut -d: -f1)
vmiss=0; for l in $vlines; do grep -qxF "$out/voidptr.c:$l: cast" "$out/voidptr-noallow.log" || vmiss=1; done
if [ "$grc" -eq 0 ] && [ -n "$vlines" ] && [ "$vmiss" -eq 0 ] && [ "$rc" -eq 1 ] \
   && ! grep -q Traceback "$out/voidptr-noallow.log" \
   && py "$here/check_slice.py" --allow voidptr "$out/voidptr.c" >/dev/null
then pass "feature voidptr: the generated explicit void * casts are admitted lexically only with --allow voidptr"
else fail "feature voidptr: generator or lexical check (exit $rc without --allow voidptr)"; fi
# Casts to void * and to int * on lines of their own: each is reported
# without --allow voidptr, and neither with it.
# A chained cast, (int *)(void *)&x, is reported twice, once per cast.
printf 'int x;\nvoid *f(void) { return (void *)&x; }\nint *g(void *v) { return (int *)v; }\nint h(void) { return *(int *)(void *)&x; }\n' > "$out/vpiso.c"
py "$here/check_slice.py" "$out/vpiso.c" > "$out/vpiso.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && grep -q ':2: cast$' "$out/vpiso.log" && grep -q ':3: cast$' "$out/vpiso.log" \
   && [ "$(grep -c ':4: cast$' "$out/vpiso.log")" -eq 2 ] \
   && py "$here/check_slice.py" --allow voidptr "$out/vpiso.c" >/dev/null
then pass "feature voidptr: the lexical check reports an isolated cast to void * and to int * only without --allow voidptr"
else fail "feature voidptr: the lexical check on isolated void * and int * casts (exit $rc)"; fi
printf 'void *f(void) { return (void *)1; }\nint *g(void) { return (int *)(-2); }\n' > "$out/vpint.c"
printf 'void *h(int *p) { return (void *)p; }\nvoid *z(void) { return (void *)0; }\nint a[2];\nvoid *w(void) { return (void *)(1 + &a[0]); }\n' > "$out/vpptr.c"
py "$here/check_slice.py" --allow voidptr "$out/vpint.c" > "$out/vpint.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && [ "$(wc -l < "$out/vpint.log")" -eq 2 ] && [ "$(grep -c 'nonzero integer constant' "$out/vpint.log")" -eq 2 ] \
   && py "$here/check_slice.py" --allow voidptr "$out/vpptr.c" >/dev/null
then pass "feature voidptr: the lexical check refuses a nonzero integer constant cast to a pointer, admits a pointer, 0 and pointer arithmetic led by an integer"
else fail "feature voidptr: the lexical check on integer constants cast to pointers"; fi
# The integer types (feature ints): the rest of the program is unchanged
# by the feature, the lexical check admits it only with --allow ints, and
# the generator's model re-evaluates every expression it emits.
py "$here/gen_slice.py" --seed 3 --features +ints > "$out/ints.c"
py "$here/gen_slice.py" --seed 3 > "$out/noints.c"
if grep -q 'unsigned long long' "$out/ints.c" && ! py "$here/check_slice.py" "$out/ints.c" >/dev/null \
   && py "$here/check_slice.py" --allow ints "$out/ints.c" >/dev/null \
   && [ "$(grep -c '^static void dt_ints' "$out/ints.c")" -ge 1 ] \
   && diff <(sed '/^static void dt_ints/,/^}/d' "$out/ints.c" | grep -v -E '^(static [A-Za-z_ ]+ dt_h[0-9]+|  dt_ints[0-9]+\(\);|/\*|   generator)') \
           <(grep -v -E '^(/\*|   generator)' "$out/noints.c") > /dev/null
then pass "feature ints: the integer types, admitted lexically only with --allow ints, the rest of the program unchanged"
else fail "feature ints: generator or lexical check"; fi
# --allow ints admits casts to integer types only: a pointer cast (outside
# the real intake) is still refused lexically (issue #48), and sizeof of a
# pointer type is no cast.
printf 'unsigned u;\nint f(void) { return *(int *)&u; }\n' > "$out/ptrcast.c"
printf 'unsigned u;\nint f(void) { return (_Bool)(int *)&u; }\n' > "$out/ptrcast2.c"
printf 'int (*g)(int);\nint f(int x) { return (int)(unsigned char)x; }\n' > "$out/intcast2.c"
printf 'int f(int c) { if (c) (_Bool *)c; return c; }\n' > "$out/ptrcast3.c"
printf 'int f(unsigned *p) { if (*p + 1) (int *)p; while (*p) (unsigned char)*p; return 0; }\n' > "$out/ptrcast4.c"
printf 'int (f)(void);\nint (f)(void) { return 0; }\nint g(void) { return f(); }\n' > "$out/fdecl.c"
printf 'int ((f))(void);\nint *(g)(void);\nint (f)(void) { return 0; }\nint h(void) { return f(); }\n' > "$out/fdecl2.c"
# A valid chained cast in a product, a typedef name's cast first (#54):
# `(L)` after `a *` is no declarator name, as no declaration specifier
# comes before the `*`.
printf 'typedef long L;\nlong g(int *p, long a) { return a * (L)(int *)p; }\n' > "$out/ptrcast5.c"
printf 'unsigned long f(int x) { return (long)x + (unsigned char)x + sizeof (int *) + sizeof(unsigned long); }\n' > "$out/intcast.c"
if ! py "$here/check_slice.py" --allow ints "$out/ptrcast.c" > "$out/ptrcast.log" && grep -q "cast to a pointer or void type" "$out/ptrcast.log" \
   && ! py "$here/check_slice.py" --allow ints "$out/ptrcast2.c" > "$out/ptrcast2.log" && grep -q "cast to a pointer or void type" "$out/ptrcast2.log" \
   && ! py "$here/check_slice.py" --allow ints "$out/ptrcast3.c" > "$out/ptrcast3.log" && grep -q "cast to a pointer or void type" "$out/ptrcast3.log" \
   && ! py "$here/check_slice.py" --allow ints "$out/ptrcast4.c" > "$out/ptrcast4.log" && [ "$(grep -c "cast to a pointer or void type" "$out/ptrcast4.log")" -eq 1 ] \
   && py "$here/check_slice.py" --allow ints "$out/intcast.c" > /dev/null \
   && py "$here/check_slice.py" --allow ints "$out/fdecl.c" > /dev/null \
   && py "$here/check_slice.py" --allow ints "$out/fdecl2.c" > /dev/null \
   && ! py "$here/check_slice.py" --allow ints "$out/ptrcast5.c" > "$out/ptrcast5.log" && grep -q "cast to a pointer or void type" "$out/ptrcast5.log" \
   && py "$here/check_slice.py" --allow ints,fnptr "$out/intcast2.c" > /dev/null
then pass "feature ints: the lexical check admits integer casts (also chained), sizeof of a pointer type and parenthesised function declarators, and still refuses pointer casts (also after an integer cast or a control statement's condition)"
else fail "feature ints: the lexical check on casts: $(head -2 "$out/ptrcast.log")"; fi
ok=1
for s in $(seq 0 49); do py "$here/gen_ints.py" "$s" > /dev/null 2> "$out/gen-ints.err" || { ok=0; break; }; done
[ "$ok" -eq 1 ] && pass "gen_ints: 50 seeds, every expression re-evaluated from its text by the model" \
  || fail "gen_ints self-check: $(tail -2 "$out/gen-ints.err")"
if [ "$real_slice" -eq 1 ]; then
  ok=1
  for size in small medium large; do
    dt slice --seeds 0:120 --size $size > "$out/real-slice-$size.log" 2>&1 || ok=0
  done
  dt slice --seeds 0:120 --size large --features +loops > "$out/real-slice-loops.log" 2>&1 || ok=0
  dt slice --seeds 0:120 --size large --features +switch,+loops > "$out/real-slice-switch.log" 2>&1 || ok=0
  dt slice --seeds 0:120 --size large --features +goto,+switch,+loops > "$out/real-slice-goto.log" 2>&1 || ok=0
  dt slice --seeds 0:120 --size large --features +bits,+loops,+switch > "$out/real-slice-bits.log" 2>&1 || ok=0
  dt slice --seeds 0:120 --size large --features +memcpy,+loops,+switch > "$out/real-slice-memcpy.log" 2>&1 || ok=0
  dt slice --seeds 0:120 --size large --features +voidptr,+loops,+switch > "$out/real-slice-voidptr.log" 2>&1 || ok=0
  dt slice --seeds 0:120 --size large --features +const,+loops,+switch > "$out/real-slice-const.log" 2>&1 || ok=0
  dt slice --seeds 0:120 --size large --features +strinit,+loops,+switch > "$out/real-slice-strinit.log" 2>&1 || ok=0
  if [ "$ok" -eq 1 ]; then pass "1320 generated programs (seeds 0-119, three sizes, and large with +loops, with +switch,+loops, with +goto,+switch,+loops, with +bits,+loops,+switch, with +memcpy,+loops,+switch, with +voidptr,+loops,+switch, with +const,+loops,+switch and with +strinit,+loops,+switch) pass the real slice check (lean-cc -fsyntax-only)"
  else fail "generated programs fail the real slice check: $(grep -h -E '^(FAIL|difftest)' "$out"/real-slice-*.log | head -3)"; fi
  # Function pointers, parameters included, are in the slice since fn-ptr F3b-i.
  if dt slice --seeds 0:120 --size large --features +fnptr,+loops,+switch > "$out/real-slice-fnptr.log" 2>&1
  then pass "120 generated programs with function pointers (+fnptr,+loops,+switch, large) pass the real slice check"
  else fail "the real slice check on function pointers: $(tail -1 "$out/real-slice-fnptr.log")"; fi
  # ... the forms the batches must exercise, pinned by seed at each
  # batch's own size and features (+fnptr,+loops,+switch): a call of
  # dt_apply, a function-pointer parameter, and a function-pointer local
  # called indirectly, in large seed 0 (of the real slice check's batch
  # above) and in medium seed 5 (of the differential run's, the cut-fnptr
  # comparison below, whose default seeds 0:60 include it, which passes
  # with no disagreement and at least one agreement, and a separate run of
  # which must agree on seed 5 itself): seed 5
  # must execute a dt_apply call and its local indirect call, so that
  # moving them into an untaken branch fails here, not only the spelling.
  py "$here/gen_slice.py" --seed 0 --size large --features +fnptr,+loops,+switch > "$out/fnptr-l0.c"
  py "$here/gen_slice.py" --seed 5 --size medium --features +fnptr,+loops,+switch > "$out/fnptr-m5.c"
  pin_ok=1
  for f in "$out/fnptr-l0.c" "$out/fnptr-m5.c"; do
    [ "$(grep -c 'dt_apply(' "$f")" -ge 2 ] && grep -qE 'int \(\*fp[0-9]+\)\(int, int\) = ' "$f" \
      && grep -qE '= fp[0-9]+\(' "$f" || pin_ok=0
  done
  # Each call form gets an execution marker (`(dt_mark_a(), dt_apply)(...)`,
  # `= (dt_mark_f(), fpN)(...)`), counted at exit, so a call in an untaken
  # branch on an executed line does not count; the run is bounded, as the
  # harness's are (10 s), and it must end by exit (its own status, often
  # nonzero, allowed), not by a signal or the timeout.
  cov="$out/fnptr-m5-marks"; mkdir -p "$cov"
  cat > "$cov/mark.c" <<'MARKS'
#include <stdio.h>
static int na, nf;
void dt_mark_a(void) { na++; }
void dt_mark_f(void) { nf++; }
__attribute__((destructor)) static void dt_mark_report(void) { fprintf(stderr, "dt_marks %d %d\n", na, nf); }
MARKS
  { echo 'void dt_mark_a(void); void dt_mark_f(void);'
    sed -E '/^int dt_apply\(/!s/\bdt_apply\(/(dt_mark_a(), dt_apply)(/g; s/= (fp[0-9]+)\(/= (dt_mark_f(), \1)(/g' "$out/fnptr-m5.c"; } > "$cov/m5.c"
  if [ "$pin_ok" -eq 1 ] && gcc -O0 -w "$cov/m5.c" "$here/rt.c" "$cov/mark.c" -o "$cov/m5" \
     && py -c 'import subprocess, sys
try:
    r = subprocess.run([sys.argv[1]], stdout=subprocess.DEVNULL, stderr=open(sys.argv[2], "w"), timeout=10)
except subprocess.TimeoutExpired:
    sys.exit(1)
sys.exit(0 if r.returncode >= 0 else 1)' "$cov/m5" "$cov/m5.err" \
     && grep -qE '^dt_marks [1-9][0-9]* [1-9][0-9]*$' "$cov/m5.err"; then :; else pin_ok=0; fi
  if [ "$pin_ok" -eq 1 ] \
     && dt slice --seeds 5:6 --features +fnptr,+loops,+switch > "$out/real-slice-fnptr-m5.log" 2>&1
  then pass "the pinned function-pointer seeds (large 0, medium 5; +fnptr,+loops,+switch) call dt_apply and a function-pointer local (medium 5 executes both, by execution markers), and pass the real slice check"
  else fail "the pinned function-pointer seeds: $(tail -1 "$out/real-slice-fnptr-m5.log" 2>/dev/null)"; fi
else skip "real slice check of generated programs (lean-cc has no frontend yet: lexical check only)"; fi

# --- Self-tests against gcc. The first run also validates every program
#     with the sanitizers; later runs on the same seeds skip that.
san=
for cc in "gcc" "gcc -O2"; do
  d="$out/self-${cc// /}"
  if dt run --seeds "$SEEDS" --cc "$cc" --out "$d" $san $SL > "$d.log" 2>&1 && summary "$d" "d['counts'].get('agree') == $nseeds"
  then pass "$cc vs gcc -O0: $nseeds seeds, zero disagreements (separate and delivery links)"
  else fail "$cc vs gcc -O0: $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -3)"; fi
  san="--sanitize off"
done
if command -v clang >/dev/null 2>&1; then
  d="$out/self-clang"
  if dt run --seeds "$SEEDS" --cc "clang -O1" --out "$d" $san $SL > "$d.log" 2>&1; then pass "clang -O1 vs gcc -O0: zero disagreements"
  else fail "clang -O1 vs gcc -O0: $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -3)"; fi
fi
sans=$(dt sanitizers 2>/dev/null | tr '\n' ' ')
[ -z "$sans" ] && skip "no sanitizer build works on this host; generated programs are not sanitizer-checked"
if summary "$out/self-gcc" "d['interp_coverage'] == 'pending' and d['three_way'] == 0"; then
  pass "without an interpreter, coverage is reported as pending and nothing counts as three-way"
else fail "interpreter coverage not reported as pending"; fi
d="$out/self-inherit"
if INTERP_UNDER_TEST="$icc --mode=wrong-unique" dt run --seeds 0:3 --size small --cc gcc --out "$d" --sanitize off > "$d.log" 2>&1 \
   && summary "$d" "d['interp_coverage'] == 'pending'"; then
  pass "a configured \$INTERP_UNDER_TEST stays out of the two-way self-tests"
else fail "a configured \$INTERP_UNDER_TEST leaks into the self-tests"; fi

# --- Injected faults are detected.
d="$out/fault-none"
if dt run --seeds "$SEEDS" --cc "$fcc --fault=none" --out "$d" $san > "$d.log" 2>&1; then pass "fault wrapper without a fault passes"
else fail "fault wrapper without a fault: $(grep -E '^FAIL' "$d.log" | head -2)"; fi
for m in sub-as-add xor-as-or sar-as-shr lt-as-le stack-arg-shift clobber-rbx misalign-stack; do
  d="$out/fault-$m"
  # The generator's +manyargs programs pass stack arguments to fixed-arity
  # functions of more than six parameters (in the slice since stack
  # parameters, #755).
  extra=""; [ "$m" = stack-arg-shift ] && extra="--features +manyargs"
  dt run --seeds "$SEEDS" --cc "$fcc --fault=$m" --out "$d" $san $extra > "$d.log" 2>&1; rc=$?
  if [ "$rc" -eq 1 ] && summary "$d" "d['disagreements'] >= 1"; then
    pass "fault $m detected ($(field "$d" 'd["disagreements"]') of $nseeds seeds disagree)"
  else fail "fault $m not detected (exit $rc)"; fi
done
# The delivery path: a compiler whose objects are right but whose own
# link is wrong (or fails) is caught only by running what it delivers.
d="$out/fault-deliver"
dt run --seeds "$SEEDS" --cc "$fcc --fault=sub-as-add --fault-in=link" --out "$d" $san > "$d.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && summary "$d" "d['disagreements'] >= 1"; then
  pass "a fault only in the delivered (self-linked) program is detected ($(field "$d" 'd["disagreements"]') seeds)"
else fail "a fault only in the delivered program is not detected (exit $rc)"; fi
d="$out/fault-deliver-refuse"
dt run --seeds 0:5 --cc "$fcc --fault=refuse --fault-in=link" --out "$d" $san > "$d.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && summary "$d" "d['counts'].get('cut-deliver-fail') == 5"; then pass "a failing delivery link is cut-deliver-fail"
else fail "a failing delivery link is not reported (exit $rc)"; fi

# --- The interpreter hook (with a stand-in interpreter).
d="$out/interp-unique"
if dt run --seeds 0:10 --size small --cc gcc --interp "$icc --mode=unique" --out "$d" $san > "$d.log" 2>&1 \
   && summary "$d" "d['three_way'] == 10"; then pass "interpreter: unique verdicts, 10 three-way agreements"
else fail "interpreter: unique verdicts: $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -2)"; fi
d="$out/interp-set"
dt run --seeds 0:10 --size small --cc "$fcc --fault=sub-as-add" --out "$d-two" $san > "$d-two.log" 2>&1
if summary "$d-two" "d['disagreements'] >= 1" \
   && dt run --seeds 0:10 --size small --cc "$fcc --fault=sub-as-add" --interp "$icc --mode=set-fault=sub-as-add" \
        --out "$d" $san > "$d.log" 2>&1 && summary "$d" "d['three_way'] == 10"; then
  pass "interpreter: a different member of a permitted set is accepted ($(field "$d-two" 'd["disagreements"]') pairwise disagreements, all permitted)"
else fail "interpreter: set membership: $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -2)"; fi
d="$out/interp-wrong"
dt run --seeds 0:5 --size small --cc gcc --interp "$icc --mode=wrong-unique" --out "$d" $san > "$d.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && summary "$d" "d['counts'].get('interp-disagree') == 5"; then pass "interpreter: an observation outside a unique verdict is interp-disagree"
else fail "interpreter: wrong unique verdict not caught (exit $rc)"; fi
for m in bad-exit malformed; do
  d="$out/interp-$m"
  dt run --seeds 0:5 --size small --cc gcc --interp "$icc --mode=$m" --out "$d" $san > "$d.log" 2>&1; rc=$?
  if [ "$rc" -eq 1 ] && summary "$d" "d['counts'].get('interp-error') == 5"; then pass "interpreter: a $m reply is an interpreter error, not a verdict"
  else fail "interpreter: $m reply (exit $rc): $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -2)"; fi
done
d="$out/interp-unsupported"
dt run --seeds 0:5 --size small --cc gcc --interp "$icc --mode=unsupported" --out "$d" $san > "$d.log" 2>&1
if summary "$d" "d['inconclusive'] == 5 and d['counts'].get('agree', 0) == 0"; then pass "interpreter: inconclusive verdicts are reported, never passes"
else fail "interpreter: inconclusive verdicts"; fi

# --- Reduction of a disagreement.
d="$out/reduce"
# Seed 4 is a small program on which the sub-as-add fault disagrees.
dt run --seeds 4:5 --size small --cc "$fcc --fault=sub-as-add" --out "$d" --reduce --reducer builtin $SL > "$d.log" 2>&1
case_dir="$d/cases/seed-4"
if [ -f "$case_dir/reduced.c" ] && [ "$(wc -l < "$case_dir/reduced.c")" -lt "$(wc -l < "$case_dir/prog.c")" ] \
   && dt check --meta "$case_dir/meta.json" "$case_dir/reduced.c"; then
  py -c 'import json,sys; m=json.load(open(sys.argv[1])); m["config"]["cut"]=["gcc"]; json.dump(m, open(sys.argv[2],"w"))' \
    "$case_dir/meta.json" "$out/meta-gcc.json"
  if dt check --meta "$out/meta-gcc.json" "$case_dir/reduced.c"; then fail "reduced reproducer also 'fails' with gcc"
  else pass "disagreement reduced ($(wc -l < "$case_dir/prog.c") -> $(wc -l < "$case_dir/reduced.c") lines), still reproduces, passes with gcc"; fi
else fail "reduction: $(tail -3 "$d.log")"; fi
# A reduction of a compile failure must stay in the slice: a compiler that
# rejects a program outside the slice is right, so such a candidate is not
# interesting, however the compiler fails on it.
py -c 'import json,sys; m=json.load(open(sys.argv[1])); m["config"]["cut"]=["false"]; m["result"]["class"]="cut-compile-fail"; json.dump(m, open(sys.argv[2],"w"))' \
  "$case_dir/meta.json" "$out/meta-ccf.json"
sed 's/^int dt_unit_global = /long double dt_unit_global_d = 1; int dt_unit_global = /' "$case_dir/prog.c" > "$out/outside.c"
dt check --verbose --meta "$out/meta-ccf.json" "$out/outside.c" > "$out/outside.check" 2>&1; ost=$?
if dt check --meta "$out/meta-ccf.json" "$case_dir/prog.c" && [ "$ost" -eq 1 ] && grep -q '"class": "out-of-slice"' "$out/outside.check"; then
  pass "reduction of a compile failure: an out-of-slice candidate is not interesting"
else fail "reduction of a compile failure can leave the slice"; fi

# --- Programs with undefined behaviour are invalid, not passes. Only a
#     configuration with UBSan catches signed overflow.
ub_test() { # sanitizer-config-description
  cat > "$out/ub.c" <<'C'
int dt_out(int v);
int dt_finish(void);
int dt_unit_global = 1;
int dt_unit_cb(int a, int b) { return a; }
int f(int a) { return a + 2147483647; }
int main(void) { dt_out(f(dt_unit_global)); return dt_finish(); }
C
  # Exits with the sanitizers' own status and prints nothing, so only the
  # sanitizer's report on stderr tells its run from the reference's.
  cat > "$out/ub-quiet.c" <<'C'
int dt_unit_global = 1;
int dt_unit_cb(int a, int b) { return a; }
int f(int a) { return a + 2147483647; }
int main(void) { int x = f(dt_unit_global); return 223 + (x & 0); }
C
  py -c 'import json,sys; sys.path.insert(0, sys.argv[3]); import harness
m=json.load(open(sys.argv[1])); m["config"]["cut"]=["gcc"]; m["result"]["class"]="agree"
m["config"]["sanitizers"]=harness.detect_sanitizers(); json.dump(m, open(sys.argv[2],"w"))' \
    "$case_dir/meta.json" "$out/meta-agree.json" "$here"
  for f in ub ub-quiet; do
    dt check -v --meta "$out/meta-agree.json" "$out/$f.c" > "$out/$f.log" 2>&1
    grep -q '"class": "invalid"' "$out/$f.log" && grep -q 'reports an error' "$out/$f.log" \
      && pass "program with signed overflow ($f) classified invalid by its sanitizer report ($1)" \
      || fail "program with signed overflow ($f) not classified invalid ($1): $(head -5 "$out/$f.log")"
  done
}
if [ -z "$sans" ]; then skip "undefined-behaviour rejection (no sanitizer)"
elif ! grep -q ubsan <<<"$sans"; then skip "undefined-behaviour rejection (no UBSan build here: $sans)"
else ub_test "$sans"; fi
# On a host with only MSan the test must be skipped, not fail.
if grep -q msan <<<"$sans"; then
  only=$(DIFFTEST_SANITIZERS=clang-msan dt sanitizers | tr '\n' ' ')
  if [ "$only" = "clang-msan " ] && ! grep -q ubsan <<<"$only"; then pass "an MSan-only configuration is recognised as having no UBSan (the signed-overflow test is skipped there)"
  else fail "DIFFTEST_SANITIZERS=clang-msan gives '$only'"; fi
fi

# --- The code model (docs/TESTING.md, *Code model*): non-PIE, whatever
#     the host gcc's default. A gcc that defaults to PIE is simulated (a
#     wrapper first on PATH adding -pie -fpie, which later flags override),
#     with a compiler under test that emits non-PIE code (absolute
#     relocations, R_X86_64_32): the harness must link it with -no-pie.
piedir="$out/pie-gcc"; mkdir -p "$piedir"
realgcc=$(command -v gcc)
printf '#!/bin/sh\n# Copyright (c) 2026 Lean FRO, LLC.\nexec %s -pie -fpie "$@"\n' "$realgcc" > "$piedir/gcc"
nopie="$piedir/nopie-cc"
printf '#!/bin/sh\n# Copyright (c) 2026 Lean FRO, LLC.\nexec gcc "$@" -fno-pie\n' > "$nopie"
chmod +x "$piedir/gcc" "$nopie"
if PATH="$piedir:$PATH" dt run --seeds 0:20 --size small --sanitize off --cc "$nopie" --out "$out/pie" > "$out/pie.log" 2>&1
then pass "a non-PIE compiler under test passes with a PIE-default gcc (links are -no-pie, compiles -fno-pie)"
else fail "non-PIE objects with a PIE-default gcc: $(grep -m1 -E 'R_X86_64|FAIL|failing' "$out/pie.log")"; fi

# --- Corpora. A local corpus: two in-slice programs (one with its suite's
#     expected output), one in-slice file with no main (compile-only), one
#     outside the slice; and a corpus whose expected output is wrong.
lc="$out/corpus"; mkdir -p "$lc/ok" "$lc/bad"
cat > "$lc/ok/sub.c" <<'C'
int g = 50;
int sub(int a, int b) { return a - b; }
int main(void) { int x = sub(g, 8); return x - 42; }
C
cat > "$lc/ok/print.c" <<'C'
int putchar(int c);
int t[3] = {72, 105, 10};
int main(void) { int i = 0; while (i < 3) { putchar(t[i]); i = i + 1; } return 0; }
C
printf 'Hi\n' > "$lc/ok/print.c.expected"
cat > "$lc/ok/lib.c" <<'C'
int twice(int x) { return x + x; }
C
cat > "$lc/ok/wide.c" <<'C'
long double w(long double x) { return x * 2; }
int main(void) { return (int)w(0); }
C
cp "$lc/ok/print.c" "$lc/bad/print.c"; printf 'Ho\n' > "$lc/bad/print.c.expected"
# A selected file whose main calls a function nothing defines: a link
# failure of the reference, never a compile-only pass.
mkdir -p "$lc/nolink"; printf 'int missing(int x);\nint main(void) { return missing(1); }\n' > "$lc/nolink/m.c"
# A program that reads an uninitialised local.
mkdir -p "$lc/uninit"; printf 'int main(void) { int x; int y = 0; if (y) { x = 1; } return x == 0; }\n' > "$lc/uninit/u.c"
d="$out/corpus-gcc"
if dt corpus --dir "$lc/ok" --cc gcc --out "$d" $SL > "$d.log" 2>&1 \
   && summary "$d" "d['corpora']['dir'] == {'candidates': 4, 'in_slice': 3} and d['not_in_slice'] == {'dir': 1} and d['counts'] == {'agree': 2, 'compile-only': 1}" \
   && grep -q 'dir: 3 of 4 in the slice (1 excluded by the .* slice check)' "$d.log"; then
  pass "corpus mode: 3 of 4 local files in the slice, the 1 excluded reported, 2 run and agree, 1 compile-only"
else fail "corpus mode on a local corpus: $(tail -2 "$d.log")"; fi
# The summary records each selected file's exit statuses (tests/MANIFEST,
# docs/TESTING.md): the runs of the reference's program and of the
# programs built by the compiler under test, for the cases that ran; none
# for the compile-only file (#748).
if summary "$d" "sorted((s['path'].rsplit('/', 1)[-1], s['class'], s['statuses']) for s in d['selected']) == [('lib.c', 'compile-only', {}), ('print.c', 'agree', {'ref': 0, 'cut': 0, 'cut_delivered': 0}), ('sub.c', 'agree', {'ref': 0, 'cut': 0, 'cut_delivered': 0})] and all(type(v) is int for s in d['selected'] for v in s['statuses'].values())"
then pass "corpus mode: the summary records each selected file's exit statuses (by file)"
else fail "corpus mode: the summary's statuses: $(field "$d" '[(s["class"], s.get("statuses")) for s in d["selected"]]')"; fi
# A corpus run's PASS line counts the classes: with a compile-only file it
# says so, never that every case agreed with gcc (#748).
# (In a subshell, its line captured: results=/dev/null keeps it out of
# this run's result count.)
cp_line=$(results=/dev/null corpus_pass dir "$d")
cp_want="zero failing cases: 2 agree, 1 compile-only"
if [ "$cp_line" = "PASS difftest: corpus dir: 3 of 4 in the slice (frontend check), $cp_want" ] \
   || [ "$cp_line" = "PASS difftest: corpus dir: 3 of 4 in the slice (lexical check), $cp_want" ]
then pass "corpus mode: the corpus PASS line reports the class counts, not agreement (a compile-only file is counted as one)"
else fail "corpus mode: the corpus PASS line on a corpus with a compile-only file: $cp_line"; fi
# corpus_pass refuses evidence that does not hold together: a failing
# class with failures 0, a count that is not a positive integer, and a
# summary whose tally is not the log's.
cp_bad=0
# Each edit keeps every other part of the evidence consistent, so that
# only the one check it targets can refuse it.
for edit in "del d['counts']['compile-only']; d['counts']['invalid'] = 1" "d['counts']['compile-only'] = True" \
            "d['counts']['compile-only'] = 1.0" "d['counts']['reference-rejects'] = 0" "d['corpora']['dir']['candidates'] = 5"; do
  rm -rf "$out/cp-bad"; mkdir -p "$out/cp-bad"
  # A fixture that could not be made is the failure, not a refusal.
  cp "$d.log" "$out/cp-bad.log" && py -c 'import json, sys
d = json.load(open(sys.argv[1])); exec(sys.argv[3]); json.dump(d, open(sys.argv[2], "w"))' "$d/summary.json" "$out/cp-bad/summary.json" "$edit" || cp_bad=1
  case $(results=/dev/null corpus_pass dir "$out/cp-bad") in "FAIL difftest: corpus dir with gcc exited 0 without consistent evidence"*) ;; *) cp_bad=1 ;; esac
done
# A log record that reports a failure, beside a summary of none, is
# refused too.
rm -rf "$out/cp-bad"; mkdir -p "$out/cp-bad"
{ sed 's/ tested, 0 failing / tested, 1 failing /' "$d.log" > "$out/cp-bad.log" && cp "$d/summary.json" "$out/cp-bad/summary.json" \
  && grep -qF ' tested, 1 failing ' "$out/cp-bad.log"; } || cp_bad=1
case $(results=/dev/null corpus_pass dir "$out/cp-bad") in "FAIL difftest: corpus dir with gcc exited 0 without consistent evidence"*) ;; *) cp_bad=1 ;; esac
# The three inconclusive classes are accepted and counted (a positive
# fixture), and a tally-shaped exclusion reason in the log is not read as
# the tally.
rm -rf "$out/cp-inc"; mkdir -p "$out/cp-inc"
{ echo "difftest: corpus: excluded by tests/MANIFEST: x.c: see other: 1 of 1 in the slice (a), dir: 9 of 9 in the slice (b); 9 tested, 0 failing"; cat "$d.log"; } > "$out/cp-inc.log" \
  && py -c 'import json, sys
d = json.load(open(sys.argv[1])); d["counts"] = {"interp-inconclusive": 1, "reference-rejects": 1, "uninit-dependent": 1}; json.dump(d, open(sys.argv[2], "w"))' "$d/summary.json" "$out/cp-inc/summary.json" || cp_bad=1
case $(results=/dev/null corpus_pass dir "$out/cp-inc") in
  "PASS difftest: corpus dir: 3 of 4 in the slice ("*" check), zero failing cases: 1 interp-inconclusive, 1 reference-rejects, 1 uninit-dependent") ;; *) cp_bad=1 ;; esac
# The corpus success paths print corpus_pass's line, never their own.
for cpn in c-testsuite frontend; do
  [ "$(grep -cE "^  if dt corpus --$cpn --cc gcc --out \"\\\$d\" \\\$SL > \"\\\$d\\.log\" 2>&1; then corpus_pass $cpn \"\\\$d\"\$" "$here/quick.sh")" = 1 ] || cp_bad=1
done
true \
  && ! grep -q 'all agree'' with gcc' "$here/quick.sh" || cp_bad=1
if [ "$cp_bad" = 0 ]; then pass "corpus mode: the corpus PASS line is refused for a failing class, a non-integer or zero count a tally that is not the log's and a log that reports a failure, and counts the inconclusive classes (an exclusion reason shaped like a tally aside); both corpus success paths print it"
else fail "corpus mode: corpus_pass accepted inconsistent evidence, or a corpus success path does not print its line"; fi
# A string-initialised array in a corpus: the real slice check takes it,
# the lexical fallback excludes it (corpus mode keeps the base fallback,
# never `strinit`), and the exclusion is counted and printed.
mkdir -p "$lc/str"; printf 'char a[] = "ok";\nint main(void) { return a[0] != 111 || a[2] != 0; }\n' > "$lc/str/s.c"
d="$out/corpus-str-lexical"
if dt corpus --dir "$lc/str" --cc gcc --out "$d" --slice off > "$d.log" 2>&1 \
   && summary "$d" "d['corpora']['dir'] == {'candidates': 1, 'in_slice': 0} and d['not_in_slice'] == {'dir': 1} and d['counts'] == {} and d['selected'] == []" \
   && grep -q 'dir: 0 of 1 in the slice (1 excluded by the lexical slice check)' "$d.log"; then
  pass "corpus mode: the lexical fallback excludes a string-initialised array and counts it"
else fail "corpus mode, lexical, string-initialised array: $(tail -2 "$d.log")"; fi
if [ "$real_slice" -eq 1 ]; then
  d="$out/corpus-str-real"
  if dt corpus --dir "$lc/str" --cc gcc --out "$d" $SL > "$d.log" 2>&1 \
     && summary "$d" "d['corpora']['dir'] == {'candidates': 1, 'in_slice': 1} and d['counts'] == {'agree': 1} and d['slice_check'] == 'frontend' and d['not_in_slice'] == {'dir': 0}" \
     && grep -q 'dir: 1 of 1 in the slice (0 excluded by the real slice check)' "$d.log"; then
    pass "corpus mode: the real slice check takes a string-initialised array, and it agrees"
  else fail "corpus mode, real slice check, string-initialised array: $(tail -2 "$d.log")"; fi
fi
d="$out/corpus-fault"
dt corpus --dir "$lc/ok" --cc "$fcc --fault=sub-as-add" --out "$d" $san $SL > "$d.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && summary "$d" "d['counts'].get('disagree') == 1"; then pass "corpus mode detects a fault (sub-as-add)"
else fail "corpus mode misses a fault (exit $rc)"; fi
# The failing file's statuses are in its summary entry, as in its case.
if py -c 'import glob, json, sys
d = json.load(open(sys.argv[1] + "/summary.json"))
[s] = [s for s in d["selected"] if s["class"] == "disagree"]
[m] = [json.load(open(f))["result"] for f in glob.glob(sys.argv[1] + "/cases/*/meta.json")]
st = s["statuses"]
sys.exit(0 if st == m["statuses"] and s["path"] == m["path"] and set(st) == {"ref", "cut", "cut_delivered"}
         and all(type(v) is int for v in st.values()) and st["ref"] == 0 and st["cut"] != 0 and st["cut_delivered"] != 0 else 1)' "$d" 2>/dev/null
then pass "corpus mode: a failing file's summary entry has the exit statuses its case records (the reference program's 0; nonzero for the programs built from the faulty compiler's object and by its own link)"
else fail "corpus mode: a failing file's summary entry lacks its case's statuses: $(field "$d" '[s for s in d["selected"] if s["class"] == "disagree"]')"; fi
d="$out/corpus-expected"
dt corpus --dir "$lc/bad" --cc gcc --out "$d" $san $SL > "$d.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && summary "$d" "d['counts'].get('invalid') == 1"; then pass "corpus mode checks the suite's expected output"
else fail "corpus mode ignores the suite's expected output (exit $rc)"; fi
corpora=(--dir "$lc/ok")
d="$out/corpus-nolink"
dt corpus --dir "$lc/nolink" --cc gcc --out "$d" $san $SL > "$d.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && summary "$d" "d['counts'].get('invalid') == 1"; then pass "corpus mode: a program that does not link is a failure, not compile-only"
else fail "corpus mode: an unlinkable program (exit $rc)"; fi
d="$out/corpus-uninit"
dt corpus --dir "$lc/uninit" --cc gcc --out "$d" --sanitize off $SL > "$d.log" 2>&1; rc=$?
if grep -q "uninitialised-read guard is off" "$d.log"; then skip "corpus uninitialised-read guard (no -ftrivial-auto-var-init here)"
elif [ "$rc" -eq 0 ] && summary "$d" "d['counts'] == {'uninit-dependent': 1}"; then
  pass "corpus mode: a program reading uninitialised storage is excluded (pattern vs zero init differ), not a pass"
else fail "corpus mode: uninitialised read (exit $rc): $(tail -2 "$d.log")"; fi
# A slice checker that passes its probes and then crashes must fail the
# run, not silently drop every case.
crash="$out/crash-checker"
cat > "$crash" <<'SH'
#!/bin/sh
# Copyright (c) 2026 Lean FRO, LLC.
case "$2" in
  */slice-good.c) exit 0 ;;
  */slice-bad.c) echo "$2:1:1: error: outside [slice.type]" >&2; exit 1 ;;
  *) echo "checker_quote_marker_5e1c" >&2; prlimit --pid $$ --core=1:1; kill -SEGV $$ ;;
esac
SH
chmod +x "$crash"
d="$out/corpus-crash"
dt corpus --dir "$lc/ok" --cc gcc --out "$d" --slice on --slice-check "$crash" $san > "$d.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && summary "$d" "d['counts'].get('slice-check-error') == 4" && ! grep -rq checker_quote_marker_5e1c "$d" "$d.log"
then pass "corpus mode: a crashing slice checker fails the run (4 slice-check errors, its output not exported)"
else fail "corpus mode: a crashing slice checker (exit $rc): $(tail -1 "$d.log")"; fi
d="$out/run-crash"
dt run --seeds 0:3 --size small --cc gcc --out "$d" --slice on --slice-check "$crash" --reduce $san > "$d.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && summary "$d" "d['counts'].get('slice-check-error') == 3 and d['reduced'] == []"
then pass "run: a crashing slice checker fails the run, and its cases are not reduced"
else fail "run: a crashing slice checker (exit $rc)"; fi
# Exported corpus results quote nothing from the files: a compiler
# diagnostic that quotes a source line stays in the local --raw-out
# directory, out of the log and the --out directory.
mkdir -p "$lc/quote"; printf 'int main(void) { int quoted_marker_7f3a = 0; return 0; }\n' > "$lc/quote/q.c"
d="$out/corpus-quote"; rm -rf "$out/corpus-quote-raw"
dt corpus --dir "$lc/quote" --cc "gcc -Werror=unused-variable" --out "$d" --raw-out "$out/corpus-quote-raw" $san $SL > "$d.log" 2>&1; rc=$?
if [ "$rc" -eq 1 ] && summary "$d" "d['counts'].get('cut-compile-fail') == 1" \
   && ! grep -rq quoted_marker_7f3a "$d" "$d.log" && grep -rq quoted_marker_7f3a "$out/corpus-quote-raw"
then pass "corpus mode: diagnostics quoting a corpus file stay in --raw-out, out of the log and the exported results"
else fail "corpus mode: a quoted source line is exported (exit $rc)"; fi
# The c-testsuite cache: absent (skipped), or present and verified; a
# present cache that does not verify is a failure, never a skip.
cts_state() { # CACHE-ROOT: prints absent, ok or bad
  if [ ! -e "$1/c-testsuite" ]; then echo absent
  elif BENCH_CACHE="$1" "$root/bench/fetch.sh" --verify-only c-testsuite > /dev/null 2>&1; then echo ok
  else echo bad; fi
}
cts=$(cts_state "${BENCH_CACHE:-$root/.cache/bench}")
if [ "$cts" = bad ]; then
  fail "the c-testsuite cache is present but does not verify against tests/MANIFEST (bench/fetch.sh --verify-only c-testsuite)"
elif [ "$cts" = ok ]; then
  # The pin is verified when the corpus is opened: a manifest whose
  # checksum differs from the cached tree is refused.
  sed 's/^\(fetch: \)010008bf/\1110008bf/' "$root/tests/MANIFEST" > "$out/MANIFEST-bad"
  if BENCH_MANIFEST="$out/MANIFEST-bad" dt corpus --c-testsuite --cc gcc --out "$out/cts-bad" > "$out/cts-bad.log" 2>&1; then
    fail "corpus --c-testsuite accepts a tree that does not match tests/MANIFEST"
  elif grep -q "does not verify against tests/MANIFEST" "$out/cts-bad.log"; then pass "corpus --c-testsuite verifies the pinned tree before use"
  else fail "corpus --c-testsuite with a wrong checksum: $(tail -1 "$out/cts-bad.log")"; fi
  # A case without .otags has no stated licence: the record must exclude it.
  grep -v '^exclude: .*/00001\.c ' "$root/tests/MANIFEST" > "$out/MANIFEST-otags"
  if BENCH_MANIFEST="$out/MANIFEST-otags" dt corpus --c-testsuite --cc gcc --out "$out/cts-otags" > "$out/cts-otags.log" 2>&1; then
    fail "corpus --c-testsuite runs a case with no stated licence"
  elif grep -q "cases without .otags" "$out/cts-otags.log"; then pass "corpus --c-testsuite refuses a case without .otags that the record does not exclude"
  else fail "corpus --c-testsuite without the 00001.c exclusion: $(tail -1 "$out/cts-otags.log")"; fi
  # The cases run come from the tree that was verified ($BENCH_CACHE).
  alt="$out/altcache"; rm -rf "$alt"; mkdir -p "$alt"
  cp -a "${BENCH_CACHE:-$root/.cache/bench}/c-testsuite" "$alt/"
  # The state check itself: a changed .expected in a present cache is
  # "bad", an empty cache root "absent".
  cp -a "$alt" "$alt-bad"
  f=$(ls "$alt-bad"/c-testsuite/unpacked/c-testsuite-*/tests/single-exec/00107.c.expected)
  printf 'changed\n' >> "$f"
  mkdir -p "$alt-empty"
  if [ "$(cts_state "$alt-bad")" = bad ] && [ "$(cts_state "$alt-empty")" = absent ] && [ "$(cts_state "$alt")" = ok ]
  then pass "a present c-testsuite cache that does not verify fails (not skipped); an absent one is skipped"
  else fail "c-testsuite cache states: $(cts_state "$alt-bad") / $(cts_state "$alt-empty") / $(cts_state "$alt")"; fi
  rm -rf "$alt-bad" "$alt-empty"
  d="$out/cts-alt"
  if BENCH_CACHE="$alt" dt corpus --c-testsuite --cc gcc --out "$d" --sanitize off --no-init-guard $SL > "$d.log" 2>&1 \
     && summary "$d" "d['selected'] and all(s['path'].startswith('$alt/') for s in d['selected'])"
  then pass "corpus --c-testsuite reads the cases from the cache it verified (BENCH_CACHE)"
  else fail "corpus --c-testsuite with BENCH_CACHE: $(tail -1 "$d.log")"; fi
  rm -rf "$alt"
  corpora+=(--c-testsuite)
  d="$out/c-testsuite-gcc"
  if dt corpus --c-testsuite --cc gcc --out "$d" $SL > "$d.log" 2>&1; then corpus_pass c-testsuite "$d"
  else rc=$?; fail "c-testsuite with gcc: $(log_reasons "$d.log" "$corpus_drop") (the step's exit status $rc)"; fi
else skip "c-testsuite corpus not fetched (bench/fetch.sh c-testsuite)"; fi
if [ -d "$root/.lake/packages/LeanCFrontend/tests" ]; then
  corpora+=(--frontend)
  sed 's/^\(file: \)d40d691b/\1e40d691b/' "$root/tests/MANIFEST" > "$out/MANIFEST-fe-bad"
  if BENCH_MANIFEST="$out/MANIFEST-fe-bad" dt corpus --frontend --cc gcc --out "$out/fe-bad" > "$out/fe-bad.log" 2>&1; then
    fail "corpus --frontend accepts a file whose checksum differs from tests/MANIFEST"
  elif grep -q "tests/MANIFEST records" "$out/fe-bad.log"; then pass "corpus --frontend verifies the pin and the recorded checksums"
  else fail "corpus --frontend with a wrong checksum: $(tail -1 "$out/fe-bad.log")"; fi
  d="$out/frontend-gcc"
  if dt corpus --frontend --cc gcc --out "$d" $SL > "$d.log" 2>&1; then corpus_pass frontend "$d"
  else rc=$?; fail "frontend corpus with gcc: $(log_reasons "$d.log" "$corpus_drop") (the step's exit status $rc)"; fi
else skip "frontend corpus (lean-c-frontend is not a dependency of this checkout)"; fi

# --- The compiler under test.
if [ "$prc" -eq 3 ]; then skip "lean-cc does not compile C yet ($probe)"
elif [ "$prc" -eq 4 ]; then
  skip "lean-cc has the frontend and slice check but no code generation yet (generated programs checked with the real slice check above)"
elif [ "$prc" -ne 0 ]; then fail "compiler under test cannot compile a trivial program: $probe"
else
  d="$out/cut"
  if dtc run --seeds "$SEEDS" --cc "$cut" --out "$d" --reduce --reduce-max 1 $SL > "$d.log" 2>&1; then pass "$cut vs gcc -O0: $nseeds seeds, zero disagreements"
  else fail "$cut vs gcc -O0: $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -5) (cases in $d/cases)"; fi
  d="$out/cut-ints"
  if dtc run --seeds "$SEEDS" --features +ints --cc "$cut" --out "$d" --reduce --reduce-max 1 $SL > "$d.log" 2>&1
  then pass "$cut vs gcc -O0, the integer types (+ints): $nseeds seeds, zero disagreements"
  else fail "$cut vs gcc -O0 (+ints): $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -5) (cases in $d/cases)"; fi
  d="$out/cut-loops"
  if dtc run --seeds "$SEEDS" --features +loops --cc "$cut" --out "$d" --reduce --reduce-max 1 $SL > "$d.log" 2>&1
  then pass "$cut vs gcc -O0, do, for, break and continue (+loops): $nseeds seeds, zero disagreements"
  else fail "$cut vs gcc -O0 (+loops): $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -5) (cases in $d/cases)"; fi
  d="$out/cut-switch"
  if dtc run --seeds "$SEEDS" --features +switch,+loops --cc "$cut" --out "$d" --reduce --reduce-max 1 $SL > "$d.log" 2>&1
  then pass "$cut vs gcc -O0, switch inside and around loops (+switch,+loops): $nseeds seeds, zero disagreements"
  else fail "$cut vs gcc -O0 (+switch,+loops): $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -5) (cases in $d/cases)"; fi
  d="$out/cut-goto"
  if dtc run --seeds "$SEEDS" --features +goto,+switch,+loops --cc "$cut" --out "$d" --reduce --reduce-max 1 $SL > "$d.log" 2>&1
  then pass "$cut vs gcc -O0, labels and goto with switch and loops (+goto,+switch,+loops): $nseeds seeds, zero disagreements"
  else fail "$cut vs gcc -O0 (+goto,+switch,+loops): $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -5) (cases in $d/cases)"; fi
  d="$out/cut-bits"
  if dtc run --seeds "$SEEDS" --features +bits,+loops,+switch --cc "$cut" --out "$d" --reduce --reduce-max 1 $SL > "$d.log" 2>&1
  then pass "$cut vs gcc -O0, the byte swaps and bit counts (+bits,+loops,+switch): $nseeds seeds, zero disagreements"
  else fail "$cut vs gcc -O0 (+bits,+loops,+switch): $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -5) (cases in $d/cases)"; fi
  d="$out/cut-memcpy"
  if dtc run --seeds "$SEEDS" --features +memcpy,+loops,+switch --cc "$cut" --out "$d" --reduce --reduce-max 1 $SL > "$d.log" 2>&1
  then pass "$cut vs gcc -O0, __builtin_memcpy (+memcpy,+loops,+switch): $nseeds seeds, zero disagreements"
  else fail "$cut vs gcc -O0 (+memcpy,+loops,+switch): $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -5) (cases in $d/cases)"; fi
  d="$out/cut-const"
  if dtc run --seeds "$SEEDS" --features +const,+loops,+switch --cc "$cut" --out "$d" --reduce --reduce-max 1 $SL > "$d.log" 2>&1
  then pass "$cut vs gcc -O0, const and restrict (+const,+loops,+switch): $nseeds seeds, zero disagreements"
  else fail "$cut vs gcc -O0 (+const,+loops,+switch): $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -5) (cases in $d/cases)"; fi
  d="$out/cut-strinit"
  # Zero disagreements, and some seeds agreeing: inconclusive seeds (an
  # interpreter that answers `unsupported`, say) are counted, not passed.
  if dtc run --seeds "$SEEDS" --features +strinit,+loops,+switch --cc "$cut" --out "$d" --reduce --reduce-max 1 $SL > "$d.log" 2>&1 \
     && agr=$(py -c 'import json, sys
d = json.load(open(sys.argv[1]))
a = d["counts"].get("agree", 0)
n = d["inconclusive"]
print(f"{a} agree, {n} inconclusive")
sys.exit(0 if a > 0 else 1)' "$d/summary.json")
  then pass "$cut vs gcc -O0, char arrays initialised from string literals (+strinit,+loops,+switch): $nseeds seeds, zero disagreements ($agr)"
  else fail "$cut vs gcc -O0 (+strinit,+loops,+switch): $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -5) (cases in $d/cases)"; fi
  d="$out/cut-fnptr"
  # Zero disagreements, and some seeds agreeing, as for +strinit.
  if dtc run --seeds "$SEEDS" --features +fnptr,+loops,+switch --cc "$cut" --out "$d" --reduce --reduce-max 1 $SL > "$d.log" 2>&1 \
     && agr=$(py -c 'import json, sys
d = json.load(open(sys.argv[1]))
a = d["counts"].get("agree", 0)
n = d["inconclusive"]
print(f"{a} agree, {n} inconclusive")
sys.exit(0 if a > 0 else 1)' "$d/summary.json")
  then pass "$cut vs gcc -O0, function pointers, parameters included (+fnptr,+loops,+switch): $nseeds seeds, zero disagreements ($agr)"
  else fail "$cut vs gcc -O0 (+fnptr,+loops,+switch): $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -5) (cases in $d/cases)"; fi
  # The pinned coverage seed (medium 5, checked above by execution markers to run
  # dt_apply and a local indirect call) must itself agree, whatever
  # $SEEDS holds: an inconclusive verdict on it does not pass.
  d="$out/cut-fnptr-m5"
  # By `dt`, which clears INTERP_UNDER_TEST, so the verdict is the
  # compiled program's against gcc's, not a configured interpreter's.
  if dt run --seeds 5:6 --features +fnptr,+loops,+switch --cc "$cut" --out "$d" $SL > "$d.log" 2>&1 \
     && py -c 'import json, sys
sys.exit(0 if json.load(open(sys.argv[1]))["counts"].get("agree", 0) == 1 else 1)' "$d/summary.json"
  then pass "$cut vs gcc -O0 agrees on the pinned function-pointer seed (medium 5, +fnptr,+loops,+switch)"
  else fail "$cut vs gcc -O0 on the pinned function-pointer seed (medium 5): $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -3) (cases in $d/cases)"; fi
  d="$out/cut-voidptr"
  if dtc run --seeds "$SEEDS" --features +voidptr,+loops,+switch --cc "$cut" --out "$d" --reduce --reduce-max 1 $SL > "$d.log" 2>&1
  then pass "$cut vs gcc -O0, void * round trips (+voidptr,+loops,+switch): $nseeds seeds, zero disagreements"
  else fail "$cut vs gcc -O0 (+voidptr,+loops,+switch): $(grep -E '^(FAIL|difftest: [0-9])' "$d.log" | head -5) (cases in $d/cases)"; fi
  d="$out/cut-corpus"
  if dtc corpus "${corpora[@]}" --cc "$cut" --out "$d" $SL > "$d.log" 2>&1; then pass "$cut on the corpora (${corpora[*]})"
  else rc=$?; fail "$cut on the corpora: $(log_reasons "$d.log" "$corpus_drop") (the step's exit status $rc)"; fi
fi
echo "difftest: $(wc -c < "$results" | tr -d ' ') results"
[ "$fails" -eq 0 ]
