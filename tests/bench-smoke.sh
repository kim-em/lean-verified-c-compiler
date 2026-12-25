#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# tests/bench-smoke.sh: offline tests of the benchmark scripts (bench/).
# Invoked by tests/run.sh; needs no network and no fetched input. The
# entry points are run as docs/BENCHMARKS.md documents them (bench/fetch.sh,
# bench/run.sh, from the repository root), against a small local manifest
# and a fake cache whose files stand in for the real inputs.
# Prints one PASS/FAIL line per test; exits non-zero if any test fails.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root" || exit 1
rel=tests/out/bench-smoke          # relative to $root, on purpose
t="$root/$rel"
rm -rf "$t"; mkdir -p "$t"
fails=0; passes=0
# Harness-owned cleanup, not the code under test's: at exit, every
# fixture sleeper still running is killed, whether or not its PID file
# survived (several fixtures reuse one). A sleeper is identified by its
# command line (`sleep 300`) and by this run's token in its environment
# (inherited from here through the scripts and stubs), read through a
# pidfd opened first, so another session's process, or a reused PID, is
# left alone. The sleepers also end on their own.
VCC_BENCH_SMOKE_TOKEN="$$.$RANDOM.$RANDOM.$(date +%s%N)"; export VCC_BENCH_SMOKE_TOKEN
sweep() {  # a pidfd per process, opened before it is validated and signalled through, so a reused PID is never signalled
  python3 -I -c '
import os, signal, sys
tok = ("VCC_BENCH_SMOKE_TOKEN=" + sys.argv[1]).encode()
for d in os.listdir("/proc"):
    if not d.isdigit():
        continue
    try:
        fd = os.pidfd_open(int(d))
    except OSError:
        continue
    try:
        if os.stat(f"/proc/{d}").st_uid != os.getuid():
            continue
        with open(f"/proc/{d}/cmdline", "rb") as f:
            cmd = f.read()
        with open(f"/proc/{d}/environ", "rb") as f:
            env = f.read().split(b"\0")
        # Still alive after the reads (signal 0 through the pidfd), so the
        # /proc entry read was its own: its PID cannot have been reused.
        signal.pidfd_send_signal(fd, 0)
        if cmd == b"sleep\0" + b"300\0" and tok in env:
            signal.pidfd_send_signal(fd, signal.SIGKILL)
    except OSError:
        pass
    finally:
        os.close(fd)
' "$VCC_BENCH_SMOKE_TOKEN" 2>/dev/null
  return 0
}
trap sweep EXIT
# The completion trailer tests/run.sh checks (#649): each result line adds
# a byte to this file (from a subshell too), and the last line printed is
# "bench: N results", N the number of result lines (each one line: a
# message's newlines become spaces).
results="$t/results.count"; : > "$results"
pass() { printf . >> "$results"; passes=$((passes+1)); printf 'PASS bench: %s\n' "${1//$'\n'/ }"; }
fail() { printf . >> "$results"; fails=$((fails+1)); printf 'FAIL bench: %s\n' "${1//$'\n'/ }"; }
skip() { printf . >> "$results"; printf 'SKIP bench: %s\n' "${1//$'\n'/ }"; }
# has GREP-ARGS: grep -q of standard input that reads all of it (#58).
# Under pipefail, `PRODUCER | grep -q` fails with the producer's SIGPIPE
# (exit 141) when grep stops at a match while the producer still writes.
has() { local r; grep -q "$@"; r=$?; cat > /dev/null; return $r; }
py() { python3 -I "$@"; }
json_has() { # file python-expression-over-d
  py -c 'import json,sys
d = json.load(open(sys.argv[1]))
sys.exit(0 if eval(sys.argv[2]) else 1)' "$1" "$2"
}

# --- Entry points are executable (in the checkout and in git's index).
for f in bench/fetch.sh bench/run.sh tests/run.sh tests/bench-smoke.sh tests/difftest/quick.sh tests/abi/quick.sh \
         scripts/audit.sh scripts/audit-selftest.sh scripts/check-axioms.sh scripts/codegen-baseline.sh; do
  mode=$(git ls-files -s -- "$f" 2>/dev/null | cut -d' ' -f1)
  if [ -x "$f" ] && { [ -z "$mode" ] || [ "$mode" == 100755 ]; }; then pass "$f is executable"
  else fail "$f is not executable (mode ${mode:-?})"; fi
done

# --- A local manifest and cache, already populated with the right
#     checksums, so fetch.sh never downloads (the URLs are unreachable on
#     purpose). [demo] has a plain file and an archive. The records the
#     run.sh tests use ([coremark], [benchmarksgame], [sqlite]) hold fake
#     inputs at the real workloads' paths: a one-line "sqlite3.c" for the
#     compile-time experiment, an "nbody" program with its "reference
#     output", and a fake CoreMark printing CoreMark-style output;
#     $FAKE_COREMARK selects a fault in the performance run (seeds 0,0,0x66)
#     or the validation run (seeds 0x3415,0x3415,0x66). [embench-iot],
#     [lua] and the library workloads' records are empty, so those
#     workloads fail on missing sources.
mkdir -p "$t/src/pkg" "$t/cache/demo"
printf 'int demo(void) { return 1; }\n' > "$t/src/pkg/a.c"
printf '#define DEMO 1\n' > "$t/src/pkg/b.h"
tar -czf "$t/cache/demo/demo.tar.gz" -C "$t/src" pkg
printf 'plain\n' > "$t/cache/demo/plain.txt"
sha() { sha256sum "$1" | cut -c1-64; }
mkdir -p "$t/src/sq/sqlite-amalgamation-3550000" "$t/src/bg/nbody" \
         "$t/cache/sqlite" "$t/cache/benchmarksgame" "$t/cache/coremark/posix" "$t/bin"
printf 'int sqlite3_fake(void) { return 3; }\n' > "$t/src/sq/sqlite-amalgamation-3550000/sqlite3.c"
tar -czf "$t/cache/sqlite/sq.tar.gz" -C "$t/src/sq" sqlite-amalgamation-3550000
printf '#include <stdio.h>\nint main(void) { puts("nbody"); return 0; }\n' \
  > "$t/src/bg/nbody/nbody.gcc"
tar -czf "$t/cache/benchmarksgame/bg.tar.gz" -C "$t/src/bg" nbody
printf 'nbody\n' > "$t/cache/benchmarksgame/nbody-output.txt"
cm_files="core_list_join.c core_matrix.c core_state.c core_util.c posix/core_portme.c"
for f in $cm_files; do
  printf 'int fake_%s;\n' "$(basename "$f" .c)" > "$t/cache/coremark/$f"
done
cat > "$t/cache/coremark/core_main.c" <<'EOF2'
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
int main(int argc, char **argv) {
  const char *m = getenv("FAKE_COREMARK");
  if (m == NULL) m = "ok";
  int val = argc > 1 && strcmp(argv[1], "0x3415") == 0;
  long its = argc > 4 ? atol(argv[4]) : 0;
  int is = strcmp(m, "all-short") == 0;
  int shrt = is || (!strcmp(m, "perf-short") && !val) || (!strcmp(m, "val-short") && val);
  int crc = (!strcmp(m, "perf-crc") && !val) || (!strcmp(m, "val-crc") && val);
  printf("2K %s run parameters for coremark.\nCoreMark Size    : 666\n",
         val ? "validation" : "performance");
  if (shrt) printf("ERROR! Must execute for at least 10 secs for a valid result!\n");
  printf("Iterations       : %ld\n", its);
  if (crc) printf("[0]ERROR! list crc 0x0000 - should be 0xe714\n");
  printf("[0]crclist       : 0xe714\n");
  printf("[0]crcfinal      : %s\n", its == 20000 ? "0x382f" : "0x65c5");
  if (shrt || crc) printf("Errors detected\n");
  else printf("Correct operation validated. See README.md for run and reporting rules.\n");
  return 0;
}
EOF2
gen_manifest() { # output-file: a manifest pinning the cache's current contents
  local c="$t/cache" f
  {
    cat <<EOF
[demo]
kind: bench
upstream: https://example.invalid/
fetch: $(sha "$c/demo/plain.txt") plain.txt https://example.invalid/plain.txt
fetch: $(sha "$c/demo/demo.tar.gz") demo.tar.gz https://example.invalid/demo.tar.gz
unpack: demo.tar.gz
select: $(sha "$t/src/pkg/a.c") pkg/a.c

[demotool]
kind: tool
fetch: $(printf x | sha256sum | cut -c1-64) LICENSE https://example.invalid/LICENSE

[sqlite]
kind: bench
fetch: $(sha "$c/sqlite/sq.tar.gz") sq.tar.gz https://example.invalid/sq.tar.gz
unpack: sq.tar.gz

[benchmarksgame]
kind: bench
fetch: $(sha "$c/benchmarksgame/bg.tar.gz") bg.tar.gz https://example.invalid/bg.tar.gz
fetch: $(sha "$c/benchmarksgame/nbody-output.txt") nbody-output.txt https://example.invalid/nbody-output.txt
unpack: bg.tar.gz

[coremark]
kind: bench
EOF
    for f in core_main.c $cm_files; do
      echo "fetch: $(sha "$c/coremark/$f") $f https://example.invalid/$f"
    done
    printf '\n[embench-iot]\nkind: bench\n\n[lua]\nkind: bench\n'
    for f in b-con-crypto wjcryptlib tiny-aes sha-2 branchless-utf8 zlib; do printf '\n[%s]\nkind: bench\n' "$f"; done
  } > "$1"
}
gen_manifest "$t/MANIFEST"
export BENCH_MANIFEST="$t/MANIFEST" BENCH_CACHE="$rel/cache"

# A stand-in curl for the tests that must not download: it logs each call
# to $NONET_LOG and fails (as for a host it cannot resolve), unless
# NONET_SERVE names a file, which it writes to its -o file; with
# NONET_WAIT, it first waits for that file to exist.
mkdir -p "$t/nonet"
printf '#!/usr/bin/env bash\nprintf "%%s\\n" "$*" >> "$NONET_LOG"\nif [ -n "${NONET_WAIT:-}" ]; then while [ ! -e "$NONET_WAIT" ]; do sleep 0.05; done; fi\n[ -n "${NONET_SERVE:-}" ] || exit 6\nprev=; for a in "$@"; do [ "$prev" = -o ] && cp -- "$NONET_SERVE" "$a"; prev=$a; done; exit 0\n' > "$t/nonet/curl"
chmod +x "$t/nonet/curl"
bench/fetch.sh --help | has "verify-only" && pass "fetch.sh --help" || fail "fetch.sh --help"
bench/fetch.sh > "$t/fetch.log" 2>&1 && pass "fetch.sh unpacks a cached record offline" \
  || { fail "fetch.sh (offline)"; cat "$t/fetch.log"; }
bench/fetch.sh --verify-only > /dev/null 2>&1 && pass "fetch.sh --verify-only on a good cache" \
  || fail "fetch.sh --verify-only on a good cache"
# A record of kind tool (never in this cache) is skipped unless named.
if bench/fetch.sh --verify-only demotool > "$t/v.log" 2>&1; then fail "fetch.sh --verify-only demotool must refuse (not cached)"
elif grep -q "demotool: not in the cache" "$t/v.log"; then pass "fetch.sh processes a tool record when named"
else fail "fetch.sh demotool: wrong diagnostic: $(tail -1 "$t/v.log")"; fi
rm -rf "$t/cache/demotool"
for k in '' 'kind: other' 'kind: bench
kind: bench'; do
  printf '[demo]\n%s\nupstream: https://example.invalid/\n' "$k" > "$t/BADKIND"
  if BENCH_MANIFEST="$t/BADKIND" bench/fetch.sh --verify-only > "$t/v.log" 2>&1; then fail "record with kind '${k//$'\n'/;}' accepted"
  elif grep -q "needs exactly one 'kind: bench' or 'kind: tool'" "$t/v.log"; then pass "record with kind '${k//$'\n'/;}' refused"
  else fail "record with kind '${k//$'\n'/;}': wrong diagnostic: $(tail -1 "$t/v.log")"; fi
done
u="$t/cache/demo/unpacked/pkg"
expect_refused() { # description
  if bench/fetch.sh --verify-only > "$t/v.log" 2>&1; then fail "$1 not detected"
  elif grep -q "differs from its verified archives\|checksum mismatch\|missing or corrupt\|unexpected file" "$t/v.log"; then pass "$1 detected"
  else fail "$1: wrong diagnostic: $(tail -1 "$t/v.log")"; fi
  bench/fetch.sh > /dev/null 2>&1   # repair from the (verified) archive
}
# An unpacked file that no select line names: only re-verification
# against the archive can notice the edit.
printf '#define DEMO 2\n' > "$u/b.h";     expect_refused "edited extracted header (archive unchanged)"
printf 'x\n' >> "$u/a.c";                 expect_refused "edited extracted source (archive unchanged)"
printf 'int x;\n' > "$u/planted.h";       expect_refused "file added to an extracted tree"
rm -f "$u/b.h";                           expect_refused "file removed from an extracted tree"
bench/fetch.sh --verify-only > /dev/null 2>&1 && grep -q "DEMO 1" "$u/b.h" \
  && pass "fetch.sh re-extracts a modified tree" || fail "fetch.sh repair"
cp "$t/cache/demo/demo.tar.gz" "$t/good.tar.gz"; printf 'x' >> "$t/cache/demo/demo.tar.gz"
expect_refused "corrupted archive"
cp "$t/good.tar.gz" "$t/cache/demo/demo.tar.gz"
# A stray file beside the fetched files (a directory the compiler sees).
printf '#error stale\n' > "$t/cache/demo/stdio.h"
expect_refused "unexpected file in a record directory"; rm -f "$t/cache/demo/stdio.h"
# An extracted file's execute bit is compared too (#1610): diff -rq
# compares no mode, so an executable that lost its bit (or a file that
# gained one) passed, and a fetch kept it. [xdemo] has one of each.
xc="$t/xcache"; mkdir -p "$t/src/x/xpkg" "$xc/xdemo"
printf '#!/bin/sh\necho x\n' > "$t/src/x/xpkg/run.sh"; chmod 755 "$t/src/x/xpkg/run.sh"
printf 'x\n' > "$t/src/x/xpkg/data.txt"; chmod 644 "$t/src/x/xpkg/data.txt"
tar -czf "$xc/xdemo/x.tar.gz" -C "$t/src/x" xpkg
printf '[xdemo]\nkind: bench\nfetch: %s x.tar.gz https://example.invalid/x.tar.gz\nunpack: x.tar.gz\n' "$(sha "$xc/xdemo/x.tar.gz")" > "$t/XMANIFEST"
xu="$xc/xdemo/unpacked/xpkg"
obit() { stat -c %A -- "$1" | cut -c4; }   # the owner's execute bit, x or -, whoever runs this
if BENCH_CACHE="$xc" BENCH_MANIFEST="$t/XMANIFEST" bench/fetch.sh xdemo > "$t/v.log" 2>&1 && [ "$(obit "$xu/run.sh")" = x ]; then
  for xcase in "u-x run.sh" "u+x data.txt"; do
    chmod 755 "$xu/run.sh"; chmod 644 "$xu/data.txt"   # one change at a time
    chmod "${xcase% *}" "$xu/${xcase#* }"
    if BENCH_CACHE="$xc" BENCH_MANIFEST="$t/XMANIFEST" bench/fetch.sh --verify-only xdemo > "$t/v.log" 2>&1; then
      fail "fetch.sh --verify-only accepts an extracted file whose execute bit changed (chmod $xcase)"
    elif grep -q "xdemo: unpacked tree differs from its verified archives" "$t/v.log" \
         && grep -q "the files executable by their owner differ" "$t/v.log"; then
      pass "fetch.sh --verify-only refuses an extracted file whose execute bit changed (chmod $xcase)"
    else fail "fetch.sh --verify-only, chmod $xcase: wrong diagnostic: $(tail -1 "$t/v.log")"; fi
    if BENCH_CACHE="$xc" BENCH_MANIFEST="$t/XMANIFEST" bench/fetch.sh xdemo > "$t/v.log" 2>&1 \
       && [ "$(obit "$xu/run.sh")" = x ] && [ "$(obit "$xu/data.txt")" = - ] \
       && BENCH_CACHE="$xc" BENCH_MANIFEST="$t/XMANIFEST" bench/fetch.sh --verify-only xdemo > /dev/null 2>&1; then
      pass "fetch.sh re-extracts a tree whose execute bit changed (chmod $xcase)"
    else fail "fetch.sh after chmod $xcase: $(tail -1 "$t/v.log")"; fi
  done
  # A relative cache path beginning with "-" is no expression to the
  # listings' find.
  rm -rf -- "$t/-dcache"; cp -r -- "$xc" "$t/-dcache"
  if (cd "$t" && BENCH_CACHE=-dcache BENCH_MANIFEST="$t/XMANIFEST" "$root/bench/fetch.sh" --verify-only xdemo) > "$t/v.log" 2>&1 \
     && [ "$(tail -1 "$t/v.log")" = "fetch.sh: all checksums verified" ]; then
    pass "fetch.sh --verify-only on a relative cache path beginning with -"
  else fail "fetch.sh --verify-only, cache -dcache: $(tail -1 "$t/v.log")"; fi
  rm -rf -- "$t/-dcache"
  # A listing of executable files, or their comparison, that fails is a
  # refusal, not a difference, with --verify-only and for a fetch (which
  # then keeps the cached tree, the same directory, and leaves no
  # scratch): stand-ins for find (given -u+x), sort (given -z) and cmp,
  # each doing the real tool's work first, then failing at its Nth such
  # call (the listing of the fresh tree is the first, of the cached tree
  # the second; the count shows the earlier one succeeded).
  mkdir -p "$t/xfail"
  for xf in "find -u+x 1 1 cannot list the files executable by their owner" \
            "find -u+x 2 1 cannot list the files executable by their owner" \
            "sort -z 1 1 cannot list the files executable by their owner" \
            "sort -z 2 1 cannot list the files executable by their owner" \
            "cmp x.cached 1 2 cannot compare the lists of files executable by their owner"; do
    read -r xt xa xn xs xd <<< "$xf"
    for vo in --verify-only ""; do
      rm -f -- "$t/xfail/find" "$t/xfail/sort" "$t/xfail/cmp" "$t/xfail/n"
      printf '#!/usr/bin/env bash\nr=0; %q "$@" || r=$?\ncase " $* " in *"%s"*) n=$(( $(cat %q 2> /dev/null || echo 0) + 1 )); echo "$n" > %q; [ "$n" != %s ] || exit %s ;; esac\nexit "$r"\n' \
        "$(command -v "$xt")" "$xa" "$t/xfail/n" "$t/xfail/n" "$xn" "$xs" > "$t/xfail/$xt"; chmod +x "$t/xfail/$xt"
      xi=$(stat -c %i -- "$xc/xdemo/unpacked")
      if PATH="$t/xfail:$PATH" BENCH_CACHE="$xc" BENCH_MANIFEST="$t/XMANIFEST" bench/fetch.sh $vo xdemo > "$t/v.log" 2>&1; then
        fail "fetch.sh ${vo:-(fetch)} accepts a tree whose listing of executable files failed ($xt $xa, call $xn)"
      elif [[ "$(tail -1 "$t/v.log")" == "fetch.sh: error: $xd"* ]] && [ "$(cat "$t/xfail/n")" = "$xn" ] \
           && [ "$(stat -c %i -- "$xc/xdemo/unpacked")" = "$xi" ] && ! compgen -G "$xc/.tmp.*" > /dev/null; then
        pass "fetch.sh ${vo:-(fetch)} refuses a tree whose listing of executable files failed ($xt $xa, call $xn, status $xs)"
      else fail "fetch.sh ${vo:-(fetch)}, failing $xt (call $xn): wrong outcome: $(tail -1 "$t/v.log"), calls $(cat "$t/xfail/n" 2>&1)"; fi
    done
  done
  rm -rf -- "$t/xfail"
else fail "fetch.sh, xdemo: $(tail -1 "$t/v.log")"; fi
rm -rf -- "$xc"
bench/fetch.sh --verify-only > /dev/null 2>&1 && pass "fetch.sh --verify-only after removing the stray file" \
  || fail "fetch.sh after removing the stray file"
# The archivers' option variables are not honoured (#1610). env_ignored
# DESC SRC MANIFEST RECORD CHECK ASSIGNMENT: in a cache of its own, holding
# only SRC's fetched files of RECORD (no unpacked tree), a fetch and then
# --verify-only, both offline, each with ASSIGNMENT in its environment, print
# an ok line and fetch.sh's last success line, and CHECK holds of the tree
# extracted. Without the unset (or the C locale), each assignment below
# loses, moves or renames a member (the tree is then wrong), or makes a
# listing or an extraction fail (a refusal).
env_ignored() {
  local d=$1 src=$2 man=$3 rec=$4 chk=$5 as=$6 oc="$t/envcache" f
  rm -rf -- "$oc"; mkdir -p -- "$oc/$rec"
  for f in "$src/$rec"/*; do if [ -f "$f" ]; then cp -- "$f" "$oc/$rec/"; fi; done
  rm -f -- "$t/envnonet.log"
  if env "$as" PATH="$t/nonet:$PATH" NONET_LOG="$t/envnonet.log" BENCH_CACHE="$oc" BENCH_MANIFEST="$man" \
       bench/fetch.sh "$rec" > "$t/e1.log" 2>&1 \
     && grep -q "^  ok: " "$t/e1.log" && [ "$(tail -1 "$t/e1.log")" = "fetch.sh: all checksums verified" ] \
     && "$chk" "$oc/$rec/unpacked" && [ ! -e "$t/envnonet.log" ]; then
    if env "$as" PATH="$t/nonet:$PATH" NONET_LOG="$t/envnonet.log" BENCH_CACHE="$oc" BENCH_MANIFEST="$man" \
         bench/fetch.sh --verify-only "$rec" > "$t/e2.log" 2>&1 \
       && grep -q "^  ok: " "$t/e2.log" && [ "$(tail -1 "$t/e2.log")" = "fetch.sh: all checksums verified" ] \
       && "$chk" "$oc/$rec/unpacked" && [ ! -e "$t/envnonet.log" ]; then
      pass "fetch.sh ignores an inherited $as ($d), for a fetch and with --verify-only"
    else fail "fetch.sh --verify-only, inherited $as: $(tail -1 "$t/e2.log")"; fi
  else fail "fetch.sh, inherited $as: $(tail -1 "$t/e1.log")"; fi
  rm -rf -- "$oc"
}
demo_whole() { cmp -s "$t/src/pkg/a.c" "$1/pkg/a.c" && cmp -s "$t/src/pkg/b.h" "$1/pkg/b.h"; }
env_ignored "tar would leave pkg/b.h out" "$t/cache" "$t/MANIFEST" demo demo_whole TAR_OPTIONS=--exclude=pkg/b.h
env_ignored "gzip, run by tar, would refuse the option" "$t/cache" "$t/MANIFEST" demo demo_whole GZIP=--bogus
# locale_of CHARMAP: an installed locale whose character map is CHARMAP
# (none: empty), or status 2 where the probe failed (locale -a, or a
# locale charmap, failed, and no locale was found).
locale_of() {
  local l ls m bad=0
  ls=$(locale -a 2> /dev/null) || return 2
  for l in $ls; do
    if m=$(LC_ALL=$l locale charmap 2> /dev/null); then
      if [ "$m" = "$1" ]; then printf '%s\n' "$l"; return 0; fi
    else bad=1; fi
  done
  return $((bad * 2))
}
# GNU tar extracts under C whatever locale the caller has (#1610): a pax
# archive's UTF-8 name keeps its bytes, where an ISO-8859-1 locale would
# make e acute the single byte 0xe9. (Skipped where no ISO-8859-1 locale,
# the one this test uses, is installed.)
lc_rc=0; lc_=$(locale_of ISO-8859-1) || lc_rc=$?
if [ "$lc_rc" != 0 ]; then fail "fetch.sh extracts a pax name under C: the locale probe failed"
elif [ -z "$lc_" ]; then skip "fetch.sh extracts a pax name under C (no ISO-8859-1 locale here)"
else
  ptc="$t/ptcache"; mkdir -p "$ptc/ptdemo"
  python3 -I -c 'import io, sys, tarfile
with tarfile.open(sys.argv[1], "w:gz", format=tarfile.PAX_FORMAT) as t:
    d = tarfile.TarInfo("pkg"); d.type, d.mode = tarfile.DIRTYPE, 0o755; t.addfile(d)
    b = b"int p;\n"; i = tarfile.TarInfo("pkg/caf\u00e9.c"); i.size, i.mode = len(b), 0o644
    t.addfile(i, io.BytesIO(b))' "$ptc/ptdemo/p.tar.gz"
  printf '[ptdemo]\nkind: bench\nfetch: %s p.tar.gz https://example.invalid/p.tar.gz\nunpack: p.tar.gz\n' "$(sha "$ptc/ptdemo/p.tar.gz")" > "$t/PTMANIFEST"
  ptdemo_c() { [ "$(cd -- "$1/pkg" && printf '%s\n' *)" = "$(printf 'caf\303\251.c')" ]; }
  env_ignored "tar would convert the name" "$ptc" "$t/PTMANIFEST" ptdemo ptdemo_c "LC_ALL=$lc_"
  rm -rf -- "$ptc"
fi
# A scan whose find fails is a refusal, whatever it listed first (#1488):
# a find that cannot read a directory (one searchable but not readable,
# say) reports an error and exits non-zero, having listed only what it
# could. The stand-in lists the record's directory in full, as the real
# find does, then exits 1, so the record is refused for find's status
# alone, whoever runs this. Both with --verify-only and for a fetch, which
# scans with the record's lock held. (It fails the scan's find only, the
# one given -mindepth: the comparison's listings of executable files run
# the real find's way.)
if mkdir -p "$t/findfail" \
   && printf '#!/usr/bin/env bash\nr=0; %q "$@" || r=$?\ncase " $* " in *" -mindepth "*) exit 1 ;; esac\nexit "$r"\n' "$(command -v find)" > "$t/findfail/find" \
   && chmod +x "$t/findfail/find"; then
  for vo in --verify-only ""; do
    if PATH="$t/findfail:$PATH" bench/fetch.sh $vo demo > "$t/v.log" 2>&1; then fail "fetch.sh ${vo:-(fetch)} must refuse a record whose scan's find fails"
    elif grep -q "demo: find could not list the record directory" "$t/v.log" && ! grep -q "all checksums verified" "$t/v.log"; then
      pass "fetch.sh ${vo:-(fetch)} refuses a record whose scan's find fails after listing it"
    else fail "fetch.sh ${vo:-(fetch)}, failing find: wrong diagnostic: $(tail -1 "$t/v.log")"; fi
  done
else fail "fetch.sh, failing find: the stand-in could not be made"; fi
bench/fetch.sh --verify-only demo > /dev/null 2>&1 && pass "fetch.sh --verify-only after the failing find (the cache unchanged)" \
  || fail "fetch.sh --verify-only after the failing find"
# The other listings fetch.sh reads through a process substitution and
# takes the status of are checked the same way (#1577): list_safe_tar's
# two listings, list_safe_zip's two, and the manifest's two record lists. A stand-in for
# TOOL runs the real one; at its FAIL_CALLth call whose arguments start
# with FAIL_MATCH (each counted in FAIL_COUNT), if the real one exited 0
# (so the listing it printed is complete), it records the injection in
# FAIL_COUNT.injected and exits 3 (not 1, which a diagnostic could have
# fixed): only its status says it failed.
# Otherwise it exits as the real one did. Each run has a scratch of its
# own (TMPDIR, and the cache's .tmp.* for a fetch), which the refusal must
# leave empty; the diagnostic is matched as fetch.sh's whole last line.
# (Any cache scratch left is removed after the check, so that a leak
# fails only its own test.)
abs_tool() { # TOOL: its path, absolute, as PATH names it here
  local p; p=$(command -v -- "$1") || return 1
  case "$p" in /*) printf '%s\n' "$p" ;; *) printf '%s/%s\n' "$PWD" "$p" ;; esac
}
mkfail() { # tool
  mkdir -p "$t/fail-$1" && printf '#!/usr/bin/env bash\n%q "$@"; rc=$?\ncase " $* " in " $FAIL_MATCH "*) n=$(( $(cat "$FAIL_COUNT" 2>/dev/null || echo 0) + 1 )); echo "$n" > "$FAIL_COUNT"; if [ "$n" = "$FAIL_CALL" ] && [ "$rc" = 0 ]; then : > "$FAIL_COUNT.injected"; exit 3; fi ;; esac\nexit "$rc"\n' "$(abs_tool "$1")" > "$t/fail-$1/$1" \
    && chmod +x "$t/fail-$1/$1"
}
expect_listing_refused() { # description tool match call diagnostic cache command...
  local d=$1 tool=$2 match=$3 call=$4 diag=$5 c=$6; shift 6
  local left x
  rm -f "$t/fail-count" "$t/fail-count.injected"
  [ -e "$t/ls-tmp" ] && find "$t/ls-tmp" -type d -exec chmod u+rwx {} \; 2> /dev/null; rm -rf "$t/ls-tmp"
  if ! mkdir "$t/ls-tmp" || ! mkfail "$tool"; then fail "$d: the stand-in $tool or the scratch could not be made"
  elif PATH="$t/fail-$tool:$t/nonet:$PATH" NONET_LOG="$t/nonet.log" FAIL_MATCH=$match FAIL_CALL=$call FAIL_COUNT="$t/fail-count" \
       TMPDIR="$t/ls-tmp" "$@" > "$t/v.log" 2>&1; then fail "$d: not refused"
  elif ! [ -e "$t/fail-count.injected" ]; then fail "$d: no failure was injected (call $call of $tool $match)"
  elif [ "$(tail -1 "$t/v.log")" != "fetch.sh: error: $diag" ] || grep -q "all checksums verified" "$t/v.log" || grep -q "^  ok: " "$t/v.log"; then
    fail "$d: wrong diagnostic: $(tail -1 "$t/v.log")"
  elif ! left=$(ls -A -- "$t/ls-tmp"); then fail "$d: its TMPDIR could not be listed"
  else
    for x in "$c"/.tmp.*; do [ -e "$x" ] && left+=" $x"; done
    if [ -n "$left" ]; then fail "$d: scratch left behind: $left"; else pass "$d"; fi
  fi
  for x in "$c"/.tmp.*; do [ -e "$x" ] && { find "$x" -type d -exec chmod u+rwx {} \;; rm -rf "$x"; }; done
}
expect_listing_refused "fetch.sh --verify-only refuses a tar archive whose member-type listing fails" \
  tar "-tvzf" 2 "cannot list $rel/cache/demo/demo.tar.gz: tar -tvzf exited with status 3" "$t/cache" bench/fetch.sh --verify-only demo
expect_listing_refused "fetch.sh (fetch) refuses a tar archive whose member-type listing fails" \
  tar "-tvzf" 2 "cannot list $rel/cache/demo/demo.tar.gz: tar -tvzf exited with status 3" "$t/cache" bench/fetch.sh demo
expect_listing_refused "fetch.sh --verify-only refuses a tar archive whose member-path listing fails" \
  tar "-tzf" 1 "cannot list $rel/cache/demo/demo.tar.gz: tar -tzf exited with status 3" "$t/cache" bench/fetch.sh --verify-only demo
expect_listing_refused "fetch.sh refuses a manifest whose record list's producer fails" \
  cut "-f1" 1 "$t/MANIFEST: cannot list its records (the listing exited with status 3)" "$t/cache" bench/fetch.sh --verify-only demo
expect_listing_refused "fetch.sh refuses a manifest whose record list's deduplication fails" \
  awk '!seen[$0]++' 1 "$t/MANIFEST: cannot list its records (the listing exited with status 3)" "$t/cache" bench/fetch.sh --verify-only demo
expect_listing_refused "fetch.sh refuses a manifest whose bench-record list's producer fails (no record named)" \
  awk '-F\t $2 == "kind" && $3 == "bench" { print $1 }' 1 "$t/MANIFEST: cannot list its bench records (the listing exited with status 3)" "$t/cache" bench/fetch.sh --verify-only
# A record's field listing that fails, after writing all of the record's
# fields, is a refusal before the record's ok line (#1610), in both modes:
# at its first call (the check of every record's fetch lines, before any
# is processed) and at its second (the record's own, before it is
# processed); on the sound cache (where the old pipeline printed the ok
# line first), and into a fresh cache, where a fetch then fetches nothing
# and makes no lock or record directory (at the first call, no cache; at
# the second, made after every record's fetch lines were checked, an
# empty one); and an unlocked --verify-only (no lock file) is refused too.
ff_m='-F\t -v r=demo $1 == r { print $2 "\t" $3 }'
ff_d="demo: cannot list its fields (the listing exited with status 3)"
for ff_n in 1 2; do
  for vo in --verify-only ""; do
    expect_listing_refused "fetch.sh ${vo:-(fetch)} refuses a record whose field listing fails (call $ff_n)" \
      awk "$ff_m" "$ff_n" "$ff_d" "$t/cache" bench/fetch.sh $vo demo
  done
done
rm -rf -- "$t/ulcache"
if mkdir -p -- "$t/ulcache" && cp -a -- "$t/cache/demo" "$t/ulcache/" && [ -d "$t/ulcache/demo/unpacked" ] \
   && [ ! -e "$t/ulcache/.lock.demo" ]; then
  expect_listing_refused "fetch.sh --verify-only, unlocked, refuses a record whose field listing fails (call 2)" \
    awk "$ff_m" 2 "$ff_d" "$t/ulcache" env BENCH_CACHE="$t/ulcache" bench/fetch.sh --verify-only demo
else fail "fetch.sh, the unlocked field-listing fixture: its cache could not be made"; fi
rm -rf -- "$t/ulcache"
for ff_n in 1 2; do
  rm -rf -- "$t/ffcache"; rm -f -- "$t/nonet.log"
  expect_listing_refused "fetch.sh (fetch), into a fresh cache, refuses a record whose field listing fails (call $ff_n)" \
    awk "$ff_m" "$ff_n" "$ff_d" "$t/ffcache" env BENCH_CACHE="$t/ffcache" bench/fetch.sh demo
  if [ ! -e "$t/nonet.log" ] && if [ "$ff_n" = 1 ]; then [ ! -e "$t/ffcache" ]; else ff_l=$(ls -A -- "$t/ffcache") && [ -z "$ff_l" ]; fi; then
    pass "fetch.sh (fetch), a failing field listing (call $ff_n): nothing fetched, no lock or record made"
  else fail "fetch.sh (fetch), a failing field listing (call $ff_n): cache $(ls -A "$t/ffcache" 2>&1 | tr '\n' ' '), curl $(cat "$t/nonet.log" 2>&1)"; fi
done
rm -rf -- "$t/ffcache"
# Fetch lines that do not each name their own file, or are malformed, are
# refused, for every selected record, before anything is fetched or the
# cache is made, in both modes (#1610): two naming one dest (with two
# checksums each was verified in turn, the second file replacing the
# first, and the fetch printed success for a cache --verify-only then
# refused; with one checksum, still two lines for one file), one inside
# another's file, in either order, a trailing "/" (a/ beside a/file: mv
# moved the second download into the directory a/, over a/file), and,
# after a sound first line, a bad checksum, a dest with a leading "/", a
# "." or ".." component, or "//", and unpacked or a path under it. (An
# empty dest cannot be written: the line's words are split at spaces.) A
# stand-in curl serves each URL's own bytes, and a stand-in flock runs
# the real one, each logging its calls. With --verify-only the cache
# holds both records' locks and, where the first line's dest names a
# file, that file (so that the old per-file checks pass it and reach the
# second line); the cache, names and contents, is unchanged after.
dd_="$t/dupcache"; mkdir -p "$t/dupserve"
printf '#!/usr/bin/env bash\nprintf "%%s\\n" "$*" >> %q\nprev=; for a in "$@"; do if [ "$prev" = -o ]; then case "$*" in *example.invalid/one*) printf "one\\n" > "$a" ;; *) printf "two\\n" > "$a" ;; esac; fi; prev=$a; done\nexit 0\n' \
  "$t/dupserve.log" > "$t/dupserve/curl"
printf '#!/usr/bin/env bash\nprintf "%%s\\n" "$*" >> %q\nexec %q "$@"\n' "$t/dupflock.log" "$(command -v flock)" > "$t/dupserve/flock"
chmod +x "$t/dupserve/curl" "$t/dupserve/flock"
dd_sha1=$(printf 'one\n' | sha256sum | cut -c1-64); dd_sha2=$(printf 'two\n' | sha256sum | cut -c1-64)
dd_state() { (cd -- "$dd_" && find . | LC_ALL=C sort && find . -type f -exec sha256sum -- {} + | LC_ALL=C sort); }
if [ ! -x "$t/dupserve/curl" ] || [ ! -x "$t/dupserve/flock" ]; then fail "fetch.sh, the fetch-line fixtures: the stand-ins could not be made"
else
for ddc in "f.txt two f.txt two fetch lines name f.txt (refusing)" \
           "f.txt one f.txt two fetch lines name f.txt (refusing)" \
           "a two a/b fetch line a/b is inside a, another's file (refusing)" \
           "a/b two a fetch line a is a directory of another's path (refusing)" \
           "a/file two a/ unsafe dest 'a/'" \
           "a/ two a/file unsafe dest 'a/'" \
           "ok.txt bad b.txt bad sha256 '0123'" \
           "ok.txt two /abs unsafe dest '/abs'" \
           "ok.txt two a/./b unsafe dest 'a/./b'" \
           "ok.txt two a/../b unsafe dest 'a/../b'" \
           "ok.txt two a//b unsafe dest 'a//b'" \
           "ok.txt two unpacked dest may not be under unpacked/" \
           "ok.txt two unpacked/x dest may not be under unpacked/"; do
  read -r dd_a dd_k dd_b dd_m <<< "$ddc"
  case "$dd_k" in one) dd_s=$dd_sha1 ;; two) dd_s=$dd_sha2 ;; *) dd_s=0123 ;; esac
  printf '[okrec]\nkind: bench\nfetch: %s o.txt https://example.invalid/one\n[dupdemo]\nkind: bench\nfetch: %s %s https://example.invalid/one\nfetch: %s %s https://example.invalid/two\n' \
    "$dd_sha1" "$dd_sha1" "$dd_a" "$dd_s" "$dd_b" > "$t/DUPMANIFEST"
  for vo in --verify-only ""; do
    rm -rf -- "$dd_"; rm -f -- "$t/dupserve.log" "$t/dupflock.log"; dd_before=
    if [ -n "$vo" ]; then
      mkdir -p -- "$dd_/okrec" "$dd_/dupdemo" && printf 'one\n' > "$dd_/okrec/o.txt" && : > "$dd_/.lock.okrec" && : > "$dd_/.lock.dupdemo" \
        && case "$dd_a" in */) ;; *) mkdir -p -- "$(dirname -- "$dd_/dupdemo/$dd_a")" && printf 'one\n' > "$dd_/dupdemo/$dd_a" ;; esac \
        && dd_before=$(dd_state) || dd_before="(setup failed)"
    fi
    if PATH="$t/dupserve:$PATH" BENCH_CACHE="$dd_" BENCH_MANIFEST="$t/DUPMANIFEST" \
         bench/fetch.sh $vo okrec dupdemo > "$t/v.log" 2>&1; then
      fail "fetch.sh ${vo:-(fetch)} accepts fetch lines $dd_a and $dd_b ($dd_k)"
    elif [ "$(tail -1 "$t/v.log")" = "fetch.sh: error: dupdemo: $dd_m" ] && ! grep -q "^  ok: \|^  fetch \|^\[" "$t/v.log" \
         && [ ! -e "$t/dupserve.log" ] && [ ! -e "$t/dupflock.log" ] && [ "$dd_before" != "(setup failed)" ] \
         && { if [ -n "$vo" ]; then dd_after=$(dd_state) && [ "$dd_after" = "$dd_before" ]; else [ ! -e "$dd_" ]; fi; }; then
      pass "fetch.sh ${vo:-(fetch)} refuses fetch lines $dd_a and $dd_b ($dd_k) before fetching or locking anything"
    else fail "fetch.sh ${vo:-(fetch)}, fetch lines $dd_a and $dd_b ($dd_k): $(tail -1 "$t/v.log"), curl: $(cat -- "$t/dupserve.log" 2> /dev/null | tr '\n' ' '), flock: $(cat -- "$t/dupflock.log" 2> /dev/null | tr '\n' ' ')"; fi
  done
done
# With no record named, the bench records are selected: a bad one among
# them is refused before the sound one is fetched, and a bad tool record,
# not selected, is not refused (the sound one is fetched and verified).
dd_tool=$(printf '[badtool]\nkind: tool\nfetch: %s t.txt https://example.invalid/one\nfetch: %s t.txt https://example.invalid/two\n' "$dd_sha1" "$dd_sha2")
dd_okrec=$(printf '[okrec]\nkind: bench\nfetch: %s o.txt https://example.invalid/one\n' "$dd_sha1")
printf '%s\n%s\n[dupbench]\nkind: bench\nfetch: %s f.txt https://example.invalid/one\nfetch: %s f.txt https://example.invalid/two\n' \
  "$dd_okrec" "$dd_tool" "$dd_sha1" "$dd_sha2" > "$t/DUPMANIFEST"
rm -rf -- "$dd_"; rm -f -- "$t/dupserve.log"
if PATH="$t/dupserve:$PATH" BENCH_CACHE="$dd_" BENCH_MANIFEST="$t/DUPMANIFEST" bench/fetch.sh > "$t/v.log" 2>&1; then
  fail "fetch.sh with no record named accepts a bench record whose fetch lines name one file twice"
elif [ "$(tail -1 "$t/v.log")" = "fetch.sh: error: dupbench: two fetch lines name f.txt (refusing)" ] && [ ! -e "$t/dupserve.log" ] && [ ! -e "$dd_" ]; then
  pass "fetch.sh with no record named refuses a bad bench record before fetching the others"
else fail "fetch.sh with no record named, a bad bench record: $(tail -1 "$t/v.log"), curl: $(cat -- "$t/dupserve.log" 2> /dev/null | tr '\n' ' ')"; fi
printf '%s\n%s\n' "$dd_okrec" "$dd_tool" > "$t/DUPMANIFEST"
rm -rf -- "$dd_"; rm -f -- "$t/dupserve.log"
if PATH="$t/dupserve:$PATH" BENCH_CACHE="$dd_" BENCH_MANIFEST="$t/DUPMANIFEST" bench/fetch.sh > "$t/v.log" 2>&1 \
   && BENCH_CACHE="$dd_" BENCH_MANIFEST="$t/DUPMANIFEST" bench/fetch.sh --verify-only > "$t/v2.log" 2>&1 \
   && [ "$(tail -1 "$t/v2.log")" = "fetch.sh: all checksums verified" ] && [ "$(cat -- "$dd_/okrec/o.txt")" = one ]; then
  pass "fetch.sh with no record named leaves a bad tool record, not selected, unrefused"
else fail "fetch.sh with no record named, a bad tool record: $(tail -1 "$t/v.log") / $(tail -1 "$t/v2.log" 2>&1)"; fi
# A fetch selecting no record (a manifest of tool records, none named)
# still makes the cache, which --verify-only then finds; and a regular
# file where the cache would be is refused.
printf '[onlytool]\nkind: tool\nfetch: %s t.txt https://example.invalid/one\n' "$dd_sha1" > "$t/DUPMANIFEST"
rm -rf -- "$dd_"
if BENCH_CACHE="$dd_" BENCH_MANIFEST="$t/DUPMANIFEST" bench/fetch.sh > "$t/v.log" 2>&1 && [ -d "$dd_" ] \
   && BENCH_CACHE="$dd_" BENCH_MANIFEST="$t/DUPMANIFEST" bench/fetch.sh --verify-only > "$t/v2.log" 2>&1; then
  pass "fetch.sh selecting no record makes the cache, which --verify-only finds"
else fail "fetch.sh selecting no record: $(tail -1 "$t/v.log") / $(tail -1 "$t/v2.log" 2>&1)"; fi
rm -rf -- "$dd_"; printf 'x\n' > "$dd_"
if BENCH_CACHE="$dd_" BENCH_MANIFEST="$t/DUPMANIFEST" bench/fetch.sh > "$t/v.log" 2>&1; then
  fail "fetch.sh selecting no record accepts a regular file as its cache"
elif [ "$(tail -1 "$t/v.log")" = "fetch.sh: error: cannot make the cache $dd_" ]; then
  pass "fetch.sh selecting no record refuses a regular file as its cache"
else fail "fetch.sh, a regular file as the cache: $(tail -1 "$t/v.log")"; fi
rm -f -- "$dd_"
# A download that cannot be put in place (a directory left at its file's
# dest; a file left where its parent directory goes) is refused after it
# is verified, leaving what was there and no scratch.
for ddc in "f.txt f.txt/" "pkg/f.txt pkg"; do
  read -r dd_a dd_o <<< "$ddc"
  printf '[mvdemo]\nkind: bench\nfetch: %s %s https://example.invalid/one\n' "$dd_sha1" "$dd_a" > "$t/DUPMANIFEST"
  rm -rf -- "$dd_"; mkdir -p -- "$dd_/mvdemo"
  case "$dd_o" in */) mkdir -p -- "$dd_/mvdemo/$dd_o" && printf 'keep\n' > "$dd_/mvdemo/${dd_o}k" ;; *) printf 'keep\n' > "$dd_/mvdemo/$dd_o" ;; esac
  dd_before=$(dd_state)
  if PATH="$t/dupserve:$PATH" BENCH_CACHE="$dd_" BENCH_MANIFEST="$t/DUPMANIFEST" bench/fetch.sh mvdemo > "$t/v.log" 2>&1; then
    fail "fetch.sh installs $dd_a over $dd_o"
  elif [ "$(tail -1 "$t/v.log")" = "fetch.sh: error: cannot install https://example.invalid/one at $dd_/mvdemo/$dd_a" ] \
       && ! compgen -G "$dd_/.tmp.*" > /dev/null && [ "$(rm -f -- "$dd_/.lock.mvdemo"; dd_state)" = "$dd_before" ]; then
    pass "fetch.sh refuses to install $dd_a over $dd_o, leaving it and no scratch"
  else fail "fetch.sh, $dd_a over $dd_o: $(tail -1 "$t/v.log"), left: $(ls -A -- "$dd_" | tr '\n' ' ')"; fi
done
fi
rm -rf -- "$dd_" "$t/dupserve" "$t/DUPMANIFEST" "$t/dupserve.log" "$t/dupflock.log"
# A zip record, in a cache of its own: its listings, and a good one passes
# (so unzip's listings exit 0 on a sound archive).
zc="$t/zcache"; mkdir -p "$zc/zdemo"
python3 -I -c 'import sys, zipfile
with zipfile.ZipFile(sys.argv[1], "w") as z:
    for name, mode, data in (("pkg/", 0o40755, ""), ("pkg/z.c", 0o100644, "int z;\n")):
        i = zipfile.ZipInfo(name, (2024, 1, 1, 0, 0, 0))
        i.create_system, i.external_attr = 3, mode << 16 | (0x10 if name.endswith("/") else 0)
        z.writestr(i, data)' "$zc/zdemo/z.zip"
printf '[zdemo]\nkind: bench\nfetch: %s z.zip https://example.invalid/z.zip\nunpack: z.zip\n' "$(sha "$zc/zdemo/z.zip")" > "$t/ZMANIFEST"
# (Both runs offline, each printing the record's verdict and the final
# one, and the tree's file byte for byte as archived.)
rm -f "$t/znonet.log"
if PATH="$t/nonet:$PATH" NONET_LOG="$t/znonet.log" BENCH_CACHE="$zc" BENCH_MANIFEST="$t/ZMANIFEST" bench/fetch.sh zdemo > "$t/v.log" 2>&1 \
   && grep -qx "  ok: 1 fetched, 1 unpacked trees and 0 selected files verified" "$t/v.log" && grep -qx "fetch.sh: all checksums verified" "$t/v.log" \
   && PATH="$t/nonet:$PATH" NONET_LOG="$t/znonet.log" BENCH_CACHE="$zc" BENCH_MANIFEST="$t/ZMANIFEST" bench/fetch.sh --verify-only zdemo > "$t/v2.log" 2>&1 \
   && grep -qx "  ok: 1 fetched, 1 unpacked trees and 0 selected files verified" "$t/v2.log" && grep -qx "fetch.sh: all checksums verified" "$t/v2.log" \
   && printf 'int z;\n' | cmp -s - "$zc/zdemo/unpacked/pkg/z.c" && [ ! -e "$t/znonet.log" ]; then
  pass "fetch.sh unpacks and verifies a zip record offline"
  expect_listing_refused "fetch.sh refuses a zip archive whose member-path listing fails" \
    unzip "-Z1" 1 "cannot list $zc/zdemo/z.zip: unzip -Z1 exited with status 3" "$zc" env BENCH_CACHE="$zc" BENCH_MANIFEST="$t/ZMANIFEST" bench/fetch.sh --verify-only zdemo
  expect_listing_refused "fetch.sh refuses a zip archive whose member-type listing fails" \
    unzip "-Z -l" 1 "cannot list $zc/zdemo/z.zip: the mode listing (unzip -Z -l | sed) exited with status 3" "$zc" env BENCH_CACHE="$zc" BENCH_MANIFEST="$t/ZMANIFEST" bench/fetch.sh --verify-only zdemo
  expect_listing_refused "fetch.sh refuses a zip archive whose member-type listing's filter fails" \
    sed "-n /^[-dl?]/p" 1 "cannot list $zc/zdemo/z.zip: the mode listing (unzip -Z -l | sed) exited with status 3" "$zc" env BENCH_CACHE="$zc" BENCH_MANIFEST="$t/ZMANIFEST" bench/fetch.sh --verify-only zdemo
  # unzip's and its zipinfo mode's option variables (#1610): -j would
  # junk the paths, an unknown option would fail the listing.
  zdemo_whole() { printf 'int z;\n' | cmp -s - "$1/pkg/z.c" && [ ! -e "$1/z.c" ]; }
  env_ignored "unzip would junk the paths" "$zc" "$t/ZMANIFEST" zdemo zdemo_whole UNZIP=-j
  env_ignored "unzip would junk the paths" "$zc" "$t/ZMANIFEST" zdemo zdemo_whole UNZIPOPT=-j
  env_ignored "unzip -Z would refuse the option" "$zc" "$t/ZMANIFEST" zdemo zdemo_whole ZIPINFO=-bogus
  env_ignored "unzip -Z would refuse the option" "$zc" "$t/ZMANIFEST" zdemo zdemo_whole ZIPINFOOPT=-bogus
  # unzip decodes a name the archive does not mark UTF-8 under C,
  # whatever locale the caller has (#1610): a DOS-made archive's CP437
  # byte 0x82 (e acute) stays that byte, where a UTF-8 locale would
  # convert it. (Skipped where no UTF-8 locale is installed: there the
  # two cannot differ.)
  lc_rc=0; lc_=$(locale_of UTF-8) || lc_rc=$?
  if [ "$lc_rc" != 0 ]; then fail "fetch.sh decodes a zip name under C: the locale probe failed"
  elif [ -z "$lc_" ]; then skip "fetch.sh decodes a zip name under C (no UTF-8 locale here)"
  else
    lzc="$t/lzcache"; mkdir -p "$lzc/lzdemo"
    python3 -I -c 'import sys, zipfile
class Z(zipfile.ZipInfo):
    def _encodeFilenameFlags(self):
        return self.filename.encode("cp437"), self.flag_bits
with zipfile.ZipFile(sys.argv[1], "w") as z:
    for name, attr, data in (("pkg/", 0x10, ""), ("pkg/caf\u00e9.c", 0x20, "int l;\n")):
        i = Z(name, (2024, 1, 1, 0, 0, 0)); i.create_system, i.external_attr = 0, attr
        z.writestr(i, data)' "$lzc/lzdemo/l.zip"
    printf '[lzdemo]\nkind: bench\nfetch: %s l.zip https://example.invalid/l.zip\nunpack: l.zip\n' "$(sha "$lzc/lzdemo/l.zip")" > "$t/LZMANIFEST"
    lzdemo_c() { [ "$(cd -- "$1/pkg" && printf '%s\n' *)" = "$(printf 'caf\202.c')" ]; }
    env_ignored "unzip would convert the name" "$lzc" "$t/LZMANIFEST" lzdemo lzdemo_c "LC_ALL=$lc_"
    rm -rf -- "$lzc"
  fi
  # Every tar and unzip call, listing or extraction, and the comparison's
  # diff, run under C, whatever LC_ALL is inherited (#1610): stand-ins
  # record each call's LC_ALL and first argument, then run the real tool.
  # A first fetch (which extracts), a second (which compares the tree) and
  # --verify-only, offline, in a cache of its own: each runs tar -tvzf
  # twice, -tzf and -xzf, or unzip -Z1, -Z -l and the extraction; the
  # second and the third run diff -rq.
  lc_calls() { # TOOL SRC MANIFEST RECORD EXPECTED: the calls recorded, as "LC_ALL first-argument"
    local tool=$1 src=$2 man=$3 rec=$4 want=$5 oc="$t/lccache" f got
    rm -rf -- "$oc" "$t/lcrec"; mkdir -p -- "$oc/$rec" "$t/lcrec"
    for f in "$src/$rec"/*; do if [ -f "$f" ]; then cp -- "$f" "$oc/$rec/"; fi; done
    printf '#!/usr/bin/env bash\nprintf "%%s %%s\\n" "${LC_ALL-unset}" "$1" >> %q\nexec %q "$@"\n' \
      "$t/lcrec/log" "$(command -v "$tool")" > "$t/lcrec/$tool"; chmod +x "$t/lcrec/$tool"
    if LC_ALL=xx_XX.UTF-8 PATH="$t/lcrec:$t/nonet:$PATH" NONET_LOG="$t/lcnonet.log" BENCH_CACHE="$oc" BENCH_MANIFEST="$man" \
         bench/fetch.sh "$rec" > "$t/v.log" 2>&1 \
       && LC_ALL=xx_XX.UTF-8 PATH="$t/lcrec:$t/nonet:$PATH" NONET_LOG="$t/lcnonet.log" BENCH_CACHE="$oc" BENCH_MANIFEST="$man" \
         bench/fetch.sh "$rec" > "$t/v.log" 2>&1 \
       && [ ! -e "$t/lcnonet.log" ] && LC_ALL=xx_XX.UTF-8 PATH="$t/lcrec:$t/nonet:$PATH" NONET_LOG="$t/lcnonet.log" BENCH_CACHE="$oc" BENCH_MANIFEST="$man" \
         bench/fetch.sh --verify-only "$rec" > "$t/v2.log" 2>&1 && [ ! -e "$t/lcnonet.log" ]; then
      got=$(LC_ALL=C sort "$t/lcrec/log" | tr '\n' ';')
      if [ "$got" = "$want" ]; then pass "fetch.sh runs every $tool call under LC_ALL=C, whatever LC_ALL it inherits"
      else fail "fetch.sh's $tool calls under an inherited LC_ALL: $got"; fi
    else fail "fetch.sh, $tool calls recorded: $(tail -1 "$t/v.log") / $(tail -1 "$t/v2.log" 2>&1)"; fi
    rm -rf -- "$oc" "$t/lcrec" "$t/lcnonet.log"
  }
  lc_calls tar "$t/cache" "$t/MANIFEST" demo "$(printf 'C -tvzf;%.0s' 1 2 3 4 5 6)$(printf 'C -tzf;%.0s' 1 2 3)$(printf 'C -xzf;%.0s' 1 2 3)"
  lc_calls unzip "$zc" "$t/ZMANIFEST" zdemo "$(printf 'C -Z;%.0s' 1 2 3)$(printf 'C -Z1;%.0s' 1 2 3)$(printf 'C -q;%.0s' 1 2 3)"
  lc_calls diff "$zc" "$t/ZMANIFEST" zdemo "C -rq;C -rq;"
  # Info-ZIP reads its archive operand as a wildcard (#1610): with
  # w[1].zip and w1.zip both fetched and only w[1].zip unpacked, the tree
  # is w[1].zip's (pkg/a.c), never w1.zip's (pkg/b.c). A fetch and then
  # --verify-only, offline, in a cache of its own.
  wc_="$t/wzcache"; rm -rf -- "$wc_"; mkdir -p "$wc_/wzdemo"
  python3 -I -c 'import sys, zipfile
for path, member in ((sys.argv[1], "pkg/a.c"), (sys.argv[2], "pkg/b.c")):
    with zipfile.ZipFile(path, "w") as z:
        for name, mode, data in (("pkg/", 0o40755, ""), (member, 0o100644, "int w;\n")):
            i = zipfile.ZipInfo(name, (2024, 1, 1, 0, 0, 0))
            i.create_system, i.external_attr = 3, mode << 16 | (0x10 if name.endswith("/") else 0)
            z.writestr(i, data)' "$wc_/wzdemo/w[1].zip" "$wc_/wzdemo/w1.zip"
  printf '[wzdemo]\nkind: bench\nfetch: %s w[1].zip https://example.invalid/w1a.zip\nfetch: %s w1.zip https://example.invalid/w1b.zip\nunpack: w[1].zip\n' \
    "$(sha "$wc_/wzdemo/w[1].zip")" "$(sha "$wc_/wzdemo/w1.zip")" > "$t/WZMANIFEST"
  rm -f -- "$t/wznonet.log"
  if PATH="$t/nonet:$PATH" NONET_LOG="$t/wznonet.log" BENCH_CACHE="$wc_" BENCH_MANIFEST="$t/WZMANIFEST" bench/fetch.sh wzdemo > "$t/v.log" 2>&1 \
     && PATH="$t/nonet:$PATH" NONET_LOG="$t/wznonet.log" BENCH_CACHE="$wc_" BENCH_MANIFEST="$t/WZMANIFEST" bench/fetch.sh --verify-only wzdemo > "$t/v2.log" 2>&1 \
     && [ "$(tail -1 "$t/v2.log")" = "fetch.sh: all checksums verified" ] && [ ! -e "$t/wznonet.log" ] \
     && [ "$(cd -- "$wc_/wzdemo/unpacked/pkg" && printf '%s\n' *)" = a.c ]; then
    pass "fetch.sh unpacks the zip archive named, not one its name matches as a wildcard"
  else fail "fetch.sh, w[1].zip beside w1.zip: $(tail -1 "$t/v.log") / $(tail -1 "$t/v2.log" 2>&1); tree: $(ls "$wc_/wzdemo/unpacked/pkg" 2>&1)"; fi
  # ... and a record unpacking both, each through the scratch's link in
  # turn: the tree holds both members.
  rm -rf -- "$wc_/wzdemo/unpacked"
  printf '[wzdemo]\nkind: bench\nfetch: %s w[1].zip https://example.invalid/w1a.zip\nfetch: %s w1.zip https://example.invalid/w1b.zip\nunpack: w[1].zip\nunpack: w1.zip\n' \
    "$(sha "$wc_/wzdemo/w[1].zip")" "$(sha "$wc_/wzdemo/w1.zip")" > "$t/WZMANIFEST"
  if PATH="$t/nonet:$PATH" NONET_LOG="$t/wznonet.log" BENCH_CACHE="$wc_" BENCH_MANIFEST="$t/WZMANIFEST" bench/fetch.sh wzdemo > "$t/v.log" 2>&1 \
     && PATH="$t/nonet:$PATH" NONET_LOG="$t/wznonet.log" BENCH_CACHE="$wc_" BENCH_MANIFEST="$t/WZMANIFEST" bench/fetch.sh --verify-only wzdemo > "$t/v2.log" 2>&1 \
     && grep -qx "  ok: 2 fetched, 2 unpacked trees and 0 selected files verified" "$t/v2.log" && [ ! -e "$t/wznonet.log" ] \
     && [ "$(cd -- "$wc_/wzdemo/unpacked/pkg" && printf '%s\n' *)" = "$(printf 'a.c\nb.c')" ]; then
    pass "fetch.sh unpacks two zip archives of one record, each through the scratch's link"
  else fail "fetch.sh, two zip archives unpacked: $(tail -1 "$t/v.log") / $(tail -1 "$t/v2.log" 2>&1); tree: $(ls "$wc_/wzdemo/unpacked/pkg" 2>&1)"; fi
  rm -rf -- "$wc_"
  # A relative cache path beginning with "-" is no option to unzip.
  rm -rf -- "$t/-zcache"; cp -r -- "$zc" "$t/-zcache"
  if (cd "$t" && BENCH_CACHE=-zcache BENCH_MANIFEST="$t/ZMANIFEST" "$root/bench/fetch.sh" --verify-only zdemo) > "$t/v.log" 2>&1 \
     && [ "$(tail -1 "$t/v.log")" = "fetch.sh: all checksums verified" ]; then
    pass "fetch.sh --verify-only of a zip record on a relative cache path beginning with -"
  else fail "fetch.sh --verify-only, zip record, cache -zcache: $(tail -1 "$t/v.log")"; fi
  rm -rf -- "$t/-zcache"
else fail "fetch.sh, zip record: $(tail -1 "$t/v.log")"; fi
# The scan for unlisted files names unpacked literally, whatever the cache
# path holds (#1580): with '[x]' in it, the tree is still left to its
# comparison (not refused, file by file, as unexpected); with a '*' in it,
# a nested directory of the record whose path a glob of the cache path
# would match (x/nest/unpacked) is still scanned, so a stray file there is
# refused. (The cache is named by its path relative to the repository,
# tests/out/..., which holds no '[' or '*' of the checkout's own: the old
# glob saw only the fixture's.)
gb="$t/gl[x]"; mkdir -p "$gb" && cp -a "$t/cache/demo" "$gb/"
if BENCH_CACHE="$rel/gl[x]" bench/fetch.sh --verify-only demo > "$t/v.log" 2>&1; then pass "fetch.sh --verify-only with '[x]' in the cache path"
else fail "fetch.sh --verify-only with '[x]' in the cache path: $(tail -1 "$t/v.log")"; fi
printf '#error stale\n' > "$gb/demo/stdio.h"
if BENCH_CACHE="$rel/gl[x]" bench/fetch.sh --verify-only demo > "$t/v.log" 2>&1; then fail "fetch.sh --verify-only with '[x]' in the cache path must refuse a stray file"
elif [ "$(tail -1 "$t/v.log")" = "fetch.sh: error: demo: unexpected file in the cache: $rel/gl[x]/demo/stdio.h (not in tests/MANIFEST; remove it)" ] \
     && ! grep -q "^  ok: " "$t/v.log" && ! grep -q "all checksums verified" "$t/v.log"; then
  pass "fetch.sh --verify-only with '[x]' in the cache path refuses a stray file in the record"
else fail "fetch.sh --verify-only, '[x]' in the cache path, a stray file: wrong diagnostic: $(tail -1 "$t/v.log")"; fi
gsr="$rel/gs*" gs="$t/gs*"; mkdir -p "$gs/nest/x/nest/unpacked" && printf 'f\n' > "$gs/nest/x/nest/unpacked/f.txt"
printf '[nest]\nkind: bench\nfetch: %s x/nest/unpacked/f.txt https://example.invalid/f.txt\n' "$(sha "$gs/nest/x/nest/unpacked/f.txt")" > "$t/NMANIFEST"
if BENCH_CACHE="$gsr" BENCH_MANIFEST="$t/NMANIFEST" bench/fetch.sh --verify-only nest > "$t/v.log" 2>&1; then
  printf '#error stale\n' > "$gs/nest/x/nest/unpacked/stdio.h"
  if BENCH_CACHE="$gsr" BENCH_MANIFEST="$t/NMANIFEST" bench/fetch.sh --verify-only nest > "$t/v.log" 2>&1; then
    fail "fetch.sh --verify-only with '*' in the cache path: a stray file in x/nest/unpacked must be refused"
  elif grep -qF "unexpected file in the cache: $gsr/nest/x/nest/unpacked/stdio.h" "$t/v.log" && ! grep -q "^  ok: " "$t/v.log" \
       && ! grep -q "all checksums verified" "$t/v.log"; then
    pass "fetch.sh --verify-only with '*' in the cache path refuses a stray file in a nested directory named like unpacked"
  else fail "fetch.sh --verify-only, '*' in the cache path: wrong diagnostic: $(tail -1 "$t/v.log")"; fi
else fail "fetch.sh --verify-only with '*' in the cache path, before the stray file: $(tail -1 "$t/v.log")"; fi
# The scan runs from where fetch.sh starts, so a relative PATH entry
# never finds a program in the record's directory: a program planted in
# the record that lists nothing, named find, or named bash (the
# interpreter a find launcher names through /usr/bin/env), is itself
# refused as an unexpected file (fetch.sh starts in the repository, which
# has neither). The launcher is found through a relative PATH entry and is
# run (its log). And a record directory that cannot be read (mode 300;
# skipped for uid 0, which can usually bypass the permission) is refused
# as one find could not list, before any verdict.
pc="$rel/pcache"; printf '[pdemo]\nkind: bench\n' > "$t/PMANIFEST"
for planted in find bash; do
  rm -rf "$pc/pdemo" "$t/launch.log"
  if ! { mkdir -p "$pc/pdemo" "$rel/launch" && printf '#!/bin/sh\nexit 0\n' > "$pc/pdemo/$planted" && chmod +x "$pc/pdemo/$planted" \
         && [ -x "$pc/pdemo/$planted" ] \
         && printf '#!/usr/bin/env bash\necho run >> %q\nexec %q "$@"\n' "$t/launch.log" "$(abs_tool find)" > "$rel/launch/find" \
         && chmod +x "$rel/launch/find"; }; then
    fail "fetch.sh, a planted $planted in the record: the fixture could not be made"
  elif PATH=".:$rel/launch:$PATH" BENCH_CACHE="$pc" BENCH_MANIFEST="$t/PMANIFEST" bench/fetch.sh --verify-only pdemo > "$t/v.log" 2>&1; then
    fail "fetch.sh --verify-only must refuse a planted $planted in a record, PATH starting with '.'"
  elif grep -qF "pdemo: unexpected file in the cache: $pc/pdemo/$planted" "$t/v.log" && ! grep -q "^  ok: " "$t/v.log" \
       && ! grep -q "all checksums verified" "$t/v.log" && [ -s "$t/launch.log" ]; then
    pass "fetch.sh scans with the programs PATH names where it starts, not a planted $planted in the record"
  else fail "fetch.sh, a planted $planted in the record: wrong diagnostic: $(tail -1 "$t/v.log")"; fi
done
if [ "$(id -u)" != 0 ]; then
  mkdir -p "$pc/locked" && chmod 300 "$pc/locked"
  printf '[locked]\nkind: bench\n' > "$t/LMANIFEST"
  if BENCH_CACHE="$pc" BENCH_MANIFEST="$t/LMANIFEST" bench/fetch.sh --verify-only locked > "$t/v.log" 2>&1; then
    fail "fetch.sh --verify-only must refuse a record directory it cannot read"
  elif [ "$(tail -1 "$t/v.log")" = "fetch.sh: error: locked: find could not list the record directory $pc/locked (status 1), so a file not in $t/LMANIFEST may be hidden in it" ] \
       && ! grep -q "^  ok: " "$t/v.log" \
       && ! grep -q "all checksums verified" "$t/v.log"; then
    pass "fetch.sh --verify-only refuses a record directory it cannot read"
  else fail "fetch.sh --verify-only, a record directory it cannot read: wrong diagnostic: $(tail -1 "$t/v.log")"; fi
  chmod 700 "$pc/locked"
fi
# A refusal after an archive with restrictive directories was extracted
# leaves no scratch either: the record's first archive holds ro/ (mode
# 555), ro/hid/ (000) and ro/wx/ (300), each with a file, and its
# second's member-type listing fails (call 4 of tar -tvzf: each archive is
# listed twice). Both for a fetch and with --verify-only (after a fetch
# that made the tree, checked; under umask 022, so that the modes are the
# archive's). Skipped for uid 0, which can usually bypass the modes.
rc_="$t/rocache"; mkdir -p "$rc_/rodemo"
python3 -I -c 'import io, sys, tarfile
def add(t, name, mode, data=None):
    i = tarfile.TarInfo(name); i.mode = mode; i.mtime = 0
    if data is None: i.type = tarfile.DIRTYPE; t.addfile(i)
    else: i.size = len(data); t.addfile(i, io.BytesIO(data))
with tarfile.open(sys.argv[1], "w:gz") as t:
    add(t, "ro", 0o555); add(t, "ro/r.txt", 0o644, b"r\n")
    add(t, "ro/hid", 0o000); add(t, "ro/hid/h.txt", 0o644, b"h\n")
    add(t, "ro/wx", 0o300); add(t, "ro/wx/w.txt", 0o644, b"w\n")
with tarfile.open(sys.argv[2], "w:gz") as t:
    add(t, "s.txt", 0o644, b"s\n")' "$rc_/rodemo/a.tar.gz" "$rc_/rodemo/b.tar.gz"
printf '[rodemo]\nkind: bench\nfetch: %s a.tar.gz https://example.invalid/a.tar.gz\nfetch: %s b.tar.gz https://example.invalid/b.tar.gz\nunpack: a.tar.gz\nunpack: b.tar.gz\n' \
  "$(sha "$rc_/rodemo/a.tar.gz")" "$(sha "$rc_/rodemo/b.tar.gz")" > "$t/RMANIFEST"
if [ "$(id -u)" = 0 ]; then :
elif (umask 022 && PATH="$t/nonet:$PATH" NONET_LOG="$t/nonet.log" BENCH_CACHE="$rc_" BENCH_MANIFEST="$t/RMANIFEST" bench/fetch.sh rodemo) > "$t/v.log" 2>&1 \
     && [ "$(cat "$rc_/rodemo/unpacked/ro/r.txt")" = r ] && [ "$(stat -c %a "$rc_/rodemo/unpacked/ro" "$rc_/rodemo/unpacked/ro/hid" "$rc_/rodemo/unpacked/ro/wx" | tr '\n' ' ')" = "555 0 300 " ]; then
  for vo in "" --verify-only; do
    expect_listing_refused "fetch.sh ${vo:-(fetch)} removes scratch holding restrictive directories when a later listing fails" \
      tar "-tvzf" 4 "cannot list $rc_/rodemo/b.tar.gz: tar -tvzf exited with status 3" "$rc_" env BENCH_CACHE="$rc_" BENCH_MANIFEST="$t/RMANIFEST" bench/fetch.sh $vo rodemo
  done
else fail "fetch.sh, a record with restrictive directories: $(tail -1 "$t/v.log")"; fi
find "$rc_" -type d ! -perm -u+rwx -exec chmod u+rwx {} \; 2> /dev/null

# Tool records are named: --kind=tool with none named is refused, not a
# fetch of every tool record.
# (Both with --verify-only and for a fetch, whose refusal comes before
# anything is read, made or downloaded: the cache is left as it was.)
# (A stand-in curl records any download attempted; and the manifest is
# also missing, which a fetch reaching it would report instead.)
ls -A "$t/cache" > "$t/cache.before"
for vo in --verify-only ""; do
  for mf in "$t/MANIFEST" "$t/no-such-MANIFEST"; do
    rm -f "$t/nonet.log"
    if BENCH_MANIFEST=$mf PATH="$t/nonet:$PATH" NONET_LOG="$t/nonet.log" bench/fetch.sh $vo --kind=tool > "$t/v.log" 2>&1; then
      fail "fetch.sh $vo --kind=tool with no records must be refused (manifest $mf)"
    elif grep -q "needs the tool records named" "$t/v.log" && ls -A "$t/cache" | cmp -s - "$t/cache.before" \
         && [ ! -e "$t/nonet.log" ]; then
      pass "fetch.sh ${vo:+$vo }--kind=tool with no records named is refused (manifest ${mf##*/})"
    else fail "fetch.sh $vo --kind=tool alone: wrong diagnostic or the cache changed: $(tail -1 "$t/v.log")"; fi
  done
done
# A missing unpacked tree: --verify-only refuses it, saying so, and leaves
# no scratch (its scratch is in $TMPDIR, never in the cache); a fetch
# extracts it again.
mv "$t/cache/demo/unpacked" "$t/demo-unpacked.away"
rm -rf "$t/vtmp"; mkdir "$t/vtmp"
if TMPDIR="$t/vtmp" bench/fetch.sh --verify-only demo > "$t/v.log" 2>&1; then fail "fetch.sh --verify-only must refuse a missing unpacked tree"
elif grep -q "demo: unpacked tree missing" "$t/v.log" && ! compgen -G "$t/cache/.tmp.*" > /dev/null \
     && [ -z "$(ls -A "$t/vtmp")" ]; then
  pass "fetch.sh --verify-only refuses a missing unpacked tree, leaving no scratch"
else fail "fetch.sh --verify-only, missing unpacked tree: $(tail -2 "$t/v.log"); scratch: $(compgen -G "$t/cache/.tmp.*" | head -1) $(ls -A "$t/vtmp")"; fi
# (Also with no scratch directory to compare in: none is needed.)
TMPDIR="$t/no-such-tmp" bench/fetch.sh --verify-only demo > "$t/v.log" 2>&1; mt_rc=$?
[ "$mt_rc" != 0 ] && grep -q "demo: unpacked tree missing" "$t/v.log" \
  && pass "fetch.sh --verify-only refuses a missing unpacked tree before it needs scratch" \
  || fail "fetch.sh --verify-only, missing unpacked tree and TMPDIR: $(tail -1 "$t/v.log")"
rm -rf "$t/demo-unpacked.away"
bench/fetch.sh demo > /dev/null 2>&1 && grep -q "DEMO 1" "$u/b.h" \
  && pass "fetch.sh extracts a missing unpacked tree again" || fail "fetch.sh re-extraction of a missing tree"
# --verify-only writes nothing in the cache: it passes on a cache that is
# read-only (skipped as root, who can write it anyway), and on a cache or
# record directory that does not exist it refuses without making it.
chmod a-w "$t/cache" "$t/cache/demo"
if [ -w "$t/cache" ]; then pass "fetch.sh --verify-only on a read-only cache (skipped: the cache is writable to this user)"
elif TMPDIR="$t/vtmp" bench/fetch.sh --verify-only demo > "$t/v.log" 2>&1; then pass "fetch.sh --verify-only passes on a read-only cache"
else fail "fetch.sh --verify-only on a read-only cache: $(tail -1 "$t/v.log")"; fi
chmod u+w "$t/cache" "$t/cache/demo"
# A TMPDIR inside the cache, directly or through a symlink, is refused
# before anything is written there.
ln -sfn "$t/cache" "$t/cachelink"
for tdir in "$t/cache/scratch" "$t/cachelink/scratch"; do
  mkdir -p "$tdir"; ls -A "$t/cache" > "$t/cache.before"; ls -A "$tdir" > "$t/tdir.before"
  if TMPDIR="$tdir" bench/fetch.sh --verify-only demo > "$t/v.log" 2>&1; then fail "fetch.sh --verify-only with TMPDIR=$tdir must be refused"
  elif grep -q "is inside the cache" "$t/v.log" && ls -A "$t/cache" | cmp -s - "$t/cache.before" \
       && ls -A "$tdir" | cmp -s - "$t/tdir.before"; then
    pass "fetch.sh --verify-only refuses a TMPDIR inside the cache (${tdir#"$t/"}), writing nothing"
  else fail "fetch.sh --verify-only, TMPDIR=$tdir: $(tail -1 "$t/v.log")"; fi
done
# A record with no archive needs no scratch: it verifies whatever TMPDIR is.
TMPDIR="$t/cache/scratch" bench/fetch.sh --verify-only coremark > "$t/v.log" 2>&1 \
  && pass "fetch.sh --verify-only of a record without archives ignores a TMPDIR inside the cache" \
  || fail "fetch.sh --verify-only coremark, TMPDIR inside the cache: $(tail -1 "$t/v.log")"
rm -rf "$t/cache/scratch"; rm -f "$t/cachelink"
# The same through a cache that is a symlink to a directory whose name
# ends in a newline (which a command substitution would drop).
nl=$'\n'; mkdir -p "$t/nl$nl"; cp -a "$t/cache/demo" "$t/nl$nl/demo"; ln -sfn "$t/nl$nl" "$t/nlcache"; mkdir -p "$t/nl$nl/scratch"
if BENCH_CACHE="$t/nlcache" TMPDIR="$t/nlcache/scratch" bench/fetch.sh --verify-only demo > "$t/v.log" 2>&1; then
  fail "fetch.sh --verify-only, a cache whose name ends in a newline: TMPDIR inside it must be refused"
elif grep -q "is inside the cache" "$t/v.log" && [ -z "$(ls -A "$t/nl$nl/scratch")" ]; then
  pass "fetch.sh --verify-only refuses a TMPDIR inside a cache whose name ends in a newline"
else fail "fetch.sh --verify-only, a cache whose name ends in a newline: $(tail -1 "$t/v.log")"; fi
rm -rf "$t/nl$nl"; rm -f "$t/nlcache"
# A manifest larger than a pipe's buffer (here, with filler tool records),
# which bash would write to a temporary file in $TMPDIR for a here-string
# (made and unlinked at once, so seen through inotify, not a listing):
# with a TMPDIR inside the cache, a record without archives still
# verifies and one with an archive is refused for its TMPDIR, neither
# making a file there.
cp "$t/MANIFEST" "$t/MANIFEST-big"
for i in $(seq 500); do
  printf '\n[fill-%s]\nkind: tool\nfetch: %064d fill/f https://example.invalid/%0200d\n' "$i" 0 0
done >> "$t/MANIFEST-big"
# watch-create DIR LOG CMD...: CMD run, its output in LOG; prints the
# names of the files made in DIR meanwhile; exits with CMD's status.
cat > "$t/watch-create.py" << 'EOF'
import ctypes, os, struct, subprocess, sys
d, log, cmd = sys.argv[1], sys.argv[2], sys.argv[3:]
libc = ctypes.CDLL(None, use_errno=True)
fd = libc.inotify_init1(os.O_NONBLOCK)
if fd < 0 or libc.inotify_add_watch(fd, d.encode(), 0x100) < 0:  # IN_CREATE
    sys.exit(f"watch-create: cannot watch {d}")
with open(log, "w") as f:
    rc = subprocess.run(cmd, stdout=f, stderr=subprocess.STDOUT).returncode
buf = b""
while True:
    try:
        buf += os.read(fd, 65536)
    except BlockingIOError:
        break
while buf:
    n = struct.unpack_from("iIII", buf)[3]
    print(buf[16:16 + n].rstrip(b"\0").decode(errors="replace"))
    buf = buf[16 + n:]
sys.exit(rc)
EOF
mkdir -p "$t/cache/scratch"
if [ "$(wc -c < "$t/MANIFEST-big")" -lt 131072 ]; then fail "the large manifest is too small: $(wc -c < "$t/MANIFEST-big") bytes"
elif ! made=$(BENCH_MANIFEST="$t/MANIFEST-big" TMPDIR="$t/cache/scratch" python3 -I "$t/watch-create.py" "$t/cache/scratch" \
                "$t/v.log" bench/fetch.sh --verify-only coremark) || [ -n "$made" ]; then
  fail "fetch.sh --verify-only coremark, a large manifest and TMPDIR in the cache: made [${made//$'\n'/ }]: $(head -1 "$t/v.log")"
elif made=$(BENCH_MANIFEST="$t/MANIFEST-big" TMPDIR="$t/cache/scratch" python3 -I "$t/watch-create.py" "$t/cache/scratch" \
              "$t/v.log" bench/fetch.sh --verify-only demo) || [ -n "$made" ] || ! grep -q "is inside the cache" "$t/v.log"; then
  fail "fetch.sh --verify-only demo, a large manifest and TMPDIR in the cache: made [${made//$'\n'/ }]: $(tail -1 "$t/v.log")"
else pass "fetch.sh --verify-only reads a large manifest without making a file in TMPDIR"; fi
rm -rf "$t/cache/scratch"
# Fields longer than a pipe's buffer, each read on its own: a fetch's URL
# and a select line's trailing blanks (which the read drops), in a record
# that verifies, extraction and all, with TMPDIR outside the cache: no
# here-string file is made (only the extraction's scratch directory).
# (Written by Python, not awk: mawk, the default awk of the hosted CI's
# Ubuntu image, refuses a sprintf longer than its 8192-byte buffer.)
python3 -I -c '
import re, sys
demo = False
with open(sys.argv[1]) as f, open(sys.argv[2], "w") as out:
    for line in f.read().splitlines():
        if line.startswith("["):
            demo = line == "[demo]"
        if demo and re.match(r"fetch: .* plain\.txt ", line):
            line += "0" * 70000
        if demo and line.startswith("select: "):
            line += " " * 70000
        out.write(line + "\n")' "$t/MANIFEST" "$t/MANIFEST-long"
rm -rf "$t/vtmp-long"; mkdir "$t/vtmp-long"
if [ "$(grep -c '^fetch: .*0000000000$\|^select: .*          $' "$t/MANIFEST-long")" -lt 2 ]; then fail "the long-field manifest was not made"
elif ! made=$(BENCH_MANIFEST="$t/MANIFEST-long" TMPDIR="$t/vtmp-long" python3 -I "$t/watch-create.py" "$t/vtmp-long" \
                "$t/v.log" bench/fetch.sh --verify-only demo) || printf '%s\n' "$made" | grep -v '^vcc-fetch\.' | grep . > /dev/null \
     || ! printf '%s\n' "$made" | grep '^vcc-fetch\.' > /dev/null || [ -n "$(ls -A "$t/vtmp-long")" ]; then
  fail "fetch.sh --verify-only demo with long fields (its scratch made in TMPDIR, then removed): made [${made//$'\n'/ }]: $(tail -1 "$t/v.log")"
else pass "fetch.sh --verify-only reads fields longer than a pipe's buffer without making a file in TMPDIR"; fi
rm -rf "$t/vtmp-long"
# The cache bind-mounted at another path, in a user and mount namespace
# of this test's own (skipped where one cannot be made): a TMPDIR inside
# that path is inside the cache.
mkdir -p "$t/bindcache"
mkdir -p "$t/bindprobe"
if ! unshare -rm sh -c 'mount --bind "$1" "$2"' _ "$t/bindprobe" "$t/bindcache" 2> /dev/null; then
  pass "fetch.sh --verify-only, a bind-mounted cache (skipped: no user namespace, or no bind mount in it)"
elif unshare -rm bash -c 'mount --bind "$1" "$2" && mkdir -p "$2/scratch" && TMPDIR="$2/scratch" bench/fetch.sh --verify-only demo' \
       _ "$t/cache" "$t/bindcache" > "$t/v.log" 2>&1; then
  fail "fetch.sh --verify-only must refuse a TMPDIR inside the cache seen through a bind mount"
elif grep -q "is inside the cache" "$t/v.log"; then pass "fetch.sh --verify-only refuses a TMPDIR inside a bind mount of the cache"
else fail "fetch.sh --verify-only, a bind-mounted cache: $(tail -1 "$t/v.log")"; fi
rm -rf "$t/cache/scratch"; rmdir "$t/bindcache" "$t/bindprobe"
# A relative TMPDIR whose name starts with a dash is a path, not an option.
mkdir -p "$t/-vtmp"
(cd "$t" && BENCH_CACHE="$t/cache" TMPDIR=-vtmp "$root/bench/fetch.sh" --verify-only demo) > "$t/v.log" 2>&1 \
  && [ -z "$(ls -A "$t/-vtmp")" ] && pass "fetch.sh --verify-only with a relative TMPDIR starting with a dash" \
  || fail "fetch.sh --verify-only, TMPDIR=-vtmp: $(tail -1 "$t/v.log")"
rm -rf "$t/-vtmp"
# An `unpacked` that is not a directory is said to be one.
mv "$t/cache/demo/unpacked" "$t/demo-unpacked.away"; printf 'x\n' > "$t/cache/demo/unpacked"
if bench/fetch.sh --verify-only demo > "$t/v.log" 2>&1; then fail "fetch.sh --verify-only must refuse a file at unpacked"
elif grep -q "demo/unpacked is not a directory" "$t/v.log"; then pass "fetch.sh --verify-only says a file at unpacked is not a directory"
else fail "fetch.sh --verify-only, a file at unpacked: $(tail -1 "$t/v.log")"; fi
rm -f "$t/cache/demo/unpacked"; mv "$t/demo-unpacked.away" "$t/cache/demo/unpacked"
# A lock file another user made, not writable to this one: the fetch only
# reads it (skipped as root, who can write it anyway).
: >> "$t/cache/.lock.demo"; chmod a-w "$t/cache/.lock.demo"
if [ -w "$t/cache/.lock.demo" ]; then pass "fetch.sh with a read-only lock file (skipped: it is writable to this user)"
elif bench/fetch.sh demo > "$t/v.log" 2>&1; then pass "fetch.sh takes a record's lock through a lock file it cannot write"
else fail "fetch.sh with a read-only lock file: $(tail -1 "$t/v.log")"; fi
chmod u+w "$t/cache/.lock.demo"
# A lock file this fetch makes is readable to all, whatever its umask.
rm -f "$t/cache/.lock.demo"
( umask 077 && bench/fetch.sh demo > "$t/v.log" 2>&1 ) && [ "$(stat -c %a "$t/cache/.lock.demo")" = 644 ] \
  && pass "fetch.sh makes a record's lock file readable to all, under umask 077" \
  || fail "fetch.sh's lock file under umask 077: mode $(stat -c %a "$t/cache/.lock.demo" 2>&1)"
# ... and under an inherited POSIXLY_CORRECT (#1610), which fetch.sh
# unsets: under it GNU chmod reads `644 -- FILE` as operands only (so the
# lock was never made), and getfacl refuses -s (so its silence read as no
# ACL entry left). In a cache of its own (own_cache DIR: DIR holding the
# demo record's fetched files only), as are the lock fixtures below, so
# that a failure leaves nothing behind for later ones.
own_cache() { rm -rf -- "$1"; mkdir -p -- "$1/demo" && cp -- "$t/cache/demo/plain.txt" "$t/cache/demo/demo.tar.gz" "$1/demo/"; }
pc="$t/pxcache"; own_cache "$pc"
( POSIXLY_CORRECT=1 BENCH_CACHE="$pc" bench/fetch.sh demo > "$t/v.log" 2>&1 ) && [ "$(stat -c %a "$pc/.lock.demo")" = 644 ] \
  && pass "fetch.sh makes a record's lock file, readable to all, under an inherited POSIXLY_CORRECT" \
  || fail "fetch.sh's lock file under POSIXLY_CORRECT: $(tail -1 "$t/v.log"), mode $(stat -c %a "$pc/.lock.demo" 2>&1)"
rm -rf -- "$pc"
# A getfacl that fails, printing nothing, shows no ACL: the lock is not
# published, and no scratch is left. (The stand-in leaves a mark: the
# refusal is its doing.)
ac="$t/aclfail"; own_cache "$ac/cache"; mkdir -p "$ac/bin"
printf '#!/usr/bin/env bash\n: > %q\nexit 1\n' "$ac/getfacl.ran" > "$ac/bin/getfacl"; chmod +x "$ac/bin/getfacl"
PATH="$ac/bin:$PATH" BENCH_CACHE="$ac/cache" bench/fetch.sh demo > "$t/v.log" 2>&1; acl_rc=$?
[ "$acl_rc" != 0 ] && grep -q "cannot make the lock file" "$t/v.log" && [ ! -e "$ac/cache/.lock.demo" ] \
  && [ -e "$ac/getfacl.ran" ] && ! compgen -G "$ac/cache/.tmp.*" > /dev/null \
  && pass "fetch.sh does not publish a lock file when getfacl fails" \
  || fail "fetch.sh with a failing getfacl: exit $acl_rc, $(tail -1 "$t/v.log")"
rm -rf -- "$ac"
# ... and whatever the cache's default ACL, which a new file inherits in
# place of the umask, with its entries for named users (here, nobody
# denied everything): the lock has no extended ACL entry left (skipped
# where ACLs cannot be set or read). No scratch is left. In a cache of its
# own, whose default ACL is set for each case and then removed.
dc="$t/daclcache"; own_cache "$dc"
dacl() { setfacl -d -m u::rwx,u:nobody:---,g::---,o::--- "$dc"; }
if ! command -v getfacl > /dev/null || ! dacl 2> /dev/null; then
  skip "fetch.sh's lock file under a default ACL (cannot set one)"
else
  BENCH_CACHE="$dc" bench/fetch.sh demo > "$t/v.log" 2>&1; acl_rc=$?; setfacl -k "$dc"
  acl=$(getfacl -c -- "$dc/.lock.demo" 2> /dev/null | grep -v '^$')
  [ "$acl_rc" = 0 ] && [ "$(stat -c %a "$dc/.lock.demo")" = 644 ] && ! compgen -G "$dc/.tmp.*" > /dev/null \
    && [ "$acl" = "$(printf 'user::rw-\ngroup::r--\nother::r--')" ] \
    && pass "fetch.sh makes a record's lock file readable to all, under a default ACL naming a user" \
    || fail "fetch.sh's lock file under a default ACL: exit $acl_rc, mode $(stat -c %a "$dc/.lock.demo" 2>&1), ACL ${acl//$'\n'/ }"
  # A setfacl that fails, leaving the named entry: the lock is not
  # published, and no scratch is left. The stand-in leaves a mark, and a
  # recording getfacl shows the reason: the entry for nobody, still there.
  mkdir -p "$t/badacl"
  printf '#!/usr/bin/env bash\n: > %q\nexit 1\n' "$t/badacl/setfacl.ran" > "$t/badacl/setfacl"; chmod +x "$t/badacl/setfacl"
  printf '#!/usr/bin/env bash\nset -o pipefail\nr=0; %q "$@" | tee -a %q || r=$?\nexit "$r"\n' "$(command -v getfacl)" "$t/badacl/getfacl.out" > "$t/badacl/getfacl"
  chmod +x "$t/badacl/getfacl"
  for px in "" POSIXLY_CORRECT=1; do
    # (Under POSIXLY_CORRECT, getfacl refuses -s, printing nothing, which
    # would read as no entry left (#1610).)
    rm -f -- "$dc/.lock.demo" "$t/badacl/setfacl.ran" "$t/badacl/getfacl.out"; dacl
    env $px PATH="$t/badacl:$PATH" BENCH_CACHE="$dc" bench/fetch.sh demo > "$t/v.log" 2>&1; acl_rc=$?; setfacl -k "$dc"
    [ "$acl_rc" != 0 ] && grep -q "cannot make the lock file" "$t/v.log" && [ ! -e "$dc/.lock.demo" ] \
      && [ -e "$t/badacl/setfacl.ran" ] && grep -q "^user:nobody:---" "$t/badacl/getfacl.out" \
      && ! compgen -G "$dc/.tmp.*" > /dev/null \
      && pass "fetch.sh does not publish a lock file whose named ACL entries it could not remove${px:+, under $px}" \
      || fail "fetch.sh with a failing setfacl${px:+, under $px}: exit $acl_rc, $(tail -1 "$t/v.log")"
  done
  rm -rf "$t/badacl"
fi
rm -rf -- "$dc"
# Two first fetches meeting at an absent lock: another one makes it
# between this one's check and its publication (a stand-in chmod, run on
# the scratch file just before, makes it). The other's lock stays, the
# same inode, and this fetch takes it, leaving no scratch.
rm -f "$t/cache/.lock.demo" "$t/race.ino"; mkdir -p "$t/racechmod"
printf '#!/usr/bin/env bash\nif [ ! -e "$RACE_LOCK" ]; then : > "$RACE_LOCK"; stat -c %%i -- "$RACE_LOCK" > "$RACE_INO"; fi\nexec %q "$@"\n' \
  "$(command -v chmod)" > "$t/racechmod/chmod"
chmod +x "$t/racechmod/chmod"
PATH="$t/racechmod:$PATH" RACE_LOCK="$t/cache/.lock.demo" RACE_INO="$t/race.ino" bench/fetch.sh demo > "$t/v.log" 2>&1 \
  && [ -s "$t/race.ino" ] && [ "$(stat -c %i "$t/cache/.lock.demo")" = "$(cat "$t/race.ino")" ] \
  && ! compgen -G "$t/cache/.tmp.*" > /dev/null \
  && pass "fetch.sh keeps a lock another fetch made first, and takes it" \
  || fail "fetch.sh and a lock another fetch made first: $(tail -1 "$t/v.log"); inode $(stat -c %i "$t/cache/.lock.demo" 2>&1) vs $(cat "$t/race.ino" 2>&1)"
rm -rf "$t/racechmod"
# --verify-only holds a record's lock shared, where its lock file exists
# (#1610). In a cache of its own. A flock run is known by its PID (a
# stand-in flock records it, then runs the real one), and seen waiting
# when /proc/locks lists its request blocked or it sleeps in flock(2)
# (number 73 on x86-64, the only target), each bounded.
lk="$t/lkcache"; rm -rf -- "$lk" "$t/lkwrap" "$t/lk.go" "$t/lk.held" "$t/lk.at" "$t/lk.vpids" "$t/lk.wpids"; mkdir -p "$lk/demo" "$t/lkwrap"
cp -- "$t/cache/demo/plain.txt" "$t/cache/demo/demo.tar.gz" "$lk/demo/"
printf '#!/usr/bin/env bash\nprintf "%%s\\n" "$$" >> "$LK_PIDS"\nexec %q "$@"\n' "$(command -v flock)" > "$t/lkwrap/flock"; chmod +x "$t/lkwrap/flock"
flock_blocked() { # PID: its flock request is seen waiting
  awk -v p="$1" '$2 == "->" && $3 == "FLOCK" && $6 == p { f = 1 } END { exit !f }' /proc/locks 2> /dev/null && return 0
  local n; read -r n _ < "/proc/$1/syscall" 2> /dev/null && [ "$n" = 73 ]
}
first_blocked() { # PIDFILE: within 60 s, the first PID it records is seen waiting
  local _ p
  for _ in $(seq 1200); do
    p=$(head -n 1 -- "$1" 2> /dev/null); if [ -n "$p" ] && flock_blocked "$p"; then return 0; fi; sleep 0.05
  done
  return 1
}
until_file() { local _; for _ in $(seq 1200); do [ -e "$1" ] && return 0; sleep 0.05; done; return 1; }
# While a fetch holds the lock (here a holder of it, exclusive, until a
# release file appears), the check waits for it, having printed nothing,
# and then passes.
if BENCH_CACHE="$lk" bench/fetch.sh demo > "$t/v.log" 2>&1 && [ -e "$lk/.lock.demo" ]; then
  ( flock -x -w 60 3 && : > "$t/lk.held" && for _ in $(seq 6000); do [ -e "$t/lk.go" ] && break; sleep 0.05; done ) 3< "$lk/.lock.demo" &
  lk_h=$!
  lk_w=no
  if until_file "$t/lk.held"; then
    PATH="$t/lkwrap:$PATH" LK_PIDS="$t/lk.vpids" BENCH_CACHE="$lk" timeout 300 bench/fetch.sh --verify-only demo > "$t/lk.log" 2>&1 &
    lk_v=$!
    if first_blocked "$t/lk.vpids" && [ ! -s "$t/lk.log" ]; then lk_w=yes; fi
    : > "$t/lk.go"
    lk_rc=0; wait "$lk_v" || lk_rc=$?
  else : > "$t/lk.go"; lk_rc="(the holder took no lock)"; fi
  wait "$lk_h"
  if [ "$lk_w" = yes ] && [ "$lk_rc" = 0 ] && [ "$(tail -1 "$t/lk.log")" = "fetch.sh: all checksums verified" ]; then
    pass "fetch.sh --verify-only waits for a fetch holding the record's lock, then checks it"
  else fail "fetch.sh --verify-only beside a held lock: waited $lk_w, exit $lk_rc, $(tail -1 "$t/lk.log" 2>&1)"; fi
  # ... and holds it until its check is done: paused mid-comparison (a
  # stand-in diff), a fetch is seen waiting for the lock, then both pass.
  rm -f -- "$t/lk.go" "$t/lk.wpids"; mkdir -p "$t/lkpause"
  printf '#!/usr/bin/env bash\n: > %q\nfor _ in $(seq 6000); do [ -e %q ] && break; sleep 0.05; done\nexec %q "$@"\n' \
    "$t/lk.at" "$t/lk.go" "$(command -v diff)" > "$t/lkpause/diff"; chmod +x "$t/lkpause/diff"
  PATH="$t/lkpause:$PATH" BENCH_CACHE="$lk" timeout 300 bench/fetch.sh --verify-only demo > "$t/lk.log" 2>&1 &
  lk_v=$!
  lk_w=no; lk_wrc="(not started)"
  if until_file "$t/lk.at"; then
    PATH="$t/lkwrap:$PATH" LK_PIDS="$t/lk.wpids" BENCH_CACHE="$lk" timeout 300 bench/fetch.sh demo > "$t/lk.wlog" 2>&1 &
    lk_f=$!
    if first_blocked "$t/lk.wpids" && [ ! -s "$t/lk.wlog" ]; then lk_w=yes; fi
    : > "$t/lk.go"
    lk_wrc=0; wait "$lk_f" || lk_wrc=$?
  else : > "$t/lk.go"; fi
  lk_rc=0; wait "$lk_v" || lk_rc=$?
  if [ "$lk_w" = yes ] && [ "$lk_rc" = 0 ] && [ "$lk_wrc" = 0 ] && [ "$(tail -1 "$t/lk.log")" = "fetch.sh: all checksums verified" ]; then
    pass "fetch.sh --verify-only holds the record's lock through its check: a fetch waits for it"
  else fail "fetch.sh --verify-only, a fetch during its check: the fetch waited $lk_w, exits $lk_rc and $lk_wrc, $(tail -1 "$t/lk.log" 2>&1)"; fi
  rm -rf -- "$t/lkpause" "$t/lk.wlog"
else fail "fetch.sh, the lock fixture's cache: $(tail -1 "$t/v.log")"; fi
# ... and where the lock file is absent, it checks unlocked (making no
# lock), and refuses the record if the file appeared meanwhile (a fetch
# started): a stand-in diff, run on the comparison, makes it first. The
# record's ok line is not printed.
rm -f -- "$lk/.lock.demo"
if BENCH_CACHE="$lk" bench/fetch.sh --verify-only demo > "$t/v.log" 2>&1 && [ ! -e "$lk/.lock.demo" ]; then
  pass "fetch.sh --verify-only checks a record with no lock file, making none"
else fail "fetch.sh --verify-only, no lock file: $(tail -1 "$t/v.log"), lock $(ls -A "$lk" | tr '\n' ' ')"; fi
mkdir -p "$t/lkdiff"
printf '#!/usr/bin/env bash\n: > %q\nexec %q "$@"\n' "$lk/.lock.demo" "$(command -v diff)" > "$t/lkdiff/diff"; chmod +x "$t/lkdiff/diff"
if PATH="$t/lkdiff:$PATH" BENCH_CACHE="$lk" bench/fetch.sh --verify-only demo > "$t/v.log" 2>&1; then
  fail "fetch.sh --verify-only accepts a record whose lock file appeared while it was checked"
elif [ "$(tail -1 "$t/v.log")" = "fetch.sh: error: demo: a fetch that may write it started while it was checked (run again)" ] \
     && ! grep -q "^  ok: " "$t/v.log"; then
  pass "fetch.sh --verify-only refuses a record whose lock file appeared while it was checked, printing no ok line"
else fail "fetch.sh --verify-only, a lock file appearing: wrong output: $(tr '\n' '|' < "$t/v.log")"; fi
# A lock path holding no regular file is refused, in both modes, without
# waiting: a FIFO (whose opening would wait for a writer), and (with
# --verify-only) a dangling symbolic link.
for lkk in fifo dangling; do
  rm -f -- "$lk/.lock.demo"
  if [ "$lkk" = fifo ]; then mkfifo -- "$lk/.lock.demo"; lkm="--verify-only fetch"; else ln -s -- "$lk/none" "$lk/.lock.demo"; lkm=--verify-only; fi
  for vo in $lkm; do
    [ "$vo" = fetch ] && vo=
    if BENCH_CACHE="$lk" timeout 60 bench/fetch.sh $vo demo > "$t/v.log" 2>&1; then
      fail "fetch.sh ${vo:-(fetch)} accepts a lock path that is a $lkk"
    elif [ "$(tail -1 "$t/v.log")" = "fetch.sh: error: demo: the lock file $lk/.lock.demo is not a regular file" ]; then
      pass "fetch.sh ${vo:-(fetch)} refuses a lock path that is a $lkk"
    else fail "fetch.sh ${vo:-(fetch)}, a $lkk lock path: wrong diagnostic: $(tail -1 "$t/v.log")"; fi
  done
done
rm -f -- "$lk/.lock.demo"
rm -rf -- "$lk" "$t/lkdiff" "$t/lkwrap" "$t/lk.go" "$t/lk.held" "$t/lk.at" "$t/lk.log" "$t/lk.vpids" "$t/lk.wpids"
if BENCH_CACHE="$t/nocache" bench/fetch.sh --verify-only demo > "$t/v.log" 2>&1 || [ -e "$t/nocache" ]; then
  fail "fetch.sh --verify-only must refuse a missing cache without making it"
elif grep -q "no cache at" "$t/v.log"; then pass "fetch.sh --verify-only refuses a missing cache, and does not make it"
else fail "fetch.sh --verify-only, missing cache: wrong diagnostic: $(tail -1 "$t/v.log")"; fi
mv "$t/cache/demo" "$t/demo.away"
if bench/fetch.sh --verify-only demo > "$t/v.log" 2>&1 || [ -e "$t/cache/demo" ]; then
  fail "fetch.sh --verify-only must refuse a missing record without making its directory"
elif grep -q "demo: not in the cache" "$t/v.log"; then pass "fetch.sh --verify-only refuses a missing record, and does not make its directory"
else fail "fetch.sh --verify-only, missing record: wrong diagnostic: $(tail -1 "$t/v.log")"; fi
mv "$t/demo.away" "$t/cache/demo"
# --verify-only takes the record's lock shared (#1610): while an exclusive
# lock on the record is held, it waits for it (seen as below, its request
# shared), having printed nothing (it is then stopped). A fetch
# that may write waits for the record's lock: once it is seen waiting (its
# flock in /proc/locks, blocked behind the holder's, or asleep in
# flock(2) on the lock file: waiting, below), it has not touched
# the record's files, nor downloaded anything (the tree and the archive
# are corrupted first, so it must download the archive again, through a
# stand-in curl that serves the good one); once the lock is released, the
# same fetch goes on, downloads it, succeeds and repairs the tree, and a
# second fetch waits for it until the repaired tree is published, and
# then through the record's checks after it (a stand-in mv pauses at the
# publication, a stand-in find at the scan for unlisted files). A waiter is known by its flock's PID (a
# stand-in flock records it, then runs the real one), not by the lock
# file's device, which /proc/locks may give otherwise (on Btrfs, say).
# (Each process's group is killed at the end; its leader is waited for
# without being reaped until then, so that the group's id cannot be
# reused.)
cp "$t/cache/demo/demo.tar.gz" "$t/good.tar.gz"
rm -f "$t/nonet.log"
rm -f "$t/curl-go"
rm -f "$t/flock.pids"
rm -f "$t/mv-at"
rm -f "$t/mv-go"
rm -f "$t/find-at"
rm -f "$t/find-go"
mkdir -p "$t/lockwrap"
printf '#!/usr/bin/env bash\nprintf "%%s\\n" "$$" >> "$FLOCK_PIDS"\nexec %q "$@"\n' "$(command -v flock)" > "$t/lockwrap/flock"
printf '#!/usr/bin/env bash\nif [ "${1:-}" = -T ]; then : > "$MV_AT"; while [ ! -e "$MV_GO" ]; do sleep 0.05; done; fi\nexec %q "$@"\n' "$(command -v mv)" > "$t/lockwrap/mv"
# (find pauses only once the publication has gone on: the --verify-only
# run before it scans too; and only at the scan for unlisted files, the
# find given -mindepth, not at the scratch's removal before it.)
printf '#!/usr/bin/env bash\nif [ -e "$MV_GO" ] && [[ " $* " == *" -mindepth "* ]]; then : > "$FIND_AT"; while [ ! -e "$FIND_GO" ]; do sleep 0.05; done; fi\nexec %q "$@"\n' "$(command -v find)" > "$t/lockwrap/find"
chmod +x "$t/lockwrap/flock" "$t/lockwrap/mv" "$t/lockwrap/find"
PATH="$t/lockwrap:$t/nonet:$PATH" FLOCK_PIDS="$t/flock.pids" MV_AT="$t/mv-at" MV_GO="$t/mv-go" \
FIND_AT="$t/find-at" FIND_GO="$t/find-go" \
NONET_LOG="$t/nonet.log" NONET_SERVE="$t/good.tar.gz" NONET_WAIT="$t/curl-go" python3 -I -c '
import fcntl, os, signal, subprocess, sys, time
lock, a_c, log, curl_log, arch, good, curl_go, pids, mv_at, mv_go, find_at, find_go = sys.argv[1:13]
fd = os.open(lock, os.O_RDWR | os.O_CREAT, 0o644)
fcntl.flock(fd, fcntl.LOCK_EX)
procs = []

def start(argv, **kw):
    p = subprocess.Popen(argv, start_new_session=True, **kw)
    procs.append(p)
    return p

def ended(p):
    """The exit status of P if it has ended, else None; it is not reaped."""
    r = os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
    if r is None or r.si_pid == 0:
        return None
    return r.si_status if r.si_code == os.CLD_EXITED else -r.si_status

def wait_unreaped(p, timeout):
    deadline = time.monotonic() + timeout
    while (rc := ended(p)) is None:
        if time.monotonic() > deadline:
            sys.exit(f"{p.args} did not end within {timeout} s")
        time.sleep(0.05)
    return rc

try:
    denied = []

    def waiting(k, mode=fcntl.LOCK_EX):
        """Is the Kth flock run (from 0) blocked on the lock of the record,
        its request of MODE (exclusive, or shared)? Either /proc/locks
        lists its request as blocked ("->" before the type, WRITE or READ,
        then its PID), or it sleeps in flock(2), of MODE and
        blocking, on a descriptor open on the lock file (/proc/PID/syscall:
        the number of the call, then its arguments). /proc/locks alone is
        not enough: in a PID namespace (as in the container of the hosted
        CI) it omits a lock whose owner has ended, with the requests
        blocked behind it, and fetch.sh takes its lock through a flock run
        that then exits."""
        try:
            with open(pids) as f:
                ps = f.read().split()
        except FileNotFoundError:
            return False
        if len(ps) <= k:
            return False
        with open("/proc/locks") as f:
            kind = "WRITE" if mode == fcntl.LOCK_EX else "READ"
            if any(l.split()[1:3] == ["->", "FLOCK"] and l.split()[4] == kind and l.split()[5] == ps[k] for l in f):
                return True
        try:
            with open(f"/proc/{ps[k]}/stat") as f:
                if f.read().rsplit(")", 1)[1].split()[0] != "S":
                    return False
            with open(f"/proc/{ps[k]}/syscall") as f:
                call = f.read().split()
            # (73 is flock(2) on x86-64, the only target.)
            if len(call) < 3 or call[0] != "73":
                return False
            op = int(call[2], 16)
            held = os.stat(f"/proc/{ps[k]}/fd/{int(call[1], 16)}")
        except (FileNotFoundError, ProcessLookupError, ValueError):
            return False
        except PermissionError as e:
            # (Unreadable here, a ptrace policy say: /proc/locks may still
            # show the request; the deadline reports this if neither does.)
            denied[:] = [f"; /proc/{ps[k]}/syscall or its descriptor unreadable: {e}"]
            return False
        here = os.stat(lock)
        return op == mode and (held.st_dev, held.st_ino) == (here.st_dev, here.st_ino)
    verr = os.path.join(os.path.dirname(log), "lock-verify.err")
    v = start(["bench/fetch.sh", "--verify-only", "demo"], stdout=open(verr + ".out", "w"), stderr=open(verr, "w"))
    deadline = time.monotonic() + 60
    while not waiting(0, fcntl.LOCK_SH):
        if (rc := ended(v)) is not None:
            sys.exit(f"--verify-only ended (exit {rc}) while the lock was held: {open(verr).read()[-200:]}")
        if time.monotonic() > deadline:
            sys.exit("--verify-only was not seen waiting for the lock, shared, within 60 s" + "".join(denied))
        time.sleep(0.05)
    if os.path.getsize(verr + ".out") or os.path.getsize(verr):
        sys.exit("--verify-only printed something before it had the lock")
    os.killpg(v.pid, signal.SIGKILL)
    wait_unreaped(v, 60)
    with open(a_c, "a") as f:
        f.write("x\n")
    with open(arch, "ab") as f:
        f.write(b"x")
    p = start(["bench/fetch.sh", "demo"], stdout=open(log, "w"), stderr=subprocess.STDOUT)

    deadline = time.monotonic() + 60
    while not waiting(1):
        if (rc := ended(p)) is not None:
            sys.exit(f"the fetch ended (exit {rc}) while the lock was held")
        if time.monotonic() > deadline:
            sys.exit("the fetch was not seen waiting for the lock within 60 s" + "".join(denied))
        time.sleep(0.05)
    with open(a_c) as f:
        if f.read().splitlines()[-1:] != ["x"]:
            sys.exit("the fetch changed the record while the lock was held")
    if os.path.exists(curl_log):
        sys.exit("the fetch downloaded while the lock was held")
    os.close(fd)
    # The fetch then holds the lock through its download (the stand-in
    # curl waits for curl_go): a second fetch of the record waits for it.
    deadline = time.monotonic() + 60
    while not os.path.exists(curl_log):
        if (rc := ended(p)) is not None or time.monotonic() > deadline:
            sys.exit(f"the fetch did not start its download after the lock was released (exit {rc})")
        time.sleep(0.05)
    p2 = start(["bench/fetch.sh", "demo"], stdout=open(log + ".2", "w"), stderr=subprocess.STDOUT)
    deadline = time.monotonic() + 60
    while not waiting(2):
        if (rc := ended(p2)) is not None:
            sys.exit(f"a second fetch ended (exit {rc}) while the first was downloading under the lock")
        if time.monotonic() > deadline:
            sys.exit("a second fetch was not seen waiting for the first one'"'"'s lock within 60 s" + "".join(denied))
        time.sleep(0.05)
    open(curl_go, "w").close()
    # At the publication of the repaired tree, the second still waits.
    deadline = time.monotonic() + 120
    while not os.path.exists(mv_at):
        if (rc := ended(p)) is not None or time.monotonic() > deadline:
            sys.exit(f"the fetch did not reach the publication of the tree (exit {rc})")
        time.sleep(0.05)
    if ended(p2) is not None or not waiting(2):
        sys.exit("a second fetch did not wait while the first published the repaired tree" + "".join(denied))
    open(mv_go, "w").close()
    # And at its scan for unlisted files, after the publication.
    deadline = time.monotonic() + 120
    while not os.path.exists(find_at):
        if (rc := ended(p)) is not None or time.monotonic() > deadline:
            sys.exit(f"the fetch did not reach its scan for unlisted files (exit {rc})")
        time.sleep(0.05)
    if ended(p2) is not None or not waiting(2):
        sys.exit("a second fetch did not wait while the first checked the published tree" + "".join(denied))
    open(find_go, "w").close()
    if (rc := wait_unreaped(p, 120)) != 0:
        sys.exit(f"the fetch failed (exit {rc}) after the lock was released")
    if (rc := wait_unreaped(p2, 120)) != 0:
        sys.exit(f"the second fetch failed (exit {rc}) after the first one")
    with open(a_c) as f:
        if f.read().splitlines()[-1:] == ["x"]:
            sys.exit("the fetch did not repair the tree after the lock was released")
    with open(arch, "rb") as f, open(good, "rb") as g:
        if f.read() != g.read() or not os.path.exists(curl_log):
            sys.exit("the fetch did not download the archive again after the lock was released")
finally:
    # Each group, even if its leader has exited (a descendant may remain),
    # its leader not yet reaped; then the leader is reaped.
    for q in procs:
        try:
            os.killpg(q.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        q.wait()
' "$t/cache/.lock.demo" "$u/a.c" "$t/v.log" "$t/nonet.log" "$t/cache/demo/demo.tar.gz" "$t/good.tar.gz" "$t/curl-go" \
  "$t/flock.pids" "$t/mv-at" "$t/mv-go" "$t/find-at" "$t/find-go" 2> "$t/lock.err" \
  && pass "fetch.sh waits for a record's lock before downloading or replacing, then the same fetch repairs the record, holding the lock throughout; --verify-only waits for it" \
  || fail "fetch.sh and the record's lock: $(tail -1 "$t/lock.err")"
cp "$t/good.tar.gz" "$t/cache/demo/demo.tar.gz"; bench/fetch.sh demo > /dev/null 2>&1
# nightly caches the cache's entries, all but build, results, .tmp.* and
# .lock.*, not the directory (whose exclusions tar would not apply).
python3 -I -c '
import re, sys
wf = open(sys.argv[1]).read()
m = re.search(r"(?m)- name: Restore benchmark downloads\n(?:        [^\n]*\n)*?        with:\n          path: \|\n((?:            [^\n]*\n)+)", wf)
want = [".cache/bench/*", "!.cache/bench/build", "!.cache/bench/results", "!.cache/bench/.tmp.*", "!.cache/bench/.lock.*"]
sys.exit(0 if m and [l.strip() for l in m.group(1).splitlines()] == want else 1)
' .github/workflows/nightly.yml && pass "nightly.yml caches the benchmark cache's entries, the build, results, scratch and locks excluded" \
  || fail "nightly.yml: the benchmark cache paths"

# --- run.sh as documented. Before building, it verifies exactly the
#     records the selected workloads and the compile-time experiment use.
bench/run.sh --cc gcc --help > "$t/help.txt" 2>&1 && grep -q -- "--size-only" "$t/help.txt" \
  && pass "run.sh --cc gcc --help" || fail "run.sh --help: $(tail -3 "$t/help.txt")"
BENCH_CACHE="$t/empty" bench/run.sh --cc gcc --list > "$t/list.txt" 2>&1 && grep -q "^coremark " "$t/list.txt" \
  && pass "run.sh --cc gcc --list (needs no inputs)" || fail "run.sh --list: $(tail -3 "$t/list.txt")"
bench/run.sh --list > "$t/list.txt" 2>&1 && grep -q "^coremark " "$t/list.txt" \
  && pass "run.sh --list (needs no --cc)" || fail "run.sh --list without --cc: $(tail -3 "$t/list.txt")"
bench/run.sh -O1 > "$t/nocc.log" 2>&1 && fail "run.sh without --cc must be refused" \
  || { grep -q "required: --cc" "$t/nocc.log" && pass "run.sh without --cc refused" || fail "run.sh without --cc: wrong diagnostic"; }
if BENCH_CACHE="$t/empty" bench/run.sh --cc gcc --workloads bg-nbody --cpu -1 --out "$rel/e.json" > "$t/e.log" 2>&1; then fail "run.sh with an empty cache must refuse"
else grep -q "inputs missing or corrupt" "$t/e.log" && [ ! -e "$t/e.json" ] && pass "run.sh refuses unverified inputs" || fail "run.sh empty cache: wrong diagnostic"; fi
rm -rf "$t/empty"
bench/run.sh --cc gcc --workloads coremark --compile-time-only > /dev/null 2>&1 \
  && fail "run.sh: --workloads with --compile-time-only must be rejected" || pass "run.sh rejects contradictory options"
for tag in ../escape /tmp/escape a/b .hidden; do
  if bench/run.sh --cc gcc --compile-time-only --tag "$tag" --cpu -1 > "$t/tag.log" 2>&1; then
    fail "run.sh --tag $tag must be rejected"
  elif grep -q "must be one path component" "$t/tag.log"; then pass "run.sh rejects --tag $tag"
  else fail "run.sh --tag $tag: wrong diagnostic"; fi
done
# A used record whose kind is not bench: fetch.sh would skip it in a
# kind-filtered run, so run.sh must refuse it by name (kind mismatch).
awk '{ print } /^\[coremark\]$/ { getline; print "kind: tool" }' "$t/MANIFEST" > "$t/MANIFEST-kind"
if BENCH_MANIFEST="$t/MANIFEST-kind" bench/run.sh --cc gcc --workloads coremark --mode smoke --cpu -1 \
     --reps 1 --warmup 0 --out "$rel/kind.json" > "$t/kind.log" 2>&1; then
  fail "run.sh must refuse a used record of kind tool"
elif grep -q "kind mismatch: record \[coremark\] is 'kind: tool'" "$t/kind.log" && [ ! -e "$t/kind.json" ]; then
  pass "run.sh refuses a used record of kind tool"
else fail "run.sh kind tool: wrong diagnostic: $(tail -2 "$t/kind.log")"; fi
BENCH_MANIFEST="$t/MANIFEST-kind" bench/fetch.sh --verify-only --kind=bench coremark > "$t/kind.log" 2>&1 \
  && fail "fetch.sh --kind=bench must refuse a tool record" \
  || { grep -q "kind mismatch" "$t/kind.log" && pass "fetch.sh --kind=bench refuses a tool record" \
       || fail "fetch.sh --kind=bench: wrong diagnostic"; }
# --- Downloads, offline, through a stand-in curl on PATH: it records its
#     arguments, its standard input and whether GITHUB_TOKEN is in its
#     environment, and writes STUB_BODY to its -o file (for the API only
#     when asked for the raw media type; a JSON envelope otherwise). Its
#     responses, one per call, come from STUB_STATUS (space-separated, the
#     last one repeated; 200 by default). A file pinned at a commit on
#     raw.githubusercontent.com goes through the GitHub API with
#     GITHUB_TOKEN, the Authorization header on curl's stdin only (not in
#     its arguments, environment or a shell trace), and otherwise to its
#     own URL, unauthenticated.
mkdir -p "$t/dl/bin" "$t/dl/cache"
cat > "$t/dl/bin/curl" <<'EOF2'
#!/usr/bin/env bash
n=$(( $(cat "$STUB_LOG.n" 2> /dev/null || echo 0) + 1 )); echo "$n" > "$STUB_LOG.n"
printf '%s\n' "$@" > "$STUB_LOG.args"
if [ -n "${GITHUB_TOKEN+x}" ]; then echo set > "$STUB_LOG.env"; else : > "$STUB_LOG.env"; fi
out= hdr= k=0 raw=0 prev= url=
for a in "$@"; do
  case "$prev" in -o) out=$a ;; -D) hdr=$a ;; esac
  [ "$a" = -K ] && k=1
  [ "$a" = 'Accept: application/vnd.github.raw+json' ] && raw=1
  prev=$a; url=$a
done
if [ "$k" = 1 ]; then cat > "$STUB_LOG.stdin"; else : > "$STUB_LOG.stdin"; fi
read -r -a sts <<< "${STUB_STATUS:-200}"
st=${sts[$(( n <= ${#sts[@]} ? n - 1 : ${#sts[@]} - 1 ))]}
printf 'HTTP/2 %s\r\ncontent-type: text/plain\r\n\r\n' "$st" > "$hdr"
[ "$st" = 200 ] || exit 22
case "$url" in
  https://api.github.com/*) if [ "$raw" = 1 ]; then printf '%s' "$STUB_BODY" > "$out"; else printf '{"content": ""}\n' > "$out"; fi ;;
  *) printf '%s' "$STUB_BODY" > "$out" ;;
esac
EOF2
chmod +x "$t/dl/bin/curl"
dl_sha=$(printf 'payload\n' | sha256sum | cut -c1-64)
dl_rev=0123456789abcdef0123456789abcdef01234567
printf '[dl]\nkind: bench\nfetch: %s d/f.c https://raw.githubusercontent.com/o/r/%s/d/f.c\n' "$dl_sha" "$dl_rev" > "$t/dl/MANIFEST"
printf '[dl]\nkind: bench\nfetch: %s d/f.c https://raw.githubusercontent.com/o/r/main/d/f.c\n' "$dl_sha" > "$t/dl/MANIFEST-branch"
dl() { # env assignments for the run, then the command
  rm -rf "$t/dl/cache/dl" "$t/dl/log.n"
  timeout 120 env PATH="$t/dl/bin:$PATH" STUB_LOG="$t/dl/log" STUB_BODY=$'payload\n' BENCH_CACHE="$t/dl/cache" \
    BENCH_MANIFEST="$t/dl/MANIFEST" "$@" > "$t/dl/out.log" 2>&1
}
dl_tok=ghs_TESTtoken123
if dl GITHUB_TOKEN=$dl_tok bash -x bench/fetch.sh dl \
   && [ "$(head -1 "$t/dl/log.args")" = -q ] && has -qxF -- "https://api.github.com/repos/o/r/contents/d/f.c?ref=$dl_rev" < "$t/dl/log.args" \
   && has -qF "Authorization: Bearer $dl_tok" < "$t/dl/log.stdin" && [ ! -s "$t/dl/log.env" ] \
   && ! grep -qF "$dl_tok" "$t/dl/log.args" "$t/dl/out.log" && [ "$(cat "$t/dl/cache/dl/d/f.c")" = payload ]; then
  pass "fetch.sh: a raw pin goes through the GitHub API, the token only in curl's stdin (not its arguments, environment or a trace)"
else fail "fetch.sh: authenticated download: $(tail -3 "$t/dl/out.log")"; fi
if dl env -u GITHUB_TOKEN bash bench/fetch.sh dl \
   && has -qxF -- "https://raw.githubusercontent.com/o/r/$dl_rev/d/f.c" < "$t/dl/log.args" && has -qxF -- --retry < "$t/dl/log.args" \
   && ! has -qxF -- -K < "$t/dl/log.args" && [ ! -s "$t/dl/log.stdin" ] && [ "$(cat "$t/dl/cache/dl/d/f.c")" = payload ]; then
  pass "fetch.sh: without GITHUB_TOKEN a raw pin is fetched from raw, unauthenticated, with curl's retries"
else fail "fetch.sh: unauthenticated download: $(tail -3 "$t/dl/out.log")"; fi
if dl GITHUB_TOKEN=$dl_tok BENCH_MANIFEST="$t/dl/MANIFEST-branch" bash bench/fetch.sh dl \
   && has -qxF -- "https://raw.githubusercontent.com/o/r/main/d/f.c" < "$t/dl/log.args" \
   && ! has -qxF -- -K < "$t/dl/log.args" && [ ! -s "$t/dl/log.stdin" ] && [ ! -s "$t/dl/log.env" ]; then
  pass "fetch.sh: with GITHUB_TOKEN, a URL outside the API's grammar (a branch) is fetched as it is, without the token"
else fail "fetch.sh: token-present fallback: $(tail -3 "$t/dl/out.log")"; fi
if dl GITHUB_TOKEN=$dl_tok STUB_BODY=other bash bench/fetch.sh dl; then fail "fetch.sh: a downloaded file with the wrong checksum must be refused"
elif grep -q "checksum mismatch" "$t/dl/out.log" && [ ! -e "$t/dl/cache/dl/d/f.c" ]; then
  pass "fetch.sh: an authenticated download is checksum-verified"
else fail "fetch.sh: authenticated checksum mismatch: wrong diagnostic: $(tail -2 "$t/dl/out.log")"; fi
if dl GITHUB_TOKEN=$dl_tok STUB_STATUS="503 200" bash bench/fetch.sh dl && [ "$(cat "$t/dl/log.n")" = 2 ] \
   && grep -q "attempt 1 failed" "$t/dl/out.log" && [ "$(cat "$t/dl/cache/dl/d/f.c")" = payload ]; then
  pass "fetch.sh: through the API, a 503 is retried"
else fail "fetch.sh: API 503 retry: $(tail -3 "$t/dl/out.log")"; fi
for dl_st in 403 404; do
  if dl GITHUB_TOKEN=$dl_tok STUB_STATUS=$dl_st bash bench/fetch.sh dl; then fail "fetch.sh: an API $dl_st must fail the download"
  elif grep -q "download failed" "$t/dl/out.log" && [ "$(cat "$t/dl/log.n")" = 1 ]; then
    pass "fetch.sh: an API $dl_st that is not a rate limit fails at once"
  else fail "fetch.sh: API $dl_st: wrong diagnostic: $(tail -2 "$t/dl/out.log")"; fi
done
if dl GITHUB_TOKEN='a"b' bash bench/fetch.sh dl; then fail "fetch.sh: a malformed GITHUB_TOKEN must be refused"
elif grep -q "GITHUB_TOKEN has characters" "$t/dl/out.log" && ! grep -qF 'a"b' "$t/dl/out.log"; then
  pass "fetch.sh: a malformed GITHUB_TOKEN is refused, unprinted"
else fail "fetch.sh: malformed token: wrong diagnostic: $(tail -2 "$t/dl/out.log")"; fi

# A checksum mismatch in a used record fails the run before any build; the
# same mismatch in a record the run does not use does not.
cp "$t/cache/coremark/core_util.c" "$t/core_util.c.good"
printf 'int planted;\n' >> "$t/cache/coremark/core_util.c"
if bench/run.sh --cc gcc --workloads coremark --mode smoke --cpu -1 --reps 1 --warmup 0 \
     --out "$rel/sum.json" > "$t/sum.log" 2>&1; then fail "run.sh must refuse a checksum mismatch in a used record"
elif grep -q "checksum mismatch\|missing or corrupt in cache" "$t/sum.log" && [ ! -e "$t/sum.json" ]; then
  pass "run.sh refuses a checksum mismatch in a used record"
else fail "run.sh checksum mismatch: wrong diagnostic: $(tail -2 "$t/sum.log")"; fi
bench/run.sh --cc gcc -O1 --compile-time-only --compile-reps 1 --cpu -1 --out "$rel/unused.json" > "$t/unused.log" 2>&1 \
  && pass "run.sh verifies only the records it uses" || fail "run.sh unused record: $(tail -2 "$t/unused.log")"
# --host-note is recorded as host.note (bench/run-all.sh's shared-host
# runs); without it there is none.
bench/run.sh --cc gcc -O1 --compile-time-only --compile-reps 1 --cpu -1 --host-note "the test host" \
  --out "$rel/note.json" > "$t/note.log" 2>&1 \
  && py -c 'import json, sys
a, b = (json.load(open(p)) for p in sys.argv[1:])
assert a["host"]["note"] == "the test host" and "note" not in b["host"]' "$t/note.json" "$t/unused.json" \
  && pass "run.sh --host-note: recorded as host.note, and absent without it" \
  || fail "run.sh --host-note: $(tail -2 "$t/note.log")"
cp "$t/core_util.c.good" "$t/cache/coremark/core_util.c"

# A compiler named by a relative path (a wrapper around gcc).
printf '#!/bin/sh\nexec gcc "$@"\n' > "$t/bin/mycc"; chmod +x "$t/bin/mycc"

# CCC_OVERRIDE_OPTIONS, CL and _CL_ (which can rewrite Clang's options
# behind its command line; the last two in CL mode) never reach the
# compiler: not its version probe, not a compile, not the link; and the
# results record that run.py cleared them.
# Each variable run.py removes (bench/run.py UNSET_ENV, RUN_UNSET_ENV and
# SEARCH_UNSET_ENV), set in the parent; the wrapper, a child of run.py
# like every compile, link and benchmark run, notes any it still sees.
envvars="CCC_OVERRIDE_OPTIONS CL _CL_ LUA_INIT LUA_INIT_5_4 CPATH C_INCLUDE_PATH CPLUS_INCLUDE_PATH OBJC_INCLUDE_PATH LIBRARY_PATH GCC_EXEC_PREFIX COMPILER_PATH DEPENDENCIES_OUTPUT SUNPRO_DEPENDENCIES"
mkdir -p "$t/cpath-poison"
printf '#error "a header from CPATH was read"\n' > "$t/cpath-poison/stdio.h"
printf '#!/bin/sh\nfor v in %s; do eval "[ -z \\"\\${$v+x}\\" ]" || echo "$v: $*" >> "%s/envcc.seen"; done\nexec gcc "$@"\n' \
  "$envvars" "$t" > "$t/bin/envcc"
chmod +x "$t/bin/envcc"; rm -f "$t/envcc.seen"
if CCC_OVERRIDE_OPTIONS=O3 CL=/O2 _CL_=-O3 LUA_INIT="error('x')" LUA_INIT_5_4="error('x')" \
     CPATH="$t/cpath-poison" C_INCLUDE_PATH="$t/cpath-poison" CPLUS_INCLUDE_PATH="$t/cpath-poison" \
     OBJC_INCLUDE_PATH="$t/cpath-poison" LIBRARY_PATH="$t/cpath-poison" GCC_EXEC_PREFIX="$t/cpath-poison/" \
     COMPILER_PATH="$t/cpath-poison" DEPENDENCIES_OUTPUT="$t/cpath-poison/deps" SUNPRO_DEPENDENCIES="$t/cpath-poison/deps2" \
     bench/run.sh --cc "$t/bin/envcc" -O1 --workloads coremark --mode smoke --cpu -1 --reps 1 \
     --warmup 0 --out "$rel/envcc.json" > "$t/envcc.log" 2>&1 && [ ! -e "$t/envcc.seen" ] \
   && [ ! -e "$t/cpath-poison/deps" ] && [ ! -e "$t/cpath-poison/deps2" ] \
   && json_has "$t/envcc.json" 'd["protocol"]["unset_env"] == ["CCC_OVERRIDE_OPTIONS", "CL", "_CL_", "LUA_INIT", "LUA_INIT_5_4", "CPATH", "C_INCLUDE_PATH", "CPLUS_INCLUDE_PATH", "OBJC_INCLUDE_PATH", "LIBRARY_PATH", "GCC_EXEC_PREFIX", "COMPILER_PATH", "DEPENDENCIES_OUTPUT", "SUNPRO_DEPENDENCIES"] and d["workloads"]["coremark"]'; then
  pass "run.sh removes Clang's override variables, Lua's startup variables and GCC's search-path variables (a poisoning CPATH set in the parent) from every child, and records them"
else fail "run.sh CCC_OVERRIDE_OPTIONS: $(cat "$t/envcc.seen" 2>/dev/null | head -2) $(tail -2 "$t/envcc.log")"; fi

# A Clang 16+ whose default configuration file changes what --version
# prints (-dumpmachine) is probed with the run's --no-default-config, so
# the results carry its version banner.
printf '#!/bin/sh\ncase "$*" in "--no-default-config --version") echo "clang version 18.1.8"; exit 0;; "--version") echo x86_64-pc-linux-gnu; exit 0;; esac\n[ "$1" = --no-default-config ] && shift\nexec gcc "$@"\n' > "$t/bin/cfgcc"
chmod +x "$t/bin/cfgcc"
if bench/run.sh --cc "$t/bin/cfgcc" --no-default-config -O1 --workloads coremark --mode smoke --cpu -1 --reps 1 --compile-reps 0 \
     --warmup 0 --out "$rel/cfgcc.json" > "$t/cfgcc.log" 2>&1 \
   && json_has "$t/cfgcc.json" 'd["cc_version"] == "clang version 18.1.8" and d["workloads"]["coremark"]'; then
  pass "run.sh probes the compiler's version with the run's --no-default-config"
else fail "run.sh --no-default-config version probe: $(tail -2 "$t/cfgcc.log")"; fi

# --- Relative paths: the build runs in its own directory, so a relative
#     compiler path and a relative BENCH_CACHE must be resolved first.
bench/run.sh --cc "$rel/bin/mycc" -O1 --compile-time-only --compile-reps 1 --cpu -1 \
    --out "$rel/relcc.json" > "$t/relcc.log" 2>&1 \
  && json_has "$t/relcc.json" '"sqlite3.c" in d["compile_time"]' \
  && pass "relative --cc path" || fail "relative --cc path: $(tail -3 "$t/relcc.log")"
bench/run.sh --cc gcc -O1 --compile-time-only --compile-reps 1 --cpu -1 \
    --out "$rel/relcache.json" > "$t/relcache.log" 2>&1 \
  && json_has "$t/relcache.json" '"sqlite3.c" in d["compile_time"]' \
  && pass "relative BENCH_CACHE" || fail "relative BENCH_CACHE: $(tail -3 "$t/relcache.log")"

# --- --compile-input naming a cached file is verified against its owning
#     record (relative, absolute, and through a symlink from outside the
#     cache); one outside the cache needs no cache.
sq="$rel/cache/sqlite/unpacked/sqlite-amalgamation-3550000/sqlite3.c"
ln -sf "$root/$sq" "$t/sqlink.c"; ci_n=0
ci_run() { # compile-input out-name
  bench/run.sh --cc gcc -O1 --compile-time-only --compile-reps 1 --cpu -1 \
    --compile-input="$1" --out "$rel/$2.json" > "$t/$2.log" 2>&1
}
ci_run "$sq" ci-good && json_has "$t/ci-good.json" "\"$sq\" in d[\"compile_time\"]" \
  && pass "--compile-input of an intact cached file" || fail "--compile-input cached, intact: $(tail -3 "$t/ci-good.log")"
cp "$root/$sq" "$t/sqlite3.c.good"; printf 'int planted;\n' >> "$root/$sq"
for v in "$sq" "$root/$sq" "--src=$sq" "$t/sqlink.c"; do
  n=ci-bad-$((++ci_n))
  if ci_run "$v" "$n"; then fail "--compile-input=$v: a modified cached file must be refused"
  elif grep -q "inputs missing or corrupt" "$t/$n.log" && grep -q "sqlite" "$t/$n.log" && [ ! -e "$t/$n.json" ]; then
    pass "--compile-input=${v#"$root/"}: modified cached file refused"
  else fail "--compile-input=$v, modified: wrong diagnostic: $(tail -2 "$t/$n.log")"; fi
done
# A directory symlink followed by `..` (twentieth review): the kernel
# follows the symlink first, so "$t/sqdir/../sqlite-amalgamation-3550000/sqlite3.c"
# is the cached file, while a lexical collapse names the decoy
# "$t/sqlite-amalgamation-3550000/sqlite3.c" outside the cache. Both the
# check and the compiler must name the cached (modified) file: refused.
ln -sfn "$root/$(dirname "$sq")" "$t/sqdir"
mkdir -p "$t/sqlite-amalgamation-3550000"; printf '#error decoy\n' > "$t/sqlite-amalgamation-3550000/sqlite3.c"
for v in "$rel/sqdir/../sqlite-amalgamation-3550000/sqlite3.c" "--src=$t/sqdir/../sqlite-amalgamation-3550000/sqlite3.c"; do
  n=ci-bad-$((++ci_n))
  if ci_run "$v" "$n"; then fail "--compile-input=$v: a modified cached file named through symlink/.. must be refused"
  elif grep -q "inputs missing or corrupt" "$t/$n.log" && grep -q "sqlite" "$t/$n.log" && [ ! -e "$t/$n.json" ]; then
    pass "--compile-input=${v#"$root/"}: modified cached file named through a directory symlink and .. refused"
  else fail "--compile-input=$v, symlink/..: wrong diagnostic: $(tail -2 "$t/$n.log")"; fi
done
# A filename containing "=" (twenty-first review) is one path: the text
# after "=" is not a second one. Here it names the (modified) cached file,
# but the input is the file outside the cache, which needs no record.
eqf="$rel/eq/x=$sq"; mkdir -p "$(dirname "$eqf")"; printf 'int eq_named;\n' > "$eqf"
ci_run "$eqf" ci-eq \
  && json_has "$t/ci-eq.json" "\"$eqf\" in d[\"compile_time\"]" \
  && pass "--compile-input of a file whose name contains = is one path" \
  || fail "--compile-input with = in the filename: $(tail -3 "$t/ci-eq.log")"
rm -rf "$t/eq"
cp "$t/sqlite3.c.good" "$root/$sq"; rm -f "$t/sqlink.c"
# Intact, the same path is the cached file, compiled as named.
ci_run "$rel/sqdir/../sqlite-amalgamation-3550000/sqlite3.c" ci-dotdot \
  && json_has "$t/ci-dotdot.json" 'd["protocol"]["compile_input"].endswith("sqdir/../sqlite-amalgamation-3550000/sqlite3.c")' \
  && pass "--compile-input through a directory symlink and .. of an intact cached file" \
  || fail "--compile-input symlink/.., intact: $(tail -3 "$t/ci-dotdot.log")"
rm -rf "$t/sqdir" "$t/sqlite-amalgamation-3550000"
mkdir -p "$rel/cache/build"; printf 'int x;\n' > "$rel/cache/build/stray.c"
ci_run "$rel/cache/build/stray.c" ci-norec \
  && fail "--compile-input of a cached file owned by no record must be refused" \
  || { grep -q "no record \[build\]" "$t/ci-norec.log" && pass "--compile-input of a cached file owned by no record refused" \
       || fail "--compile-input no record: wrong diagnostic: $(tail -2 "$t/ci-norec.log")"; }
rm -f "$rel/cache/build/stray.c"
BENCH_CACHE="$t/nocache" ci_run "$rel/src/pkg/a.c" ci-outside \
  && json_has "$t/ci-outside.json" "\"$rel/src/pkg/a.c\" in d[\"compile_time\"]" \
  && pass "--compile-input outside the cache needs no cache" \
  || fail "--compile-input outside the cache: $(tail -3 "$t/ci-outside.log")"
rm -rf "$t/nocache"
# A record directory that is a symlink out of the cache (twenty-second
# review): a cached file named through it, or by its resolved name, still
# belongs to [sqlite]. fetch.sh refuses every symlinked record directory
# (twenty-third review: its unlisted-file scan does not follow the link),
# so intact or modified, the input is refused.
mv "$t/cache/sqlite" "$t/sqext"; ln -s "$t/sqext" "$t/cache/sqlite"
if bench/fetch.sh --verify-only sqlite > "$t/reclink-fetch.log" 2>&1; then
  fail "fetch.sh --verify-only of a symlinked record directory must be refused"
elif grep -q "record directory .* is a symlink" "$t/reclink-fetch.log"; then
  pass "fetch.sh --verify-only refuses a symlinked record directory"
else fail "fetch.sh symlinked record: wrong diagnostic: $(tail -2 "$t/reclink-fetch.log")"; fi
# An unlisted C file beside a verified one in the link's target is never
# accepted (the case the twenty-third review found).
printf 'int stray;\n' > "$t/sqext/unpacked/sqlite-amalgamation-3550000/stray.c"
bench/fetch.sh --verify-only sqlite > /dev/null 2>&1 \
  && fail "fetch.sh: unlisted file in a symlinked record directory accepted" \
  || pass "fetch.sh: unlisted file in a symlinked record directory refused"
for v in "$sq" "$t/sqext/unpacked/sqlite-amalgamation-3550000/sqlite3.c" \
         "$t/sqext/unpacked/sqlite-amalgamation-3550000/stray.c"; do
  n=ci-bad-$((++ci_n))
  if ci_run "$v" "$n"; then fail "--compile-input=$v: a file of a symlinked record directory must be refused"
  elif grep -q "refused: .*symlink" "$t/$n.log" && [ ! -e "$t/$n.json" ]; then
    pass "--compile-input=${v#"$root/"}: file of a symlinked record directory refused"
  else fail "--compile-input=$v, symlinked record: wrong diagnostic: $(tail -2 "$t/$n.log")"; fi
done
rm -f "$t/sqext/unpacked/sqlite-amalgamation-3550000/stray.c"
rm "$t/cache/sqlite"; mv "$t/sqext" "$t/cache/sqlite"
# A symlink inside a real record directory (twenty-fourth review): the
# compiler's argument resolves outside the cache, so a check of the
# resolved path alone found no record. Any name inside the cache that is
# a symlink is refused, a subdirectory or the file itself.
sqd="$rel/cache/sqlite/unpacked/sqlite-amalgamation-3550000"
mkdir -p "$t/subext"; printf 'int subext;\n' > "$t/subext/x.c"
ln -s "$t/subext" "$root/$sqd/ext"; ln -s "$t/subext/x.c" "$root/$sqd/x.c"
for v in "$sqd/ext/x.c" "$root/$sqd/ext/x.c" "--src=$sqd/ext/x.c" "$sqd/x.c"; do
  n=ci-bad-$((++ci_n))
  if ci_run "$v" "$n"; then fail "--compile-input=$v: a name through a symlink inside the cache must be refused"
  elif grep -q "refused: .*a symlink inside the bench cache" "$t/$n.log" && [ ! -e "$t/$n.json" ]; then
    pass "--compile-input=${v#"$root/"}: name through a symlink inside a record directory refused"
  else fail "--compile-input=$v, symlink in record: wrong diagnostic: $(tail -2 "$t/$n.log")"; fi
done
rm -f "$root/$sqd/ext" "$root/$sqd/x.c"; rm -rf "$t/subext"
# Only manifest record directories confer ownership (twenty-fourth
# review): a symlinked $BENCH_CACHE/results is no record, so a file in its
# target, named from outside the cache, is an ordinary outside input.
mv "$t/cache/results" "$t/resext" 2>/dev/null || mkdir -p "$t/resext"
ln -s "$t/resext" "$t/cache/results"; printf 'int resext;\n' > "$t/resext/r.c"
ci_run "$rel/resext/r.c" ci-resext \
  && json_has "$t/ci-resext.json" "\"$rel/resext/r.c\" in d[\"compile_time\"]" \
  && pass "--compile-input in the target of a symlinked non-record cache directory is an outside input" \
  || fail "--compile-input, symlinked results/: $(tail -3 "$t/ci-resext.log")"
rm -f "$t/resext/r.c" "$t/cache/results"; mv "$t/resext" "$t/cache/results"
# BENCH_CACHE through a directory symlink followed by `..` (twenty-third
# review): the kernel follows the link first, so "$t/cl/../cache" is
# "$t/deep/cache", not the lexical "$t/cache". run.py must check
# ownership against, and have fetch.sh verify, the same directory: a
# modified file in "$t/deep/cache" is refused, the intact copy accepted.
mkdir -p "$t/deep/x"; cp -a "$t/cache" "$t/deep/cache"; rm -rf "$t/deep/cache/build" "$t/deep/cache/results"
ln -sfn "$t/deep/x" "$t/cl"
dsq="$t/deep/cache/sqlite/unpacked/sqlite-amalgamation-3550000/sqlite3.c"
BENCH_CACHE="$rel/cl/../cache" ci_run "$dsq" ci-cachedd-good \
  && json_has "$t/ci-cachedd-good.json" "\"$dsq\" in d[\"compile_time\"]" \
  && pass "BENCH_CACHE through a directory symlink and .., intact" \
  || fail "BENCH_CACHE symlink/.., intact: $(tail -3 "$t/ci-cachedd-good.log")"
printf 'int planted;\n' >> "$dsq"
n=ci-bad-$((++ci_n))
if BENCH_CACHE="$rel/cl/../cache" ci_run "$dsq" "$n"; then
  fail "BENCH_CACHE symlink/..: a modified cached file must be refused"
elif grep -q "inputs missing or corrupt" "$t/$n.log" && grep -q "sqlite" "$t/$n.log" && [ ! -e "$t/$n.json" ]; then
  pass "BENCH_CACHE through a directory symlink and ..: modified cached file refused"
else fail "BENCH_CACHE symlink/..: wrong diagnostic: $(tail -2 "$t/$n.log")"; fi
rm -rf "$t/deep" "$t/cl"
# A GCC response file (@FILE) names arguments that are not checked:
# refused, also as an option's value, before anything is built.
printf '%s\n' "$root/$sq" > "$t/args.rsp"
for v in "@$t/args.rsp" "@$rel/args.rsp" "--src=@$t/args.rsp"; do
  n=ci-rsp-$((++ci_n))
  if ci_run "$v" "$n"; then fail "--compile-input=$v: a response file must be refused"
  elif grep -q "response files" "$t/$n.log" && [ ! -e "$t/$n.json" ]; then
    pass "--compile-input=${v#"$root/"}: response file refused"
  else fail "--compile-input=$v, response file: wrong diagnostic: $(tail -2 "$t/$n.log")"; fi
done
rm -f "$t/args.rsp"
# A path relative to the compile directory on a fresh tag (twenty-fifth
# review): that directory did not exist when the input was checked, so the
# check skipped the name and the compiler then opened the modified cached
# file unverified. A non-option is now resolved from the caller's
# directory only (where this name does not exist: the compile fails and
# no time is recorded), and an option's VALUE is checked from the created
# compile directory (a name through it lies in the cache's build/, no
# record: refused).
cp "$root/$sq" "$t/sqlite3.c.good"; printf 'int planted;\n' >> "$root/$sq"
bdrel="../../../sqlite/unpacked/sqlite-amalgamation-3550000/sqlite3.c"
for v in "$bdrel" "--src=$bdrel"; do
  n=ci-fresh-$((++ci_n)); rm -rf "$t/cache/build/fresh-$n"
  if bench/run.sh --cc gcc -O1 --compile-time-only --compile-reps 1 --cpu -1 --tag "fresh-$n" \
       --compile-input="$v" --out "$rel/$n.json" > "$t/$n.log" 2>&1; then
    fail "--compile-input=$v on a fresh tag: a modified cached file must not be compiled"
  elif case $v in
         -*) grep -q "inputs missing or corrupt" "$t/$n.log" && [ ! -e "$t/$n.json" ];;
         *) grep -q "compile failed" "$t/$n.log" && grep -q "No such file" "$t/$n.log" \
              && json_has "$t/$n.json" '"compile-time" in d["failures"] and "compile_time" not in d';;
       esac; then
    pass "--compile-input=$v on a fresh tag: the modified cached file is not compiled"
  else fail "--compile-input=$v on a fresh tag: wrong diagnostic: $(tail -2 "$t/$n.log")"; fi
  rm -rf "$t/cache/build/fresh-$n"
done
cp "$t/sqlite3.c.good" "$root/$sq"

# --- CoreMark's run rules in target mode, on the fake's output.
cm_run() { # FAKE_COREMARK-value mode
  FAKE_COREMARK=$1 bench/run.sh --cc gcc -O1 --workloads coremark --mode "$2" --reps 1 --warmup 0 \
    --cpu -1 --out "$rel/cm-$1-$2.json" > "$t/cm.log" 2>&1
}
cm_run ok target
json_has "$t/cm-ok-target.json" 'd["workloads"]["coremark"]["check"] == "ok" and d["workloads"]["coremark"]["validation_run"]["status"] == "ok" and d["workloads"]["coremark"]["args"][3] == "400000" and not d["failures"]' \
  && pass "CoreMark target mode accepts validated performance and validation runs" \
  || fail "CoreMark target mode, valid output: $(tail -3 "$t/cm.log")"
for fault in perf-short val-short perf-crc val-crc; do
  cm_run $fault target
  json_has "$t/cm-$fault-target.json" '"coremark" in d["failures"] and "coremark" not in d["workloads"]' \
    && pass "CoreMark target mode rejects $fault" || fail "CoreMark target mode accepted $fault"
done
cm_run all-short smoke
json_has "$t/cm-all-short-smoke.json" 'd["workloads"]["coremark"]["check"] == "ok" and d["workloads"]["coremark"]["args"][3] == "20000"' \
  && pass "CoreMark smoke mode accepts a too-short run" || fail "CoreMark smoke mode: $(tail -3 "$t/cm.log")"

# --- --size-only measures sizes after the build and runs nothing: not the
#     compile-time experiment, not the reference or validation runs (here
#     both would fail: the reference output is wrong and the fake CoreMark
#     validation run too short).
printf 'not nbody\n' > "$t/cache/benchmarksgame/nbody-output.txt"
gen_manifest "$t/MANIFEST-size"
FAKE_COREMARK=val-short BENCH_MANIFEST="$t/MANIFEST-size" bench/run.sh --cc gcc -O0 --size-only --cpu -1 --out "$rel/size.json" > /dev/null 2>&1
if json_has "$t/size.json" 'all("exe" in d["workloads"][n]["size"] and n not in d["failures"] and "reference_check" not in d["workloads"][n] and "validation_run" not in d["workloads"][n] for n in ("bg-nbody", "coremark")) and "compile_time" not in d and "compile-time" not in d["failures"] and d["protocol"]["size_only"]'; then
  pass "--size-only: sizes only, no runs, no compile-time experiment"
else fail "--size-only"; fi
printf 'nbody\n' > "$t/cache/benchmarksgame/nbody-output.txt"
# A full run: the fake nbody passes its small reference check but its timed
# output is not the recorded one, so it must fail as a wrong output and be
# excluded from any comparison.
bench/run.sh --cc gcc -O0 --cpu -1 --reps 1 --warmup 0 --compile-reps 1 --out "$rel/full.json" > /dev/null 2>&1
json_has "$t/full.json" '"compile_time" in d and d["compile_time"]["sqlite3.c"]["per_pass"] is None' \
  && pass "a full run includes the compile-time experiment" || fail "full run: compile time"
json_has "$t/full.json" '"WRONG OUTPUT" in d["failures"]["bg-nbody"] and "bg-nbody" not in d["workloads"]' \
  && pass "a wrong timed output fails the workload" || fail "bg-nbody wrong output not recorded as a failure"
# The classics are this repository's own sources (no manifest record, so
# nothing to fetch or verify): built, run and checked against
# bench/expected.tsv in a full run, and fingerprinted.
json_has "$t/full.json" 'all(d["workloads"][n]["check"] == "ok" and d["workloads"][n]["manifest_record"] == "repo" and d["workloads"][n]["suite"] == "Classics" for n in ("fib", "hanoi")) and all(d["protocol"]["inputs"]["repo"]["scripts/tracker/classics/" + f] == __import__("hashlib").sha256(open("scripts/tracker/classics/" + f, "rb").read()).hexdigest() for f in ("fib.c", "hanoi.c"))' \
  && pass "a full run measures and checks the classics fib and hanoi, with no manifest record" || fail "classics in a full run"
py bench/compare.py "$t/full.json" "$t/full.json" --json "$t/cmp-full.json" > /dev/null \
  && json_has "$t/cmp-full.json" '"bg-nbody" in d["excluded"] and "bg-nbody" not in d["runtime"]' \
  && pass "compare.py excludes a workload with wrong output" || fail "compare.py: wrong-output workload not excluded"

# --- Per-pass timings from the driver's --time-report, on a fixture source
#     compiled through the verified pipeline (its compileUnit pass).
cc="$root/.lake/build/bin/lean-cc"
if [ -x "$cc" ]; then
  bench/run.sh --cc .lake/build/bin/lean-cc -O1 --compile-time-only --compile-reps 2 --cpu -1 \
      --compile-input=tests/fixtures/two-unit/a.c --out "$rel/perpass.json" > "$t/perpass.log" 2>&1
  k=tests/fixtures/two-unit/a.c
  if json_has "$t/perpass.json" 'len(d["compile_time"]["'$k'"]["per_pass"]["reps"]) == 2 and all(any(p["name"].startswith("compileUnit:") and p["name"].endswith("/'$k'") and p["ns"] > 0 for p in r["passes"]) and r["peak_rss_kb"] > 0 for r in d["compile_time"]["'$k'"]["per_pass"]["reps"]) and any(n.startswith("compileUnit:") for n in d["compile_time"]["'$k'"]["per_pass"]["median_ns"])'; then
    pass "compile time records lean-cc's per-pass --time-report"
  else fail "per-pass compile time: $(tail -3 "$t/perpass.log")"; fi
  # codegen-baseline's classification against the real driver's wording
  # and time report: one compiled, one outside the slice (23
  # parameters, [bounds.params]), one with a missing include.
  rc_=$t/codegen-real; mkdir -p "$rc_/tests"
  echo 'int main(void) { return 0; }' > "$rc_/tests/ok.c"
  printf 'int f(%sint w) { return w; }\nint main(void) { return 0; }\n' "$(printf 'int a%s, ' $(seq 1 22))" > "$rc_/tests/rej.c"
  printf '#include "no-such-header.h"\nint main(void) { return 0; }\n' > "$rc_/tests/inc.c"
  # The fixture's rejection is the one meant (the script keeps no
  # diagnostics for a rejected row, so the compiler is asked directly).
  rejok=1
  if ! (cd "$rc_/tests" && "$root/.lake/build/bin/lean-cc" -c rej.c -o "$rc_/rej.o") 2> "$rc_/rej.err" \
    && grep -q '^rej.c:.*\[bounds\.params\]$' "$rc_/rej.err"; then rejok=0; fi
  # A bound that overflows (C17 6.6p4) is a rejection, not a size limit.
  printf 'int a[2147483647 + 1];\nint main(void) { return 0; }\n' > "$rc_/tests/ovf.c"
  # A member past the slice's offset bound is a failure (a limit).
  printf 'struct s { char pad[4611686018427387904ULL]; int m; };\nint f(struct s *p) { return p->m; }\n' > "$rc_/tests/memoff.c"
  # An object past the backend's size bound is a failure (a limit).
  printf 'char big[4611686018427387904ULL];\nint main(void) { return 0; }\n' > "$rc_/tests/big.c"
  rc=0; bash scripts/codegen-baseline.sh --corpus "$rc_" --seeds 0 --reps 1 --out "$rc_/t.tsv" 2> "$rc_/err" || rc=$?
  [ $rc -eq 1 ] && [ $rejok -eq 0 ] && grep -q $'^tests/ok.c\tok\t[1-9]' "$rc_/t.tsv" && grep -q $'^tests/rej.c\trejected' "$rc_/t.tsv" \
    && grep -q $'^tests/inc.c\tfailed' "$rc_/t.tsv" && grep -q $'^tests/ovf.c\trejected' "$rc_/t.tsv" \
    && grep -q $'^tests/big.c\tfailed' "$rc_/t.tsv" && grep -q $'^tests/memoff.c\tfailed' "$rc_/t.tsv" \
    && grep -q 'big.c:.*\[bounds\.size\]$' "$rc_/err" && grep -q 'memoff.c:.*\[slice\.member\]$' "$rc_/err" \
    && pass "codegen-baseline with lean-cc: a compiled row, a rejected row ([bounds.params]), a failed row (missing include), an overflowing bound rejected, an object past the size bound failed, exit 1" \
    || fail "codegen-baseline with lean-cc (rc=$rc): $(tail -n 3 "$rc_/err")"
else
  skip "per-pass compile time and codegen-baseline with lean-cc (lean-cc not built)"
fi

# --- compare.py.
res="$root/bench/results"
# Size-only comparisons have no runtime summary: strict JSON (null, not NaN).
py bench/compare.py "$res/gcc-O1.json" "$res/gcc-Os-size.json" --json "$t/cmp-size.json" > /dev/null \
  && py -c 'import json,sys
def bad(c): raise ValueError("non-standard JSON constant " + c)
d = json.loads(open(sys.argv[1]).read(), parse_constant=bad)
assert d["runtime_geomean"] is None and d["size"], d["runtime_geomean"]' "$t/cmp-size.json" \
  && pass "compare.py --json is strict JSON for a size-only comparison" || fail "compare.py strict JSON"
# Protocol-grade inputs: the checked-in gcc -O1 results with the metadata of
# a protocol run (synthesised here; the real one needs the pinned machine),
# and variants that each break one requirement.
py -c 'import json, os, sys
sys.path.insert(0, os.path.join(sys.argv[1], "bench"))
import run, compare
d = json.load(open(os.path.join(sys.argv[1], "bench/results/gcc-O1.json")))
d["protocol"].update(version=run.PROTOCOL_VERSION, mode="target", reps=5, warmup=1, size_only=False,
                     workloads="all", compile_reps=3, compile_input=None, manifest="tests/MANIFEST",
                     inputs=run.input_fingerprints(os.path.join(sys.argv[1], "tests/MANIFEST")))
d["cc_version"] = compare.PINNED_GCC
d["cc"], d["cc_argv"] = "gcc14-gcc", ["gcc14-gcc"]
d["host"].update(cpu_model="AMD EPYC 9R14", pinned_cpu=8, online_cpus=192,
                 machine_id="cca2b18fb3d40396b88369eb59722628",
                 os="Amazon Linux 2023.12.20261211", libc_release="glibc-2.34-231.amzn2023.0.8.x86_64",
                 kernel="6.12.120-145.219.amzn2023.x86_64", libc="glibc 2.34",
                 loadavg_start=[0.1]*3, loadavg_end=[0.2]*3)
canon = run.canonical_target()
for n, w in d["workloads"].items():
    w["args"] = canon[n]["args"]
    if "runtime" in w: w["runtime"]["rel_spread"] = 0.01
out = sys.argv[2]
def write(name, f):
    e = json.loads(json.dumps(d)); f(e)
    json.dump(e, open(os.path.join(out, f"proto-{name}.json"), "w"))
write("O1", lambda e: None)
write("O0", lambda e: e.update(cflags=["-O0"]))
write("ccargs", lambda e: e.update(cc="gcc14-gcc -fno-inline", cc_argv=["gcc14-gcc", "-fno-inline"]))
write("gcc11", lambda e: e.update(cc="gcc", cc_argv=["gcc"], cc_version="gcc (GCC) 11.5.0 20240719 (Red Hat 11.5.0-5)"))
write("cpu9", lambda e: e["host"].update(pinned_cpu=9))
write("othermachine", lambda e: e["host"].update(machine_id="m2"))
write("dropped", lambda e: e["workloads"].pop("bg-fasta"))
write("smokeargs", lambda e: e["workloads"]["coremark"].update(args=["0x0", "0x0", "0x66", "20000", "7", "1", "2000"]))
write("inputs", lambda e: e["protocol"]["inputs"].update(manifest_sha256="0" * 64))
write("glibcrel", lambda e: e["host"].update(libc_release="glibc-2.34-231.amzn2023.0.9.x86_64"))
write("otherinst", lambda e: e["host"].update(machine_id="0" * 32))
write("hugeload", lambda e: e["host"].update(loadavg_end=[10**309, 0.4, 0.2]))
write("nanload", lambda e: e["host"].update(loadavg_end=[float("nan"), 2.5, 0.4]))
write("endload", lambda e: e["host"].update(loadavg_end=[1.9, 0.9, 0.4]))
write("startload", lambda e: e["host"].update(loadavg_start=[1.2, 0.3, 0.1]))
write("endload2", lambda e: e["host"].update(loadavg_end=[2.1, 1.0, 0.5]))
write("repoinput", lambda e: e["protocol"]["inputs"]["repo"].update({"bench/lua/tables.lua": "0" * 64}))
# The classics are outside the targets: a failed classic, or a slow one,
# changes no target; a failed target workload still does.
def classicfail(e):
    e["workloads"].pop("fib")
    e.setdefault("failures", {})["fib"] = "compile failed (1)"
write("classicfail", classicfail)
def classicslow(e):
    h = e["workloads"]["hanoi"]
    h["runtime"].update(median=h["runtime"]["median"] * 10)
    h["size"]["exe"]["load_memsz"] *= 10
write("classicslow", classicslow)
def targetfail(e):
    e["workloads"].pop("bg-fasta")
    e.setdefault("failures", {})["bg-fasta"] = "compile failed (1)"
write("targetfail", targetfail)
' "$root" "$t"
py bench/compare.py "$t/proto-O1.json" "$t/proto-O1.json" --targets > "$t/c1.txt"; rc=$?
[ $rc -eq 0 ] && grep -q "PASS  runtime geomean" "$t/c1.txt" && pass "compare.py --targets: PASS on protocol-grade inputs" \
  || fail "compare.py --targets on protocol-grade inputs (rc=$rc): $(grep '^  - ' "$t/c1.txt" | head -3)"
py bench/compare.py "$t/proto-O0.json" "$t/proto-O0.json" --targets --json "$t/c0.json" > "$t/c0.txt"; rc=$?
if [ $rc -eq 2 ] && ! grep -q "PASS" "$t/c0.txt" && grep -q "BASE: flags.*not exactly -O1" "$t/c0.txt" \
   && json_has "$t/c0.json" 'd["targets_verdict"].startswith("no verdict")'; then
  pass "compare.py --targets: no PASS with a gcc -O0 base"
else fail "compare.py --targets with a gcc -O0 base (rc=$rc)"; fi
no_verdict() { # variant which(base|new|both) expected-problem-regex description
  local b="$t/proto-O1.json" n="$t/proto-O1.json"
  case "$2" in base) b="$t/proto-$1.json" ;; new) n="$t/proto-$1.json" ;; both) b="$t/proto-$1.json"; n="$b" ;; esac
  py bench/compare.py "$b" "$n" --targets > "$t/cv.txt"; local rc=$?
  if [ $rc -eq 2 ] && ! grep -q "PASS" "$t/cv.txt" && grep -q -- "$3" "$t/cv.txt"; then pass "compare.py --targets: no verdict for $4"
  else fail "compare.py --targets: $4 (rc=$rc)"; fi
}
py bench/compare.py "$t/proto-O1.json" "$t/proto-classicfail.json" --targets --json "$t/ccf.json" > "$t/ccf.txt"; rc=$?
[ $rc -eq 0 ] && grep -q "PASS  no excluded workloads" "$t/ccf.txt" \
  && json_has "$t/ccf.json" 'd["excluded"] == {} and "fib" in d["excluded_reported"] and "fib" not in d["runtime"]' \
  && pass "compare.py --targets: a failed classic is listed but does not fail the targets" \
  || fail "compare.py --targets with a failed classic (rc=$rc)"
py bench/compare.py "$t/proto-O1.json" "$t/proto-classicslow.json" --targets --json "$t/ccs.json" > "$t/ccs.txt"; rc=$?
[ $rc -eq 0 ] && json_has "$t/ccs.json" 'abs(d["runtime"]["hanoi"]["ratio"] - 10) < 1e-3 and d["runtime"]["hanoi"]["targets"] is False and d["runtime_geomean"] == 1.0 and d["runtime_worst"] == 1.0 and d["runtime"]["coremark"]["targets"] is True and abs(d["size"]["hanoi"]["exe.load_memsz"]["ratio"] - 10) < 1e-3 and d["size_geomean"]["exe.load_memsz"] == 1.0' \
  && grep -q '^hanoi .*not in the targets' "$t/ccs.txt" \
  && pass "compare.py --targets: a classic's runtime and size ratios are reported but not in the geometric means or the worst ratio" \
  || fail "compare.py --targets with a slow classic (rc=$rc)"
py bench/compare.py "$t/proto-O1.json" "$t/proto-targetfail.json" --targets --json "$t/ctf.json" > "$t/ctf.txt"; rc=$?
[ $rc -eq 1 ] && grep -q "FAIL  no excluded workloads" "$t/ctf.txt" && json_has "$t/ctf.json" '"bg-fasta" in d["excluded"]' \
  && pass "compare.py --targets: a failed workload of the targets' suite still fails the targets" \
  || fail "compare.py --targets with a failed target workload (rc=$rc)"
no_verdict ccargs base "is not a single program" "extra arguments in the --cc command"
no_verdict gcc11 base "BASE: compiler .*not the pinned 'gcc14-gcc (GCC) 14" "a base built by the machine's GCC 11.5, not the pinned GCC 14 (protocol 5)"
no_verdict cpu9 new "pinned to CPU 9, not 8" "a different pinned CPU"
no_verdict othermachine new "different hosts (machine_id" "a different machine"
no_verdict dropped both "workloads missing: bg-fasta" "a workload missing from both files"
no_verdict smokeargs both "canonical target-mode arguments or build: coremark" "CoreMark with smoke arguments labelled target"
no_verdict inputs both "input fingerprints" "a different manifest"
no_verdict repoinput new "input fingerprints" "a different repository input"
no_verdict glibcrel both "C library package" "a different glibc package release"
no_verdict otherinst both "not the dedicated pinned instance" "another instance of the same type"
no_verdict nanload new "three finite numbers" "a NaN load average"
no_verdict hugeload new "three finite numbers" "an out-of-range integer load average"
# The checked-in baseline (bench/run-all.sh's, from the shared development
# host: docs/BENCHMARKS.md, *Sample results*) gets no verdict, and for its
# host alone: every problem compare.py --targets names is one of the
# host's (not the pinned instance, machine configuration, OS build or
# CPU, not idle, noisy workloads) or stale input fingerprints (after a
# later tests/MANIFEST edit), and "not the dedicated pinned instance" is
# among them. Any other problem (a missing workload, the wrong compiler
# or flags, another protocol) is a defect of the set.
py bench/compare.py "$res/gcc-O1.json" "$res/gcc-O1.json" --targets > "$t/cpub.txt"; rc=$?
if [ $rc -eq 2 ] && py -c 'import re, sys
ls = [l.strip()[2:] for l in open(sys.argv[1]) if l.startswith("  - ")]
host = re.compile(r"(BASE|NEW): (not the dedicated pinned instance|host is not the pinned machine configuration"
                  r"|OS build .* is not the pinned|host CPU .* is not the pinned|host not idle|noisy workloads:"
                  r"|input fingerprints)")
sys.exit(0 if ls and all(host.match(l) for l in ls) and any("not the dedicated pinned instance" in l for l in ls) else 1)' "$t/cpub.txt"; then
  pass "compare.py --targets: the checked-in baseline gets no verdict for its host (the shared development host) alone"
else fail "compare.py --targets on the checked-in baseline (rc=$rc): $(grep '^  - ' "$t/cpub.txt" | head -3)"; fi
no_verdict startload base "host not idle (load average up to 1.20 at the start" "a start load above 1"
no_verdict endload2 new "host not idle (load average up to 2.10 at the end" "an end load above 2"
py bench/compare.py "$t/proto-O1.json" "$t/proto-endload.json" --targets > "$t/cel.txt"; rc=$?
[ $rc -eq 0 ] && grep -q "PASS  runtime geomean" "$t/cel.txt" \
  && pass "compare.py --targets: an end load of 1.9 (the benchmark's own process) is still protocol-grade" \
  || fail "compare.py --targets with end load 1.9 (rc=$rc)"
py bench/compare.py "$res/gcc-O0.json" "$res/gcc-O0.json" --targets > "$t/c00.txt"; rc=$?
[ $rc -eq 2 ] && ! grep -q "PASS" "$t/c00.txt" && pass "compare.py --targets: checked-in -O0 against itself gets no verdict" \
  || fail "compare.py --targets: checked-in -O0 (rc=$rc)"
py bench/compare.py "$res/gcc-O1.json" "$res/gcc-O0.json" > /dev/null \
  && pass "compare.py: informal ratios without --targets" || fail "compare.py informal"
# The committed results are one matched set (docs/BENCHMARKS.md, *Sample
# results*), as bench/run-all.sh writes it: exactly the documented files,
# every one at this protocol version, all with the same input fingerprints
# (each other's, not this checkout's: a later tests/MANIFEST edit leaves
# the set matched; compare.py --targets reports stale fingerprints) of
# every repository input, from one clean commit, on one machine, CPU and
# pinned CPU, each recording run-all.sh's host note (the shared
# development host, not the pinned machine); each gcc file built by the
# pinned GCC 14 and each clang file by the pinned Clang 20 with
# --no-default-config, every workload of bench/run.py's table measured
# (none recorded as failed) in every gcc and clang file, and lean-cc's
# file accounting for every workload (measured, or recorded as failed)
# and measuring the classics fib and hanoi.
py -c 'import glob, json, os, re, sys
sys.path.insert(0, os.path.join(sys.argv[1], "bench"))
import compare, run
NOTE = "the shared development host, not the pinned machine (bench/run-all.sh)"
canon = sorted(w["name"] for w in run.WORKLOADS)
bad, names, first = [], set(), None
for p in sorted(glob.glob(os.path.join(sys.argv[1], "bench/results/*.json"))):
    n = os.path.basename(p)[:-5]
    names.add(n)
    d = json.load(open(p))
    h, pr, src = d["host"], d["protocol"], d.get("source") or {}
    sha = lambda x: re.fullmatch(r"[0-9a-f]{64}", str(x)) is not None
    if not (isinstance(pr.get("inputs"), dict) and isinstance(pr["inputs"].get("repo"), dict)
            and sha(pr["inputs"].get("manifest_sha256"))
            and sorted(pr["inputs"]["repo"]) == sorted(run.REPO_INPUTS) and all(map(sha, pr["inputs"]["repo"].values()))):
        bad.append(n + ": no input fingerprints of every repository input")
    # The host fields the tracker compares (generate.py RUNTIME_HOST_KEYS), each recorded.
    hk = ("machine_id", "cpu_model", "kernel", "os", "libc_release", "pinned_cpu")
    if any(h.get(k) in (None, "") for k in hk):
        bad.append(n + ": a host field the tracker compares is not recorded")
    same = (pr["inputs"], src.get("commit")) + tuple(h.get(k) for k in hk)
    first = first or same
    if pr["version"] != compare.PROTOCOL_VERSION or same != first:
        bad.append(n + ": protocol version, inputs, machine, CPU, pinned CPU or commit differ")
    if h.get("note") != NOTE or not isinstance(h.get("pinned_cpu"), int) or not re.fullmatch(r"[0-9a-f]{32}", str(h.get("machine_id"))):
        bad.append(n + ": not the host note of bench/run-all.sh, a pinned CPU and a machine")
    if not re.fullmatch(r"[0-9a-f]{40}", str(src.get("commit"))) or src.get("clean") is not True:
        bad.append(n + ": not measured at a recorded commit with no local changes")
    # The configuration the file name says: compiler level, mode, sizes only or timed.
    lvl = "-" + n.split("-")[-2 if n.endswith("-size") else -1]
    want_cflags = (["--no-default-config"] if n.startswith("clang-") else []) + [lvl]
    if (d["cflags"], d["ldflags"], pr["mode"], pr["size_only"], pr["reps"], pr["warmup"]) != \
            (want_cflags, [], "target", n.endswith("-size"), 5, 1):
        bad.append(n + ": not the configuration its name says")
    meas = [k for k, w in d["workloads"].items() if "size" not in w or (not n.endswith("-size") and "runtime" not in w)]
    if meas:
        bad.append(n + ": workloads without their measurements: " + ", ".join(meas))
    fails = sorted(d.get("failures") or {})
    if n.startswith("lean-cc-") and (d["cc_argv"] != ["lean-cc"] or not {"fib", "hanoi"} <= set(d["workloads"])
                                     or sorted(set(d["workloads"]) | set(fails) - {"compile-time"}) != canon
                                     or set(d["workloads"]) & set(fails)):
        bad.append(n + ": lean-cc does not account for every workload once, or does not measure the classics")
    if n.startswith("lean-cc-") and any(not str(v).startswith("compile failed (1): ") for v in (d.get("failures") or {}).values()):
        bad.append(n + ": a lean-cc failure that is not a compile refusal (run-all.sh publishes only those)")
    if not n.startswith("lean-cc-") and (fails or sorted(d["workloads"]) != canon):
        bad.append(n + ": a workload failed or is missing")
    if n.startswith("gcc-") and (d["cc_version"] != compare.PINNED_GCC or d["cc_argv"] != ["gcc14-gcc"]):
        bad.append(n + ": not the pinned GCC")
    if n.startswith("clang-") and (d["cc_version"] != compare.PINNED_CLANG or d["cc_argv"] != ["clang-20"]):
        bad.append(n + ": not the pinned Clang")
want = {f"{c}-O{l}" for c in ("gcc", "clang") for l in "0123"} | {"gcc-Os-size", "lean-cc-O1"}
assert not bad and want == names, (bad, sorted(want ^ names))' "$root" \
  && pass "bench/results: one matched set from bench/run-all.sh (protocol, inputs, commit, machine, host note; gcc files the pinned GCC 14, clang files the pinned Clang 20)" \
  || fail "bench/results: the committed results are not one matched set"

# --- scripts/codegen-baseline.sh, with stub compilers (no lean-cc needed).
cb="$t/codegen"; mkdir -p "$cb"
# A small corpus with each kind of excluded path, run with one seed.
fx="$cb/corpus"
mkdir -p "$fx/tests/sub" "$fx/tests/out" "$fx/tests/intake/reject" "$fx/tests/intake/driver-reject" "$fx/tests/build-systems/common"
for p in tests/a.c tests/sub/b.c tests/out/x.c tests/intake/reject/y.c tests/intake/driver-reject/w.c tests/build-systems/common/z.c; do
  echo 'int main(void) { return 0; }' > "$fx/$p"
done
# The fixture's own generator, which marks its programs: the script must
# use the corpus's generator, not this checkout's. Its standard input is
# empty (the script's own is not passed on).
mkdir -p "$fx/tests/difftest"
cat > "$fx/tests/difftest/gen_slice.py" <<'PY'
import sys
if sys.stdin.read():
    sys.exit("the generator's standard input is not empty")
print("/* FIXTURE_GEN %s */ int main(void) { return 0; }" % " ".join(sys.argv[1:]))
PY
cbrun() { # STUB ARGS...: runs the script with stub STUB on the small corpus
  local s=$1; shift
  # Run directly, as documented (its shebang and mode), not through bash.
  scripts/codegen-baseline.sh --cc "$cb/cc-$s" --corpus "$rel/codegen/corpus" "$@"
}
# stub NAME BODY: a compiler stub; $o, $r, $src are the object, the
# report and the source.
stub() {
  { printf '#!/usr/bin/env bash\no=; r=; src=\n'
    printf 'while [ $# -gt 0 ]; do case "$1" in -o) o=$2; shift 2 ;; --time-report=*) r=${1#--time-report=}; shift ;; *.c) src=$1; shift ;; *) shift ;; esac; done\n'
    printf '%s\n' "$2"; } > "$cb/cc-$1"
  chmod +x "$cb/cc-$1"
}
stub reject 'echo "x.c:1:1: error: something [slice.x]" >&2; echo "lean-cc: x.c: outside the slice (1 reason above)" >&2; exit 1'
stub crash 'echo "PANIC at VerifiedCC.Backend.X64.emit" >&2; exit 134'
stub other 'echo "lean-cc: as: cannot write the object" >&2; exit 1'
stub noinclude 'echo "x.c:3:10: error: config.h: No such file or directory [cpp.include-not-found]" >&2; echo "lean-cc: x.c: rejected by lean-c-frontend" >&2; exit 1'
stub refusal 'echo "lean-cc: x.c:1:16: a '"'"'%'"'"' (or '"'"'%='"'"') that the program does not evaluate at run time is outside the verified subset: lean-cc conservatively refuses every one the frontend folds in a constant expression, rather than depend on how completely its fold checks for undefined behaviour (C17 6.5.5p6), and one in an operand that is never evaluated (as of sizeof), which is discarded [driver.folded-rem]" >&2; exit 1'
stub overflow 'echo "lean-cc: x.c: a constant expression overflows (C11 6.6p4); the frontend folded it, so it is outside the verified subset [driver.overflow]" >&2; exit 1'
stub ovfcheck 'echo "lean-cc: x.c: the check for overflowing constant expressions (C11 6.6p4) could not be completed: elaborated without it, it is rejected (x.h:3:4: error: bad [sema.x]); outside the verified subset [driver.overflow-check]" >&2; exit 1'
stub boolinit 'echo "lean-cc: x.c:1:16: this token of the initialiser is outside the verified subset (each integer member'"'"'s as another integer object'"'"'s) [driver.bool-init]" >&2; exit 1'
stub vis 'echo "lean-cc: x.c:1:16: this visibility attribute is outside the verified subset: lean-cc admits, in one unit, one explicit visibility, default or hidden [driver.visibility]" >&2; exit 1'
stub hidlib 'echo "lean-cc: x.c: the visibility(\"hidden\") of memcpy is outside the verified subset [driver.hidden-library]" >&2; exit 1'
stub hidsys 'echo "lean-cc: x.c: an unused definition of a system header refers to h, which is outside the verified subset, conservatively [driver.hidden-sysdef]" >&2; exit 1'
stub alfn 'echo "lean-cc: x.c:3:25: this __alignof__ of an expression that may designate a function declared with an aligned attribute is outside the verified subset: the pinned frontend folds it to 1 (issue #980) [driver.alignof-function]" >&2; exit 1'
stub alas 'echo "lean-cc: x.c:3:25: this __alignof__ of an indirection through a cast of an assignment'"'"'s result is outside the verified subset: issue #980 [driver.alignof-assign]" >&2; exit 1'
stub alcomma 'echo "lean-cc: x.c:1:9: a GNU __alignof__ whose operand has a comma is outside the verified subset: this temporary guard is lifted with the frontend'"'"'s fix [driver.alignof-comma]" >&2; exit 1'
stub forcon 'echo "x.c:2:8: error: a declaration in a for clause declares a function [constraint.for-decl]" >&2; echo "lean-cc: x.c: violates a constraint (C17 6.8.5p3) that the elaborated program no longer shows" >&2; exit 1'
stub warnincl 'echo "x.c:1:9: warning: [cpp.include-not-found] [cpp.pragma-warning]" >&2; echo "x.c:2:1: error: the type double is outside the slice [slice.type]" >&2; echo "lean-cc: x.c: outside the slice (1 reason above)" >&2; exit 1'
stub icelc 'echo "lean-cc: x.c: internal compiler error in lower: oops (a bug in lean-cc: this error branch is unreachable for units in the slice, docs/COMPLETENESS.md)" >&2; exit 1'
stub cppfail 'echo "x.c: error: the external preprocessor exited with status 139 [cpp.failed]" >&2; echo "lean-cc: x.c: rejected by lean-c-frontend" >&2; exit 1'
stub ice 'echo "x.c:1:1: error: unexpected elaborator state [internal.elab]" >&2; echo "lean-cc: x.c: rejected by lean-c-frontend" >&2; exit 1'
stub checker 'echo "lean-cc: x.c: the frontend'"'"'s checker rejects the elaborated program (bad); this is a bug in lean-c-frontend" >&2; exit 1'
stub expdepth 'echo "x.c:3:1: error: macro arguments nested more than 1000 deep [cpp.expansion-depth]" >&2; echo "lean-cc: x.c: rejected by lean-c-frontend" >&2; exit 1'
stub explimit 'echo "x.c:3:1: error: macro expansion produced more than 9 tokens [cpp.expansion-limit]" >&2; echo "lean-cc: x.c: rejected by lean-c-frontend" >&2; exit 1'
stub incdepth 'echo "x.c:1:1: error: #include nested depth 201 exceeds maximum of 200 [cpp.include-depth]" >&2; echo "lean-cc: x.c: rejected by lean-c-frontend" >&2; exit 1'
stub ifdepth 'echo "x.c:1:1: error: #if expression nested too deeply [cpp.if-depth]" >&2; echo "lean-cc: x.c: rejected by lean-c-frontend" >&2; exit 1'
stub reprej 'echo "lean-cc: $r: the time report is not written: permission denied" >&2; echo "x.c:1:1: error: something [slice.x]" >&2; echo "lean-cc: x.c: outside the slice (1 reason above)" >&2; exit 1'
stub typesize 'echo "x.c:1:8: error: type '"'"'struct big'"'"' is too large [decl.type-too-large]" >&2; echo "lean-cc: x.c: rejected by lean-c-frontend" >&2; exit 1'
stub initsize 'echo "x.c:1:5: error: initializer too large [unsupported.init-size]" >&2; echo "lean-cc: x.c: rejected by lean-c-frontend" >&2; exit 1'
stub initdepth 'echo "x.c:1:9000: error: initializer nested too deeply [init.too-deep]" >&2; echo "lean-cc: x.c: rejected by lean-c-frontend" >&2; exit 1'
stub parsedepth 'echo "x.c:1:1600: error: expression nested too deeply [parse.too-deeply-nested]" >&2; echo "lean-cc: x.c: rejected by lean-c-frontend" >&2; exit 1'
stub uncaught 'echo "uncaught exception: index out of bounds" >&2; exit 1'
stub filenf 'echo "x.c: error: x.c: Permission denied [cpp.file-not-found]" >&2; echo "lean-cc: x.c: rejected by lean-c-frontend" >&2; exit 1'
stub rejword 'echo "lean-cc: /src/outside the verified subset.c: assembler did not produce an object" >&2; exit 1'
stub rejword2 'echo "lean-cc: /src/a: rejected by lean-c-frontend.c: the assembler failed" >&2; exit 1'
stub hostgcc 'echo "lean-cc: the host gcc failed to answer '"'"'-dumpmachine'"'"' (exit status 1)" >&2; exit 1'
stub panicrej 'echo "PANIC at VerifiedCC.Compile.lower: index out of bounds" >&2; echo "lean-cc: x.c: outside the slice (1 reason above)" >&2; exit 1'
stub corrupt "printf 'x' > \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
printf '\t.text\nf:\tret\n' > "$cb/tiny.s"
if as -o "$cb/tiny.o" "$cb/tiny.s" 2> /dev/null; then
  # ok: a one-byte object; compileUnit reports 3000000000 ns, then
  # 3000000002 ns (above 2^31, so that the median and the totals are
  # checked beyond 32-bit integers).
  stub ok "cp '$cb/tiny.o' \"\$o\"
n=\$(cat '$cb/count' 2> /dev/null || echo 0); echo \$((n + 1)) > '$cb/count'
echo '{\"passes\": [{\"pass\": \"frontend\", \"ns\": 7000000000}, {\"pass\": \"compileUnit:select\", \"ns\": '\$(( n % 2 == 0 ? 3000000000 : 3000000002 ))'}, {\"pass\": \"assemble\", \"ns\": 11000000000}]}' > \"\$r\""
  # flaky: accepts on odd calls, rejects on even ones.
  stub flaky "n=\$(cat '$cb/fcount' 2> /dev/null || echo 0); echo \$((n + 1)) > '$cb/fcount'
if [ \$((n % 2)) -eq 1 ]; then echo 'lean-cc: x.c: outside the slice (1 reason above)' >&2; exit 1; fi
cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  printf '\t.text\nf:\tret\n\t.section .text,"axG",@progbits,g,comdat\ng:\tret\n\tret\n' > "$cb/two.s"
  as -o "$cb/two.o" "$cb/two.s"
  stub twotext "cp '$cb/two.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  stub warnpanic "echo 'x.c:1:2: warning: PANIC is just a warning [-W#warnings]' >&2; cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  # The level (`--level`): forwarded to every compile as -<level> (-O2,
  # say), O0 by
  # default, named in the TOTAL row; an unknown level is refused.
  # (Its own stub, since `stub`'s body runs after the arguments are read.)
  # Each log line is the compile's effective level (its last -O option,
  # as the driver takes it), then its arguments.
  { printf '#!/usr/bin/env bash\nl=-; for a in "$@"; do case "$a" in -O*) l=${a#-} ;; esac; done\nprintf "%%s %%s\\n" "$l" "$*" >> %q\n' "$cb/flags.log"
    printf 'o=; r=\nwhile [ $# -gt 0 ]; do case "$1" in -o) o=$2; shift 2 ;; --time-report=*) r=${1#--time-report=}; shift ;; *) shift ;; esac; done\n'
    printf 'cp %q "$o"; echo %q > "$r"\n' "$cb/tiny.o" '{"passes": [{"pass": "compileUnit:select", "ns": 5}]}'; } > "$cb/cc-flags"
  chmod +x "$cb/cc-flags"
  : > "$cb/flags.log"; rc=0; cbrun flags --seeds 0 --reps 1 --out "$cb/lvl0.tsv" 2> /dev/null || rc=$?
  r0=$rc; n0=$(grep -c . "$cb/flags.log"); a0=$(grep -c '^O0 -O0 -c ' "$cb/flags.log")
  : > "$cb/flags.log"; rc=0; cbrun flags --seeds 0 --reps 1 --level O2 --out "$cb/lvl2.tsv" 2> /dev/null || rc=$?
  r2=$rc; n2=$(grep -c . "$cb/flags.log"); a2=$(grep -c '^O2 -O2 -c ' "$cb/flags.log")
  rc=0; cbrun flags --seeds 0 --reps 1 --level O4 --out "$cb/lvl4.tsv" 2> "$cb/lvl4.err" || rc=$?
  [ $r0 -eq 0 ] && [ $n0 -gt 0 ] && [ $a0 -eq $n0 ] && [ $r2 -eq 0 ] && [ $n2 -gt 0 ] && [ $a2 -eq $n2 ] \
    && [ "$(tail -n 1 "$cb/lvl0.tsv" | cut -f2)" = O0 ] && [ "$(tail -n 1 "$cb/lvl2.tsv" | cut -f2)" = O2 ] \
    && [ $rc -eq 2 ] && grep -q "^--level: not one of" "$cb/lvl4.err" \
    && pass "codegen-baseline: --level is forwarded to every compile as its effective (last) level (O0 by default), named in the TOTAL row, and an unknown level refused" \
    || fail "codegen-baseline --level (rc $r0/$r2/$rc, compiles $a0 of $n0 at -O0, $a2 of $n2 at -O2)"
  # With a seed, the generated programs (both variants) get the level too.
  : > "$cb/flags.log"; rc=0; cbrun flags --seeds 1 --reps 1 --level O2 --out "$cb/lvlg.tsv" 2> /dev/null || rc=$?
  ng=$(grep -c . "$cb/flags.log"); ag=$(grep -c '^O2 -O2 -c ' "$cb/flags.log")
  [ $rc -eq 0 ] && [ $ng -gt 0 ] && [ $ag -eq $ng ] && grep -q '^O2 -O2 -c .*/gen/slice-1\.c' "$cb/flags.log" && grep -q '^O2 -O2 -c .*/gen/ctl-1\.c' "$cb/flags.log" \
    && [ "$(grep -c '/gen/' "$cb/flags.log")" -eq 2 ] && [ "$(tail -n 1 "$cb/lvlg.tsv" | cut -f2)" = O2 ] \
    && pass "codegen-baseline: --level reaches the generated programs (both variants) as well as tests/, as their effective level" \
    || fail "codegen-baseline --level on generated programs (rc $rc, $ag of $ng at -O2): $(grep /gen/ "$cb/flags.log" | head -2)"
  rc=0; cbrun twotext --seeds 0 --reps 1 --out "$cb/two.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && [ "$(sed -n 2p "$cb/two.tsv" | cut -f2,3)" = "$(printf 'ok\t3')" ] && [ "$(wc -l < "$cb/two.tsv")" -eq 4 ] \
    && pass "codegen-baseline: an object with two .text sections (one COMDAT) counts both, in one row" \
    || fail "codegen-baseline with two .text sections (rc=$rc): $(sed -n 2p "$cb/two.tsv")"
  rc=0; cbrun warnpanic --seeds 0 --reps 1 --out "$cb/warn.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && [ "$(cut -f2 "$cb/warn.tsv" | sed '1d;$d' | sort -u)" = ok ] \
    && pass "codegen-baseline: a warning that mentions PANIC is not a panic" \
    || fail "codegen-baseline took a warning for a panic (rc=$rc)"
  # A source's own warning under a file name (`#line 10 "PANIC at example.c"`)
  # that reads like a panic.
  stub warnpanicf "echo 'PANIC at example.c:10:1: warning: ordinary fixture warning [cpp.warning]' >&2; cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  rc=0; cbrun warnpanicf --seeds 0 --reps 1 --out "$cb/warnf.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && [ "$(cut -f2 "$cb/warnf.tsv" | sed '1d;$d' | sort -u)" = ok ] \
    && pass "codegen-baseline: a warning in a file named like a panic is not a panic" \
    || fail "codegen-baseline took a diagnostic's file name for a panic (rc=$rc)"
  stub warnuncaught "echo 'uncaught exception notes.c:20:1: warning: ordinary fixture warning [cpp.warning]' >&2; cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  rc=0; cbrun warnuncaught --seeds 0 --reps 1 --out "$cb/warnu.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && [ "$(cut -f2 "$cb/warnu.tsv" | sed '1d;$d' | sort -u)" = ok ] \
    && pass "codegen-baseline: a warning in a file named like an uncaught exception is not one" \
    || fail "codegen-baseline took a diagnostic's file name for an uncaught exception (rc=$rc)"
  stub warnpanicn "echo 'PANIC at earlier.c:10:9: note: this is the location of the previous definition' >&2; cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  rc=0; cbrun warnpanicn --seeds 0 --reps 1 --out "$cb/warnn.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && [ "$(cut -f2 "$cb/warnn.tsv" | sed '1d;$d' | sort -u)" = ok ] \
    && pass "codegen-baseline: a note (no identifier) in a file named like a panic is not a panic" \
    || fail "codegen-baseline took a note's file name for a panic (rc=$rc)"
  stub warnhost "echo 'lean-cc: the host gcc failed to answer.c:3:1: warning: ordinary fixture warning [cpp.warning]' >&2; cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  rc=0; cbrun warnhost --seeds 0 --reps 1 --out "$cb/warnh.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && [ "$(cut -f2 "$cb/warnh.tsv" | sed '1d;$d' | sort -u)" = ok ] \
    && pass "codegen-baseline: a warning in a file named like a host gcc failure is not one" \
    || fail "codegen-baseline took a diagnostic's file name for a host gcc failure (rc=$rc)"
  # A time report whose pass name (a path) contains U+2028 is one record.
  stub seppath "cp '$cb/tiny.o' \"\$o\"; printf '{\"passes\": [{\"pass\": \"compileUnit:/a\\342\\200\\250b/x.c\", \"ns\": 5}]}\\n' > \"\$r\""
  rc=0; cbrun seppath --seeds 0 --reps 1 --out "$cb/sep.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && [ "$(cut -f2 "$cb/sep.tsv" | sed '1d;$d' | sort -u)" = ok ] \
    && pass "codegen-baseline: a time report with U+2028 in a path is read as one record" \
    || fail "codegen-baseline split a time report at U+2028 (rc=$rc)"
  # The generated programs are at a stable path in the corpus's build/
  # (the same in every run, so the compiled symbol names are too, and
  # outside tests/out, which tests/run.sh clears), the compiler is given
  # exactly those paths, and no row comes from tests/out.
  rm -rf "$fx/build/codegen-baseline"; rm -f "$cb/srclog"
  stub srclog "printf '%s\\n' \"\$src\" >> '$cb/srclog'; cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  rc=0; cbrun srclog --seeds 1 --reps 1 --out "$cb/stable.tsv" 2> /dev/null || rc=$?
  pfx=$(cd -P "$fx" && pwd -P)
  [ $rc -eq 0 ] && [ -s "$fx/build/codegen-baseline/gen/slice-1.c" ] && [ -s "$fx/build/codegen-baseline/gen/ctl-1.c" ] \
    && [ "$(grep -c '/gen/' "$cb/srclog")" -eq 2 ] && grep -qx "$pfx/build/codegen-baseline/gen/slice-1.c" "$cb/srclog" \
    && grep -qx "$pfx/build/codegen-baseline/gen/ctl-1.c" "$cb/srclog" \
    && grep -q $'^gen/slice-1.c\tok' "$cb/stable.tsv" && ! grep -q '^tests/out/' "$cb/stable.tsv" \
    && pass "codegen-baseline: generated programs at a stable path, outside the scan" \
    || fail "codegen-baseline's generated programs (rc=$rc)"
  # The median of two readings, 5 and 8 ns: their mean 6.5, rounded down.
  stub med2 "n=\$(cat '$cb/m2count' 2> /dev/null || echo 0); echo \$((n + 1)) > '$cb/m2count'
case \$((n % 2)) in 0) v=5 ;; *) v=8 ;; esac
cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": '\$v'}]}' > \"\$r\""
  rm -f "$cb/m2count"
  rc=0; cbrun med2 --seeds 0 --reps 2 --out "$cb/med2.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && [ "$(sed '1d;$d' "$cb/med2.tsv" | cut -f4 | sort -u)" = 6 ] \
    && pass "codegen-baseline: an even-sample median is rounded down to a whole nanosecond" \
    || fail "codegen-baseline's even-sample median (rc=$rc): $(cut -f1,4 "$cb/med2.tsv" | tr '\n' ' ')"
  # The median of three unsorted, unevenly spaced readings (100, 5, 7 ns
  # in that order) is the middle one, 7, not the mean, 37.
  stub med3 "n=\$(cat '$cb/m3count' 2> /dev/null || echo 0); echo \$((n + 1)) > '$cb/m3count'
case \$((n % 3)) in 0) v=100 ;; 1) v=5 ;; *) v=7 ;; esac
cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": '\$v'}]}' > \"\$r\""
  rm -f "$cb/m3count"
  rc=0; cbrun med3 --seeds 0 --reps 3 --out "$cb/med3.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && [ "$(sed '1d;$d' "$cb/med3.tsv" | cut -f4 | sort -u)" = 7 ] \
    && pass "codegen-baseline: the median of three readings is the middle one" \
    || fail "codegen-baseline's median of three (rc=$rc): $(cut -f1,4 "$cb/med3.tsv" | tr '\n' ' ')"
  # A failing median computation (median.py) must fail the run, not give
  # zero timings: a python3 on PATH that fails it and runs anything else.
  mkdir -p "$cb/badsort"
  printf '#!/usr/bin/env bash\ncase "${2-}" in */median.py) exit 1 ;; esac\nexec %q "$@"\n' "$(command -v python3)" > "$cb/badsort/python3"
  chmod +x "$cb/badsort/python3"
  rc=0; PATH="$cb/badsort:$PATH" cbrun warnhost --seeds 0 --reps 1 --out "$cb/badsort.tsv" 2> "$cb/badsort.err" || rc=$?
  [ $rc -eq 1 ] && [ "$(cut -f2 "$cb/badsort.tsv" | sed '1d;$d' | sort -u)" = failed ] && has 'timing medians' < "$cb/badsort.err" \
    && pass "codegen-baseline: a failed median computation fails the file and the run" \
    || fail "codegen-baseline with a failing median.py (rc=$rc)"
  # A missing include is a failure even when the compiler exits 0.
  stub incl0 "echo 'x.c:3:10: error: config.h: No such file or directory [cpp.include-not-found]' >&2; cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  rc=0; cbrun incl0 --seeds 0 --reps 1 --out "$cb/incl0.tsv" 2> "$cb/incl0.err" || rc=$?
  [ $rc -eq 1 ] && [ "$(cut -f2 "$cb/incl0.tsv" | sed '1d;$d' | sort -u)" = failed ] && has 'missing include' < "$cb/incl0.err" \
    && pass "codegen-baseline: a missing include fails the file even when the compiler exits 0" \
    || fail "codegen-baseline accepted a missing include with exit 0 (rc=$rc)"
  # --out naming a measured source, directly or through a link: refused,
  # the source unchanged.
  cp "$rel/codegen/corpus/tests/a.c" "$cb/a.c.orig"
  ln -sf "$root/$rel/codegen/corpus/tests/a.c" "$cb/alias.tsv"
  for o in "$rel/codegen/corpus/tests/a.c" "$cb/alias.tsv"; do
    rc=0; cbrun warnhost --seeds 0 --reps 1 --out "$o" 2> "$cb/outsrc.err" || rc=$?
    [ $rc -eq 2 ] && cmp -s "$cb/a.c.orig" "$rel/codegen/corpus/tests/a.c" && has 'is the corpus source tests/a.c' < "$cb/outsrc.err" \
      && pass "codegen-baseline: --out naming a measured source is refused ($o)" \
      || fail "codegen-baseline with --out a measured source ($o, rc=$rc)"
  done
  # --seeds: --out naming the generator, directly or through a link.
  cp "$fx/tests/difftest/gen_slice.py" "$cb/gen.orig"
  ln -sf "$fx/tests/difftest/gen_slice.py" "$cb/genalias.tsv"
  for o in "$fx/tests/difftest/gen_slice.py" "$cb/genalias.tsv"; do
    rc=0; cbrun warnhost --seeds 1 --reps 1 --out "$o" 2> "$cb/outgen.err" || rc=$?
    [ $rc -eq 2 ] && cmp -s "$cb/gen.orig" "$fx/tests/difftest/gen_slice.py" && has 'is the corpus generator' < "$cb/outgen.err" \
      && pass "codegen-baseline: --out naming the generator is refused ($o)" \
      || fail "codegen-baseline with --out the generator ($o, rc=$rc)"
  done
  # An empty corpus (only excluded files) with --seeds 0 is refused.
  mkdir -p "$cb/empty/tests/out"; echo 'int main(void) { return 0; }' > "$cb/empty/tests/out/x.c"
  rc=0; bash scripts/codegen-baseline.sh --cc "$cb/cc-warnhost" --corpus "$cb/empty" --seeds 0 --reps 1 --out "$cb/empty.tsv" 2> "$cb/empty.err" || rc=$?
  [ $rc -eq 2 ] && [ ! -e "$cb/empty.tsv" ] && has 'no sources to measure' < "$cb/empty.err" \
    && pass "codegen-baseline: an empty corpus is refused" || fail "codegen-baseline with an empty corpus (rc=$rc)"
  # A failure while rendering the table leaves the previous --out as it was.
  mkdir -p "$cb/badsort2"
  printf '#!/usr/bin/env bash\ncase "${!#}" in */rows) exit 1 ;; esac\nexec %q "$@"\n' "$(command -v sort)" > "$cb/badsort2/sort"
  chmod +x "$cb/badsort2/sort"
  echo PREVIOUS > "$cb/keep.tsv"
  rc=0; PATH="$cb/badsort2:$PATH" cbrun warnhost --seeds 0 --reps 1 --out "$cb/keep.tsv" 2> /dev/null || rc=$?
  [ $rc -ne 0 ] && [ "$(cat "$cb/keep.tsv")" = PREVIOUS ] \
    && pass "codegen-baseline: a failed rendering keeps the previous table" \
    || fail "codegen-baseline replaced the table despite a failed rendering (rc=$rc)"
  # A compiler that exits 0 with a valid object but says it could not
  # write the time report: the row fails and keeps the driver's reason.
  stub norep "echo \"lean-cc: \$r: the time report is not written: permission denied\" >&2; cp '$cb/tiny.o' \"\$o\""
  rc=0; cbrun norep --seeds 0 --reps 1 --out "$cb/norep.tsv" 2> "$cb/norep.err" || rc=$?
  [ $rc -eq 1 ] && [ "$(cut -f2 "$cb/norep.tsv" | sed '1d;$d' | sort -u)" = failed ] \
    && has 'the time report is not written: permission denied' < "$cb/norep.err" \
    && pass "codegen-baseline: a missing time report fails the row and keeps the driver's reason" \
    || fail "codegen-baseline lost the driver's reason for a missing time report (rc=$rc)"
  # A data-only unit compiles: its row is ok with 0 bytes of .text.
  printf '\t.data\nd:\t.byte 1\n' > "$cb/data.s"; as -o "$cb/data.o" "$cb/data.s"
  stub dataonly "cp '$cb/data.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  rc=0; cbrun dataonly --seeds 0 --reps 1 --out "$cb/data.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && [ "$(sed '1d;$d' "$cb/data.tsv" | cut -f2,3 | sort -u)" = "$(printf 'ok\t0')" ] \
    && pass "codegen-baseline: a data-only unit is ok with 0 bytes of .text" \
    || fail "codegen-baseline with a data-only unit (rc=$rc): $(tr '\n' ' ' < "$cb/data.tsv")"
  # One --timeout 2 and --reps 2, in the list's order: tests/a.c takes
  # 0.5 s and is ok; tests/sub/b.c, after it, is quick on its first
  # repetition and would take 10 s on its second, which times out: its
  # row fails with no measurements, and the run goes on to the generated
  # programs, which are ok. The stub logs each compilation's start and
  # end, so the order is checked too. Each ok source's two readings are
  # 5 and 7 ns (median 6); b.c's first, completed, attempt alone reads
  # 1000 ns, so that a reading carried over to the next file would move
  # its median. b.c's second attempt writes a valid object and time
  # report before it stalls: outputs on disk do not make it complete. This checks that the deadline
  # fires, not its precision: the margins are wide, for a loaded host.
  stub hang "echo \"start \${src##*/}\" >> '$cb/hang.log'
k='$cb/hang.n-'\${src##*/}; if [ -e \"\$k\" ]; then v=7; else v=5; touch \"\$k\"; fi; case \$src in */sub/b.c) v=1000 ;; esac
cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": '\$v'}]}' > \"\$r\"
case \$PWD in */tests) sleep 0.5 ;; */sub) [ -e '$cb/hang.once' ] && sleep 10; touch '$cb/hang.once' ;; esac
echo \"end \${src##*/}\" >> '$cb/hang.log'"
  rm -f "$cb/hang.log" "$cb/hang.once" "$cb"/hang.n-*
  rc=0; cbrun hang --seeds 1 --reps 2 --timeout 2 --out "$cb/hang.tsv" 2> "$cb/hang.err" || rc=$?
  [ $rc -eq 1 ] \
    && [ "$(tr '\n' ' ' < "$cb/hang.log")" = "start a.c end a.c start a.c end a.c start b.c end b.c start b.c start slice-1.c end slice-1.c start slice-1.c end slice-1.c start ctl-1.c end ctl-1.c start ctl-1.c end ctl-1.c " ] \
    && [ "$(sed 1d "$cb/hang.tsv" | cut -f1-4 | tr '\t\n' ': ')" = "gen/ctl-1.c:ok:1:6 gen/slice-1.c:ok:1:6 tests/a.c:ok:1:6 tests/sub/b.c:failed:-:- TOTAL(3 ok):O0:3:18 " ] \
    && [ "$(grep $'^tests/sub/b.c\t' "$cb/hang.tsv")" = "$(printf 'tests/sub/b.c\tfailed\t-\t-\t-')" ] \
    && awk -F'\t' 'NR == 1 { if ($0 != "file\tstatus\ttext_bytes\tcompileUnit_ns\twall_ns") bad = 1; next }
         NF != 5 { bad = 1 } $2 == "ok" { if ($5 !~ /^[1-9][0-9]*$/) bad = 1; w += $5 } /^TOTAL/ { if ($5 !~ /^[1-9][0-9]*$/) bad = 1; t = $5 }
         END { exit !(!bad && w > 0 && t == w) }' "$cb/hang.tsv" \
    && [ "$(grep '^== ' "$cb/hang.err")" = "== tests/sub/b.c: lean-cc timed out (--timeout 2)" ] \
    && pass "codegen-baseline: a compilation past --timeout (a second repetition, after completed ones) times out, fails its row, and the run goes on" \
    || fail "codegen-baseline with --timeout 2 and a 10 s second repetition (rc=$rc): $(tr '\n' ' ' < "$cb/hang.log") / $(tr '\t\n' '  ' < "$cb/hang.tsv") / $(grep '^== ' "$cb/hang.err" | tr '\n' ' ')"
  # A compiler that itself exits 124 or 137 (timeout's statuses), or is
  # killed by SIGKILL (137 from the runner), did not time out: its row
  # fails with its own exit status.
  stub exitkill137 'kill -KILL $$'
  for x in 124 137 kill137; do
    case $x in kill137) n=137 ;; *) n=$x; stub "exit$x" "exit $x" ;; esac
    rc=0; cbrun "exit$x" --seeds 0 --reps 1 --out "$cb/exit$x.tsv" 2> "$cb/exit$x.err" || rc=$?
    [ $rc -eq 1 ] && printf 'file\tstatus\ttext_bytes\tcompileUnit_ns\twall_ns\ntests/a.c\tfailed\t-\t-\t-\ntests/sub/b.c\tfailed\t-\t-\t-\nTOTAL(0 ok)\tO0\t0\t0\t0\n' | cmp -s - "$cb/exit$x.tsv" \
      && [ "$(grep '^== ' "$cb/exit$x.err")" = "$(printf '== tests/a.c: lean-cc exited %s\n== tests/sub/b.c: lean-cc exited %s' $n $n)" ] \
      && ! has 'timed out' < "$cb/exit$x.err" \
      && pass "codegen-baseline: a compiler exiting $x is a failure, not a timeout" \
      || fail "codegen-baseline with a compiler exiting $x (rc=$rc): $(tr '\t\n' '  ' < "$cb/exit$x.tsv") / $(grep '^== ' "$cb/exit$x.err" | tr '\n' ' ')"
  done
  # The wall column: a compiler that takes 0.3 s with a 5 ns compileUnit
  # pass; each row's wall time reflects the delay, the total sums them.
  stub slow "sleep 0.3; cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  rc=0; cbrun slow --seeds 0 --reps 1 --out "$cb/slow.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && awk -F'\t' 'NR > 1 && $1 !~ /^TOTAL/ { if ($4 != 5 || $5 < 300000000) bad = 1; w += $5 } $1 ~ /^TOTAL/ { t = $5 } END { exit !(bad == 0 && t == w && w > 0) }' "$cb/slow.tsv" \
    && pass "codegen-baseline: the wall column records the compiler's run and the total sums it" \
    || fail "codegen-baseline's wall column (rc=$rc): $(tr '\n' ' ' < "$cb/slow.tsv")"
  # A compiler that reads its standard input must not consume the corpus list.
  stub stdin "cat > /dev/null; cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  rc=0; cbrun stdin --seeds 1 --reps 1 --out "$cb/stdin.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && [ "$(cut -f2 "$cb/stdin.tsv" | sed '1d;$d' | sort -u)" = ok ] && [ "$(wc -l < "$cb/stdin.tsv")" -eq 6 ] \
    && pass "codegen-baseline: a compiler that reads stdin still gets every source" \
    || fail "codegen-baseline lost sources to a compiler reading stdin (rc=$rc, $(wc -l < "$cb/stdin.tsv") lines)"
  # A source's own warning text that reads like a bug report.
  stub bugwarn "echo 'x.c:1:9: warning: this is a bug in this fixture [cpp.failed] [cpp.pragma-warning]' >&2; cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  rc=0; cbrun bugwarn --seeds 0 --reps 1 --out "$cb/bugwarn.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && [ "$(cut -f2 "$cb/bugwarn.tsv" | sed '1d;$d' | sort -u)" = ok ] \
    && pass "codegen-baseline: a warning whose text reads like a bug report is not one" \
    || fail "codegen-baseline took a warning's text for a bug report (rc=$rc)"
  # pasteof: a valid ELF header, its .text section's offset past the end.
  python3 -I - "$cb/tiny.o" "$cb/pasteof.o" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
u = lambda at, n: int.from_bytes(b[at:at + n], "little")
shoff, shnum, shstrndx = u(40, 8), u(60, 2), u(62, 2)
stroff = u(shoff + 64 * shstrndx + 24, 8)
for k in range(shnum):
    h = shoff + 64 * k
    n = u(h, 4)
    if b[stroff + n:stroff + n + 6] == b".text\0":
        b[h + 24:h + 32] = (len(b) + 4096).to_bytes(8, "little")
open(sys.argv[2], "wb").write(b)
PY
  # genmark: accepts a generated program only if the fixture's generator
  # wrote it with the variant's own arguments.
  stub genmark "case \"\$src\" in
  */gen/slice-1.c) grep -qx '/\* FIXTURE_GEN --seed 1 \*/ int main(void) { return 0; }' \"\$src\" || exit 3 ;;
  */gen/ctl-1.c) grep -qx '/\* FIXTURE_GEN --seed 1 --features +loops,+switch,+goto \*/ int main(void) { return 0; }' \"\$src\" || exit 3 ;;
  */gen/*) exit 3 ;;
esac
cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  rc=0; cbrun genmark --seeds 1 --reps 1 --out "$cb/genmark.tsv" 2> "$cb/genmark.err" <<< 'the script'"'"'s own input' || rc=$?
  [ $rc -eq 0 ] && [ "$(grep -c '^gen/.*	ok	' "$cb/genmark.tsv")" -eq 2 ] \
    && pass "codegen-baseline: the generated programs come from the corpus's own generator, with each variant's arguments and an empty stdin" \
    || fail "codegen-baseline did not use the corpus's generator, or gave it input (rc=$rc): $(tail -n 2 "$cb/genmark.err")"
  # A generator that fails (here for the control-flow variant, after
  # writing part of a program) stops the run, exit 2, no table: the
  # program an earlier run left at the stable path is not measured.
  fg=$cb/genfail; mkdir -p "$fg/tests/difftest" "$fg/build/codegen-baseline/gen"
  echo 'int main(void) { return 0; }' > "$fg/tests/a.c"
  echo 'int main(void) { return 0; }' > "$fg/build/codegen-baseline/gen/ctl-1.c"
  cat > "$fg/tests/difftest/gen_slice.py" <<'PY'
import sys
print("int main(void) { return 0; }")
if "--features" in sys.argv: sys.exit(1)
PY
  rc=0; bash scripts/codegen-baseline.sh --cc "$cb/cc-genmark" --corpus "$fg" --seeds 1 --reps 1 --out "$fg/t.tsv" 2> "$fg/err" || rc=$?
  [ $rc -eq 2 ] && [ ! -e "$fg/t.tsv" ] && grep -q 'generator failed for ctl-1.c' "$fg/err" \
    && [ -z "$(find "$fg/build/codegen-baseline/gen" -name '.*')" ] \
    && pass "codegen-baseline: a failing generator stops the run (exit 2, no table, no stale program measured)" \
    || fail "codegen-baseline with a failing generator (rc=$rc): $(tail -n 2 "$fg/err")"
  # sizes: valid objects whose .text sizes differ between calls.
  stub sizes "n=\$(cat '$cb/scount' 2> /dev/null || echo 0); echo \$((n + 1)) > '$cb/scount'
if [ \$((n % 2)) -eq 0 ]; then cp '$cb/tiny.o' \"\$o\"; else cp '$cb/two.o' \"\$o\"; fi
echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  # badstr: tiny.o with its section-name table's type changed to SHT_PROGBITS.
  python3 -I - "$cb/tiny.o" "$cb/badstr.o" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
u = lambda at, n: int.from_bytes(b[at:at + n], "little")
h = u(40, 8) + 64 * u(62, 2)
b[h + 4:h + 8] = (1).to_bytes(4, "little")
open(sys.argv[2], "wb").write(b)
PY
  # nobits: tiny.o with its .text section made SHT_NOBITS (no file data).
  python3 -I - "$cb/tiny.o" "$cb/nobits.o" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
u = lambda at, n: int.from_bytes(b[at:at + n], "little")
shoff, shnum, shstrndx = u(40, 8), u(60, 2), u(62, 2)
stroff = u(shoff + 64 * shstrndx + 24, 8)
for k in range(shnum):
    h = shoff + 64 * k
    if b[stroff + u(h, 4):stroff + u(h, 4) + 6] == b".text\0":
        b[h + 4:h + 8] = (8).to_bytes(4, "little")
        b[h + 32:h + 40] = (4096).to_bytes(8, "little")
open(sys.argv[2], "wb").write(b)
PY
  # ehsize: tiny.o with e_ehsize 0 (ld -r accepts it).
  python3 -I - "$cb/tiny.o" "$cb/ehsize.o" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
b[52:54] = (0).to_bytes(2, "little")
open(sys.argv[2], "wb").write(b)
PY
  stub ehsize "cp '$cb/ehsize.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  # badsym: tiny.o with its symbol table's entry size 0 (ld refuses it).
  python3 -I - "$cb/tiny.o" "$cb/badsym.o" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
u = lambda at, n: int.from_bytes(b[at:at + n], "little")
shoff, shnum = u(40, 8), u(60, 2)
n = 0
for k in range(shnum):
    h = shoff + 64 * k
    if u(h + 4, 4) == 2:  # SHT_SYMTAB
        b[h + 56:h + 64] = (0).to_bytes(8, "little"); n += 1
assert n == 1
open(sys.argv[2], "wb").write(b)
PY
  stub badsym "cp '$cb/badsym.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  stub nobits "cp '$cb/nobits.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  stub badstr "cp '$cb/badstr.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  stub pasteof "cp '$cb/pasteof.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  # evnone: tiny.o with both ELF version fields EV_NONE.
  python3 -I - "$cb/tiny.o" "$cb/evnone.o" <<'PY'
import sys
b = bytearray(open(sys.argv[1], "rb").read())
b[6] = 0
b[20:24] = bytes(4)
open(sys.argv[2], "wb").write(b)
PY
  stub evnone "cp '$cb/evnone.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  stub panic0 "echo 'PANIC at VerifiedCC.Backend.X64.emit: unreachable' >&2; cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  stub archive "rm -f \"\$o\"; cp '$cb/tiny.o' '$cb/m1.o'; cp '$cb/tiny.o' '$cb/m2.o'; ar rc \"\$o\" '$cb/m1.o' '$cb/m2.o'; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 5}]}' > \"\$r\""
  for k in nopass badjson boolns; do
    case $k in
      nopass) rep='{"passes": []}' ;;
      badjson) rep='{"passes": [' ;;
      boolns) rep='{"passes": [{"pass": "compileUnit:select", "ns": true}]}' ;;
    esac
    stub $k "cp '$cb/tiny.o' \"\$o\"; echo '$rep' > \"\$r\""
  done
  # An unreadable directory inside an excluded tree: find must not enter it.
  mkdir -p "$fx/tests/out/locked"; chmod 000 "$fx/tests/out/locked"
  rc=0; cbrun ok --seeds 1 --reps 2 --out "$cb/ok.tsv" 2> "$cb/ok.err" || rc=$?
  chmod 755 "$fx/tests/out/locked"
  want=$(printf '%s\n' gen/ctl-1.c gen/slice-1.c tests/a.c tests/sub/b.c)
  rowsok=$(sed -n 2p "$cb/ok.tsv" | cut -f2-4)
  if [ $rc -eq 0 ] && [ "$(sed '1d;$d' "$cb/ok.tsv" | cut -f1)" = "$want" ] \
     && [ "$rowsok" = "$(printf 'ok\t1\t3000000001')" ] \
     && [ "$(tail -n 1 "$cb/ok.tsv" | cut -f1,4)" = "$(printf 'TOTAL(4 ok)\t12000000004')" ]; then
    pass "codegen-baseline: the corpus (exclusions pruned, both generator variants), the median of two readings, totals above 2^31"
  else fail "codegen-baseline with an accepting stub (rc=$rc): $(cut -f1,2,4 "$cb/ok.tsv" | tr '\n' ' ')"; fi
  # A reading above 2^53, 2^53 + 1, which a double rounds to 2^53: the
  # median of one reading, the median of two (their mean), and the total
  # of four are exact.
  stub big "cp '$cb/tiny.o' \"\$o\"; echo '{\"passes\": [{\"pass\": \"compileUnit:select\", \"ns\": 9007199254740993}]}' > \"\$r\""
  for reps in 1 2; do
    rc=0; cbrun big --seeds 1 --reps $reps --out "$cb/big.tsv" 2> "$cb/big.err" || rc=$?
    # (Every column of TOTAL is checked against the rows' exact sums.)
    if [ $rc -eq 0 ] && [ "$(sed '1d;$d' "$cb/big.tsv" | cut -f4 | sort -u)" = 9007199254740993 ] \
       && [ "$(tail -n 1 "$cb/big.tsv" | cut -f1,4)" = "$(printf 'TOTAL(4 ok)\t36028797018963972')" ] \
       && python3 -I -c '
import sys
rows = [l.split("\t") for l in open(sys.argv[1]).read().splitlines()[1:]]
ok, tot = [r for r in rows[:-1] if r[1] == "ok"], rows[-1]
sys.exit(0 if all(int(tot[i]) == sum(int(r[i]) for r in ok) > 0 for i in (2, 3, 4)) else 1)' "$cb/big.tsv"; then
      pass "codegen-baseline: the median of $reps reading(s) and the totals are exact above 2^53"
    else fail "codegen-baseline with readings above 2^53, $reps repetition(s) (rc=$rc): $(cut -f1,2,4 "$cb/big.tsv" | tr '\n' ' ')"; fi
  done
  # total.py itself, on rows each of whose columns is above 2^53: every
  # column of the total is exact.
  sed -n "/^cat > \"\$work\/total.py\" <<'PY'\$/,/^PY\$/p" scripts/codegen-baseline.sh | sed '1d;$d' > "$cb/total.py"
  printf 'a.c\tok\t9007199254740993\t9007199254740995\t9007199254740997\nb.c\tfail\t1\t1\t1\nc.c\tok\t9007199254740993\t9007199254740995\t9007199254740997\n' > "$cb/total.rows"
  [ -s "$cb/total.py" ] && [ "$(python3 -I "$cb/total.py" "$cb/total.rows" O1)" \
    = "$(printf 'TOTAL(2 ok)\tO1\t18014398509481986\t18014398509481990\t18014398509481994')" ] \
    && pass "codegen-baseline's total.py sums every column exactly above 2^53" \
    || fail "codegen-baseline's total.py above 2^53: $(python3 -I "$cb/total.py" "$cb/total.rows" O1 2>&1)"
  # Two different readings above 2^53, 2^53 + 1 and 2^53 + 2 (each file
  # gets one of each, by a count per file): their exact median, 2^53 + 1
  # (floored), which a double makes 2^53 or 2^53 + 2.
  stub bigtwo "k=\$(printf '%s' \"\$src\" | cksum | cut -d' ' -f1); n=\$(cat '$cb'/big2-\$k 2> /dev/null || echo 0)
echo \$((n + 1)) > '$cb'/big2-\$k
cp '$cb/tiny.o' \"\$o\"; echo \"{\\\"passes\\\": [{\\\"pass\\\": \\\"compileUnit:select\\\", \\\"ns\\\": \$((9007199254740993 + n % 2))}]}\" > \"\$r\""
  rc=0; cbrun bigtwo --seeds 1 --reps 2 --out "$cb/big2.tsv" 2> "$cb/big2.err" || rc=$?
  [ $rc -eq 0 ] && [ "$(sed '1d;$d' "$cb/big2.tsv" | cut -f4 | sort -u)" = 9007199254740993 ] \
    && pass "codegen-baseline: the median of two different readings above 2^53 is exact" \
    || fail "codegen-baseline with two different readings above 2^53 (rc=$rc): $(cut -f1,2,4 "$cb/big2.tsv" 2>&1 | tr '\n' ' ')"
  printf 'previous line\n' > "$cb/append.tsv"
  rc=0; cbrun ok --seeds 0 --reps 1 >> "$cb/append.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && [ "$(head -n 1 "$cb/append.tsv")" = "previous line" ] && sed -n 2p "$cb/append.tsv" | has '^file' \
    && pass "codegen-baseline: without --out the table goes to the inherited stdout (>> appends)" \
    || fail "codegen-baseline appended to stdout (rc=$rc)"
  fstubs="flaky sizes nopass badjson boolns panic0 pasteof evnone badstr nobits badsym ehsize"
  command -v ar > /dev/null && fstubs="$fstubs archive"
else
  fstubs=
  skip "codegen-baseline accepting stubs (no assembler)"
fi
for k in reject refusal overflow ovfcheck boolinit vis hidlib hidsys alfn alas alcomma forcon warnincl; do
  rc=0; cbrun $k --seeds 0 --reps 2 --out "$cb/rej-$k.tsv" 2> /dev/null || rc=$?
  [ $rc -eq 0 ] && tail -n 1 "$cb/rej-$k.tsv" | has '^TOTAL(0 ok)' && [ "$(cut -f2 "$cb/rej-$k.tsv" | sed '1d;$d' | sort -u)" = rejected ] \
    && pass "codegen-baseline: the driver's rejections ($k) are rows 'rejected', and the run succeeds" \
    || fail "codegen-baseline with a rejecting stub ($k, rc=$rc)"
done
for k in crash other noinclude panicrej hostgcc uncaught filenf rejword rejword2 cppfail expdepth explimit incdepth ifdepth parsedepth initdepth typesize initsize reprej ice icelc checker corrupt $fstubs; do
  rc=0; cbrun $k --seeds 0 --reps 2 --out "$cb/$k.tsv" 2> "$cb/$k.err" || rc=$?
  [ $rc -eq 1 ] && [ "$(cut -f2 "$cb/$k.tsv" | sed '1d;$d' | sort -u)" = failed ] \
    && has 'file(s) failed' < "$cb/$k.err" \
    && pass "codegen-baseline: a failure ($k) is a row 'failed' and the run exits 1" \
    || fail "codegen-baseline with a failing stub ($k, rc=$rc)"
done
# Only regular files are sources (not a directory named `sample.c`), and
# a source path that reads like a bug report is not one: the driver's
# own rejection naming it is a rejection.
dx="$cb/oddcorpus"; mkdir -p "$dx/tests/sample.c"
echo 'int main(void) { return 0; }' > "$dx/tests/sample.c/ok.c"
echo 'int main(void) { return 0; }' > "$dx/tests/old internal compiler error (a bug in lean-cc: x).c"
stub rejpath 'for a; do case $a in *.c) s=$a;; esac; done; echo "lean-cc: $s: outside the slice (1 reason above)" >&2; exit 1'
rc=0; bash scripts/codegen-baseline.sh --cc "$cb/cc-rejpath" --corpus "$dx" --seeds 0 --reps 1 --out "$cb/odd.tsv" 2> /dev/null || rc=$?
[ $rc -eq 0 ] && [ "$(sed '1d;$d' "$cb/odd.tsv" | wc -l)" -eq 2 ] && [ "$(cut -f2 "$cb/odd.tsv" | sed '1d;$d' | sort -u)" = rejected ] \
  && pass "codegen-baseline: regular files only, and a path that reads like a bug report is still a rejection" \
  || fail "codegen-baseline with odd paths (rc=$rc): $(cut -f1,2 "$cb/odd.tsv" | tr '\n' ' ')"
# A corpus path with a tab would corrupt the table: refused.
tx="$cb/tabcorpus"; mkdir -p "$tx/tests"; echo 'int main(void) { return 0; }' > "$tx/tests/a	b.c"
rc=0; bash scripts/codegen-baseline.sh --cc "$cb/cc-reject" --corpus "$tx" --seeds 0 --reps 1 --out "$cb/tab.tsv" 2> "$cb/tab.err" || rc=$?
[ $rc -eq 2 ] && has 'contains a tab' < "$cb/tab.err" \
  && pass "codegen-baseline: a corpus path with a tab is refused" || fail "codegen-baseline with a tab in a path (rc=$rc)"
# `--corpus link/..`, where link points into another tree: the tree
# checked and scanned is the physical parent, the other tree's, not the
# directory holding the link.
px="$cb/phys"; mkdir -p "$px/a/tests" "$px/b/inner" "$px/b/tests"
echo 'int main(void) { return 0; }' > "$px/a/tests/a_only.c"
echo 'int main(void) { return 0; }' > "$px/b/tests/b_only.c"
ln -sfn "$px/b/inner" "$px/a/link"
rc=0; bash scripts/codegen-baseline.sh --cc "$cb/cc-reject" --corpus "$px/a/link/.." --seeds 0 --reps 1 --out "$cb/phys.tsv" 2> /dev/null || rc=$?
[ $rc -eq 0 ] && grep -q '^tests/b_only.c' "$cb/phys.tsv" && ! grep -q 'a_only' "$cb/phys.tsv" \
  && pass "codegen-baseline: --corpus is resolved physically, for the checks and the scan alike" \
  || fail "codegen-baseline with --corpus link/.. (rc=$rc): $(cut -f1 "$cb/phys.tsv" 2> /dev/null | tr '\n' ' ')"
# A corpus whose tests/ is a symbolic link (find would not follow it): refused.
lx="$cb/linkcorpus"; mkdir -p "$lx" "$cb/linktarget/tests"; echo 'int main(void) { return 0; }' > "$cb/linktarget/tests/a.c"
ln -sfn "$cb/linktarget/tests" "$lx/tests"
rc=0; bash scripts/codegen-baseline.sh --cc "$cb/cc-reject" --corpus "$lx" --seeds 0 --reps 1 --out "$cb/link.tsv" 2> "$cb/link.err" || rc=$?
[ $rc -eq 2 ] && has 'symbolic link' < "$cb/link.err" \
  && pass "codegen-baseline: a corpus whose tests/ is a symbolic link is refused" || fail "codegen-baseline with a linked tests/ (rc=$rc)"
for a in "--seeds x" "--seeds -1" "--seeds 9223372036854775808" "--seeds 100001" "--reps 0" "--reps 1001" "--reps" "--timeout 0" "--timeout x" "--timeout 86401" "--timeout" "--bogus 1"; do
  rc=0; cbrun reject $a --out "$cb/bad.tsv" > /dev/null 2>&1 || rc=$?
  [ $rc -eq 2 ] && pass "codegen-baseline: '$a' is refused" || fail "codegen-baseline accepted '$a' (rc=$rc)"
done

# --- The micro suite's measurement (bench/micro/measure.sh), offline:
# stub compilers (gcc underneath, logging their arguments) and a stub
# `perf` on PATH that runs the program and writes the counters it is
# told to, so the checks on every run, the rows and the verdicts are
# tested without a PMU.
mm="$t/micro"; mkdir -p "$mm/bin" "$mm/gccbin"
mstub() {  # NAME BODY-BEFORE-GCC: a compiler stub; $out is the -o operand
  { printf '#!/usr/bin/env bash\nprintf "%%s\\n" "$*" >> %q\nout=; args=()\n' "$mm/$1.log"
    printf 'while [ $# -gt 0 ]; do case "$1" in -o) out=$2; shift 2 ;; -O*) shift ;; *) args+=("$1"); shift ;; esac; done\n'
    printf '%s\n' "$2"
    printf 'exec gcc -O0 -w "${args[@]}" -o "$out"\n'; } > "$mm/cc-$1"
  chmod +x "$mm/cc-$1"
}
mstub good ''
mstub bad 'printf "int main(void) { return 0; }\n" > "$out.c"; exec gcc -x c "$out.c" -o "$out"'
# A build whose executable is a script around the real program (built
# as $out.real): execution number MPHASE_K (1 the output check, 2 the
# profiled run, 3 the warm-up, 4 the timed run, with --reps 1) fails as
# MPHASE_MODE says: `out` prints extra output, `rc` exits 3 after the
# exact output (MPHASE_RC another status), `hang` records its PID in $mm/hang.pid and sleeps,
# `flood` prints without end, `closesleep` prints the exact output,
# closes its output and exits 4 s later, `swap` prints output of the reference's
# length with other digits (exit 0), `sig` prints the exact output and
# kills itself by SIGTERM. MPHASE_SLEEPB (`GLOB:K:SECONDS ...`) delays
# execution K of the builds whose executable's name matches GLOB.
# MPHASE_SLEEP (`K:SECONDS ...`) delays
# execution K. Each execution appends its number to $mm/exec.log.
mstub phase "$(cat <<'BODY'
gcc -O0 -w "${args[@]}" -o "$out.real" || exit 1
{ printf '#!/usr/bin/env bash\nc=$(cat %q 2>/dev/null || echo 0); c=$((c+1)); echo $c > %q; echo $c >> "$MM/exec.log"\n' "$out.count" "$out.count"
  printf 'if [ $c -eq "${MPHASE_K:-0}" ] && [ "$MPHASE_MODE" = hang ]; then echo $$ > "$MM/hang.pid"; exec sleep 300; fi\n'
  printf 'if [ $c -eq "${MPHASE_K:-0}" ] && [ "$MPHASE_MODE" = flood ]; then exec yes; fi\n'
  printf 'if [ $c -eq "${MPHASE_K:-0}" ] && [ "$MPHASE_MODE" = closesleep ]; then %q; exec > /dev/null 2>&1; sleep 4; exit 0; fi\n' "$out.real"
  printf 'if [ $c -eq "${MPHASE_K:-0}" ] && [ "$MPHASE_MODE" = swap ]; then %q | tr 0123456789 1234567890; exit 0; fi\n' "$out.real"
  printf 'if [ $c -eq "${MPHASE_K:-0}" ] && [ "$MPHASE_MODE" = sig ]; then %q; kill -TERM $$; fi\n' "$out.real"
  printf 'for e in ${MPHASE_SLEEP:-}; do [ "${e%%%%:*}" = $c ] && sleep "${e#*:}"; done\n'
  printf '%s\n' 'for e in ${MPHASE_SLEEPB:-}; do p=${e%%:*}; r=${e#*:}; case "${0##*/}" in $p) [ "${r%%:*}" = $c ] && sleep "${r#*:}" ;; esac; done'
  printf '%q; rc=$?\n' "$out.real"
  printf 'if [ $c -eq "${MPHASE_K:-0}" ]; then case "$MPHASE_MODE" in out) echo extra ;; rc) exit "${MPHASE_RC:-3}" ;; esac; fi\nexit $rc\n'; } > "$out"
chmod +x "$out"; exit 0
BODY
)"
# perf stat --no-scale -x, -o FILE -e EVENTS WAITER STATUS EXE: refuses (exit 99,
# running nothing) any other events or format than measure.py's pinned
# ones; runs WAITER STATUS EXE and writes the counts: instructions from
# the first line of $mm/counts whose glob matches EXE's name
# (`fib-lean-cc-O1 900`), else 1000; cycles that plus 7. MPERF_BAD
# (EVENT:KIND, KIND one of nc, zero, pct, missing) spoils one event's
# line: `<not counted>`, zero, 50.00 % running, or no line.
# MPERF_FAIL fails as perf does when the events are refused (a
# diagnostic, exit 255, nothing run). MPERF_RC0 exits 0 whatever the
# workload did, as perf does for a workload killed by a signal.
# MPERF_RCX exits with that status whatever the workload did.
# MPERF_EXECFAIL gives the wrapper an executable that cannot be started.
# MPERF_NOSTATUS runs the workload without the wrapper (no status file).
# MPERF_TRUNC leaves a truncated status record (`0`, no newline).
# MPERF_HELPER leaves a process of its own (`sleep 300`, its PID in
# $MM/helper-EXE.pid, per executable) in the group, independent of the
# wrapper and workload.
# MPERF_NPROC runs the wrapper with a process limit of 1 (RLIMIT_NPROC),
# so that its fork fails (EAGAIN) before the workload runs.
# MPERF_PMU=NAME names the events by that PMU (a hybrid host's
# `cpu_core/instructions:uD/`) at 100.00 % (rounded), with cpu_atom's
# rows not counted; MPERF_PMU=split gives cpu_core's counts at 100.00 %
# and small positive counts on cpu_atom at 0.00 %.
cat > "$mm/bin/perf" <<'PERF'
#!/usr/bin/env bash
[ "$1 $2 $3 $4" = "stat --no-scale -x, -o" ] && [ "$6 $7" = "-e instructions:uD,cycles:uD" ] && [ $# -eq 10 ] || { echo "perf stub: unexpected arguments: $*" >&2; exit 99; }
o=$5; shift 7
[ -n "${MPERF_FAIL:-}" ] && { echo "Error: access to performance monitoring and observability operations is limited." >&2; exit 255; }
[ -n "${MPERF_EXECFAIL:-}" ] && set -- "$1" "$2" /nonexistent/workload
[ -n "${MPERF_HELPER:-}" ] && { sleep 300 & echo $! > "$MM/helper-${3##*/}.pid"; }
if [ -n "${MPERF_NOSTATUS:-}" ]; then "$3"; rc=$?
elif [ -n "${MPERF_TRUNC:-}" ]; then "$@"; rc=$?; printf 0 > "$2"
elif [ -n "${MPERF_NPROC:-}" ]; then (ulimit -u 1 && exec "$@"); rc=$?
else "$@"; rc=$?; fi
n=1000; b=${3##*/}
if [ -f "$MM/counts" ]; then while read -r g v; do case "$b" in $g) n=$v; break ;; esac; done < "$MM/counts"; fi
line() {  # EVENT VALUE
  local v=$2 p=100.00
  case "${MPERF_BAD:-}" in "$1:nc") v='<not counted>' ;; "$1:zero") v=0 ;; "$1:pct") p=50.00 ;; "$1:missing") return ;; esac
  case "${MPERF_PMU:-}" in
    '') printf '%s,,%s,100,%s,,\n' "$v" "$1" "$p" ;;
    split) printf '%s,,cpu_core/%s/,100000,%s,,\n%s,,cpu_atom/%s/,1,0.00,,\n' "$v" "$1" "$p" 5 "$1" ;;
    *) printf '%s,,%s/%s/,100,%s,,\n<not counted>,,cpu_atom/%s/,0,0.00,,\n' "$v" "$MPERF_PMU" "$1" "$p" "$1" ;;
  esac
}
{ printf '# started on\n\n'; line instructions:uD "$n"; line cycles:uD "$((n+7))"; } > "$o"
[ -n "${MPERF_RC0:-}" ] && exit 0
[ -n "${MPERF_RCX:-}" ] && exit "$MPERF_RCX"
exit $rc
PERF
chmod +x "$mm/bin/perf"
# size, except that under MSIZE_RC it gives its report and exits with
# that status, under MSIZE_EMPTY it succeeds with no report, under
# MSIZE_NOTEXT with a report that has no .text row, and under MSIZE_HANG
# it records its PID (in $MM/size-EXE.pid, per executable) and does not finish.
# Under MSIZE_REAL, an executable that is a script around $exe.real
# (cc-phase's) has the size of $exe.real.
printf '#!/usr/bin/env bash\n[ -n "${MSIZE_RC:-}" ] && { %q "$@"; exit "$MSIZE_RC"; }\n[ -n "${MSIZE_EMPTY:-}" ] && exit 0\n[ -n "${MSIZE_HANG:-}" ] && { l=${*: -1}; echo $$ > "$MM/size-${l##*/}.pid"; exec sleep 300; }\n[ -n "${MSIZE_NOTEXT:-}" ] && { printf "x  :\\nsection   size   addr\\n.data   16   0\\nTotal   16\\n"; exit 0; }\n[ -n "${MSIZE_REAL:-}" ] && [ -e "${*: -1}.real" ] && set -- "${@:1:$#-1}" "${*: -1}.real"\nexec %q "$@"\n' "$(command -v size)" "$(command -v size)" > "$mm/bin/size"
chmod +x "$mm/bin/size"
# gone PID: the process has exited (a zombie not yet reaped counts),
# waiting up to 5 s for the kill to land.
gone() {
  local s i
  for i in $(seq 50); do
    s=$(ps -o stat= -p "$1" 2> /dev/null) || return 0
    case $s in Z*) return 0 ;; esac
    sleep 0.1
  done
  return 1
}
# gcc, except: under MGCC_FAIL=ref the reference build of sieve fails,
# under MGCC_FAIL=O1fib the gcc -O1 build of fib; under MGCC_REF (exit,
# hang, flood) sieve's reference is a program that prints `x` and exits
# 3, does not finish, or prints without end.
real_gcc=$(command -v gcc)
{ printf '#!/usr/bin/env bash\nreal=%q\n' "$real_gcc"
  cat <<'GCC'
out=${*: -1}
case "${MGCC_FAIL:-}:$*" in ref:*sieve.c*-ref|O1fib:"-O1 -w "*fib.c*) exit 1 ;; esac
case "${MGCC_REF:-}:$*" in
  exit:*sieve.c*-ref) prog='int puts(const char *); int main(void) { puts("x"); return 3; }' ;;
  hang:*sieve.c*-ref) prog='int main(void) { for (;;); }' ;;
  flood:*sieve.c*-ref) prog='int putchar(int); int main(void) { for (;;) putchar(120); }' ;;
  *) exec "$real" "$@" ;;
esac
printf '%s\n' "$prog" | exec "$real" -w -x c - -o "$out"
GCC
} > "$mm/gccbin/gcc"
chmod +x "$mm/gccbin/gcc"
export MM="$mm"
# The stub perf's counts are small: the instruction floor (measure.py's
# INSTR_FLOOR) is lowered for them, except in its own test.
export MICRO_TEST_INSTR_FLOOR=1
counts() { printf '%s\n' "$@" > "$mm/counts"; }
mrun() {  # OUT ARGS...: the measurement with the stub perf, its status in $mrc
  mrc=0; PATH="$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --timeout 30 --out "$mm/$1.tsv" "${@:2}" 2> "$mm/$1.err" || mrc=$?
}
counts 'fib-lean-cc-O0 900' 'sieve-lean-cc-O0 900' 'fib-lean-cc-O2 900' 'sieve-lean-cc-O2 900'
mrun fewer --cc "$mm/cc-good" --base-cc "$mm/cc-good" --levels O0,O2 fib sieve
[ $mrc -eq 0 ] && [ "$(sed 1d "$mm/fewer.tsv" | cut -f1-3 | tr '\t\n' ': ')" = "fib:lean-cc-O0:ok fib:lean-cc-O2:ok fib:gcc-O0:ok fib:gcc-O1:ok fib:base-O0:ok fib:base-O2:ok sieve:lean-cc-O0:ok sieve:lean-cc-O2:ok sieve:gcc-O0:ok sieve:gcc-O1:ok sieve:base-O0:ok sieve:base-O2:ok " ] \
  && grep -q "O0: candidate / base instructions, geometric mean 0.9000: no verdict (a subset of the suite); over 2 of the suite's 6 programs, not an enablement result;" "$mm/fewer.err" \
  && grep -q "O2: candidate / base instructions, geometric mean 0.9000: no verdict (a subset of the suite)" "$mm/fewer.err" \
  && [ "$(grep -c -- '^-O0 ' "$mm/good.log")" -eq 4 ] && [ "$(grep -c -- '^-O2 ' "$mm/good.log")" -eq 4 ] \
  && [ "$(awk '{ l = $NF; sub(/.*-/, "", l); e = ""; for (i = 1; i <= NF; i++) if ($i ~ /^-O/) e = $i; if ("-" l != $1 || e != $1) bad++ } END { print NR, bad + 0 }' "$mm/good.log")" = "8 0" ] \
  && pass "micro measure: --levels builds candidate and base at each level (-O0, -O2), each compile's first and last (effective) level its row's, one row each; over a subset, the mean with no verdict" \
  || fail "micro measure: levels and verdict (rc=$mrc): $(tail -n 3 "$mm/fewer.err")"
# Every field of a row: the counts, a positive wall time, and the .text
# size of the same build (the stub's and gcc's builds are deterministic).
gcc -O0 -w "$root/bench/micro/fib.c" -o "$mm/fib-o0"; gcc -O1 -w "$root/bench/micro/fib.c" -o "$mm/fib-o1"
tx() { size -A "$1" | awk '$1 == ".text" { print $2 }'; }
fields_ok=1
while IFS=$'\t' read -r p b s i c w x; do
  case "$p:$b" in fib:lean-cc-O0|fib:lean-cc-O2) ei=900; ex=$(tx "$mm/fib-o0") ;; fib:gcc-O1) ei=1000; ex=$(tx "$mm/fib-o1") ;;
    fib:*) ei=1000; ex=$(tx "$mm/fib-o0") ;; *) continue ;; esac
  [ "$s" = ok ] && [ "$i" = "$ei" ] && [ "$c" = "$((ei+7))" ] && [ "$w" -gt 0 ] && [ "$x" = "$ex" ] || { fields_ok=0; echo "  row: $p $b $s $i $c $w $x (expected $ei, $((ei+7)), $ex)"; }
done < <(sed 1d "$mm/fewer.tsv")
[ "$(head -n 1 "$mm/fewer.tsv")" = "$(printf 'program\tbuild\tstatus\tinstructions\tcycles\twall_ns_median_indicative\ttext_bytes')" ] || { fields_ok=0; echo "  header: $(head -n 1 "$mm/fewer.tsv")"; }
[ $fields_ok -eq 1 ] && pass "micro measure: the header, and every field of a row (instructions, distinct cycles, a positive wall time, the build's .text size)" \
  || fail "micro measure: row fields"
# The verdicts, each over the whole suite (no programs named; a verdict
# is given only there). vrun OUT COUNTS... runs it at the given counts
# (a glob per executable, `$mm/counts`), at -O1 unless OUT is perlevel.
vrun() {
  local out=$1; shift; counts "$@"
  if [ "$out" = perlevel ]; then mrun "$out" --cc "$mm/cc-good" --base-cc "$mm/cc-good" --levels O0,O1
  else mrun "$out" --cc "$mm/cc-good" --base-cc "$mm/cc-good" --levels O1; fi
}
vok() {  # OUT PATTERN: the run exited 0 and its stderr has the line
  [ $mrc -eq 0 ] && grep -q "$2" "$mm/$1.err"
}
vrun vfewer '*-lean-cc-O1 900'
vok vfewer "O1: candidate / base instructions, geometric mean 0.9000: fewer; over the suite's 6 programs;" \
  && pass "micro measure: a 10 % saving over the whole suite is 'fewer'" || fail "micro measure: fewer (rc=$mrc): $(tail -n 3 "$mm/vfewer.err")"
vrun perlevel '*-lean-cc-O0 900' '*-base-O0 1000' '*-lean-cc-O1 1000' '*-base-O1 800'
vok perlevel "O0: candidate / base instructions, geometric mean 0.9000: fewer" && vok perlevel "O1: candidate / base instructions, geometric mean 1.2500: more" \
  && pass "micro measure: each level's candidate is compared with the base at that level (distinct base counts)" \
  || fail "micro measure: per-level base (rc=$mrc): $(tail -n 4 "$mm/perlevel.err")"
vrun geo 'fib-lean-cc-O1 500' 'sieve-lean-cc-O1 2000'
vok geo "O1: candidate / base instructions, geometric mean 1.0000: tie" \
  && pass "micro measure: the verdict is on the geometric mean (ratios 0.5, 2.0 and four 1s are a tie, not the arithmetic 1.17)" \
  || fail "micro measure: geometric mean (rc=$mrc): $(tail -n 3 "$mm/geo.err")"
# At a cutoff exactly (unequal ratios whose product is the cutoff to the
# sixth), a tie; just past it on the deciding side by one part in 10^17
# (which rounds onto the cutoff as a float), the decision.
vrun lowcut 'fib-lean-cc-O1 48951' 'sieve-lean-cc-O1 100899' 'fib-base-O1 50500' 'sieve-base-O1 98000' '*-lean-cc-O1 999'
vok lowcut "geometric mean 0.9990: tie" && pass "micro measure: a mean exactly at the lower cutoff is a tie" || fail "micro measure: lower cutoff (rc=$mrc): $(tail -n 3 "$mm/lowcut.err")"
vrun highcut 'fib-lean-cc-O1 99099' 'sieve-lean-cc-O1 9191' 'fib-base-O1 101000' 'sieve-base-O1 9000' '*-lean-cc-O1 1001'
vok highcut "geometric mean 1.0010: tie" && pass "micro measure: a mean exactly at the upper cutoff is a tie" || fail "micro measure: upper cutoff (rc=$mrc): $(tail -n 3 "$mm/highcut.err")"
vrun lowpast 'fib-lean-cc-O1 99899999999999999' 'fib-base-O1 100000000000000000' '*-lean-cc-O1 999'
vok lowpast "geometric mean 0.9990: fewer" && pass "micro measure: a mean just below the lower cutoff is 'fewer' (exactly, not in floating point)" || fail "micro measure: below the lower cutoff (rc=$mrc): $(tail -n 3 "$mm/lowpast.err")"
vrun highpast 'fib-lean-cc-O1 100100000000000001' 'fib-base-O1 100000000000000000' '*-lean-cc-O1 1001'
vok highpast "geometric mean 1.0010: more" && pass "micro measure: a mean just above the upper cutoff is 'more' (exactly, not in floating point)" || fail "micro measure: above the upper cutoff (rc=$mrc): $(tail -n 3 "$mm/highpast.err")"
rm -f "$mm/counts"
counts 'fib-lean-cc-O1 900'
mrun part --cc "$mm/cc-good" --base-cc "$mm/cc-bad" --levels O1 fib
[ $mrc -eq 1 ] && [ "$(grep -c $'\tmismatch\t' "$mm/part.tsv")" -eq 1 ] && grep -q "base-O1: mismatch" "$mm/part.err" \
  && grep -q "O1: candidate / base instructions: inconclusive (no programs measured by both)" "$mm/part.err" && grep -q "the report is incomplete" "$mm/part.err" \
  && pass "micro measure: a build whose program prints other output is 'mismatch', no overlap is 'inconclusive', and the report is incomplete (exit 1)" \
  || fail "micro measure: mismatch (rc=$mrc): $(tail -n 3 "$mm/part.err")"
mstub badsieve 'case "${args[*]}" in *sieve.c*) printf "int main(void) { return 0; }\n" > "$out.c"; exec gcc -x c "$out.c" -o "$out" ;; esac'
counts 'fib-lean-cc-O1 900' 'sieve-lean-cc-O1 900'
mrun part2 --cc "$mm/cc-badsieve" --base-cc "$mm/cc-good" --levels O1 fib sieve
[ $mrc -eq 1 ] && grep -q "geometric mean 0.9000 (PARTIAL: 1 of 2 programs): inconclusive" "$mm/part2.err" \
  && pass "micro measure: a comparison missing a program is 'inconclusive', not a verdict" || fail "micro measure: partial (rc=$mrc): $(tail -n 3 "$mm/part2.err")"
rm -f "$mm/counts"
# Each event spoiled on its own, the other valid: not counted, zero, not
# of the whole run (50.00 %), absent.
cok=1
for ev in instructions:uD cycles:uD; do
  for kind in nc zero pct missing; do
    MPERF_BAD=$ev:$kind mrun bad --cc "$mm/cc-good" --levels O1 fib
    [ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: no-counters" "$mm/bad.err" || { cok=0; echo "  $ev $kind: rc=$mrc $(grep lean-cc-O1 "$mm/bad.err")"; }
  done
done
[ $cok -eq 1 ] && pass "micro measure: either event not counted, zero, partial or absent, the other valid, is 'no-counters'" \
  || fail "micro measure: a spoiled event"
mrun missing --cc "$mm/no-such-cc" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: build-failed (cannot run" "$mm/missing.err" && [ "$(grep -c $'\tbuild-failed\t' "$mm/missing.tsv")" -eq 1 ] \
  && [ "$(grep -c $'\tok\t' "$mm/missing.tsv")" -eq 2 ] \
  && pass "micro measure: a compiler that cannot run is 'build-failed', the other rows kept" || fail "micro measure: missing compiler (rc=$mrc): $(tail -n 2 "$mm/missing.err")"
mstub noexec 'gcc -O0 -w "${args[@]}" -o "$out" && chmod -x "$out"; exit $?'
mrun noexec --cc "$mm/cc-noexec" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: launch-failed" "$mm/noexec.err" && [ "$(grep -c $'\tok\t' "$mm/noexec.tsv")" -eq 2 ] \
  && pass "micro measure: an executable that cannot be started is 'launch-failed'" || fail "micro measure: launch failure (rc=$mrc): $(tail -n 2 "$mm/noexec.err")"
# The same failure observed after the deadline (the test hook delays the
# launch past it) is a timeout.
mrc=0; MICRO_TEST_LAUNCH_DELAY=fib-lean-cc-O1:2.5 PATH="$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --timeout 1 --cc "$mm/cc-noexec" --levels O1 --out "$mm/noexecl.tsv" fib 2> "$mm/noexecl.err" || mrc=$?
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: timeout" "$mm/noexecl.err" \
  && pass "micro measure: a launch failure observed after the deadline is a timeout" || fail "micro measure: late launch failure (rc=$mrc): $(grep 'fib lean-cc-O1' "$mm/noexecl.err")"
mstub slow 'echo $$ > "$MM/slowcc.pid"; exec sleep 300'
mrc=0; PATH="$mm/bin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --build-timeout 2 --cc "$mm/cc-slow" --levels O1 --out "$mm/slow.tsv" fib 2> "$mm/slow.err" || mrc=$?
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: build-timeout" "$mm/slow.err" && [ -s "$mm/slowcc.pid" ] && gone "$(cat "$mm/slowcc.pid")" \
  && pass "micro measure: a compile past --build-timeout is 'build-timeout', and killed" || fail "micro measure: build timeout (rc=$mrc)"
MGCC_FAIL=ref mrun reffail --cc "$mm/cc-good" --levels O1 fib sieve
[ $mrc -eq 1 ] && [ "$(grep -c $'^sieve\t[^\t]*\treference-failed\t' "$mm/reffail.tsv")" -eq 3 ] && [ "$(grep -c $'^fib\t[^\t]*\tok\t' "$mm/reffail.tsv")" -eq 3 ] \
  && grep -q "sieve: the gcc -O0 reference fails" "$mm/reffail.err" \
  && pass "micro measure: a program whose reference fails has 'reference-failed' rows, and the others are measured" \
  || fail "micro measure: reference failure (rc=$mrc): $(tail -n 3 "$mm/reffail.err")"
# A failure at each execution, in both modes: the run stops there.
for k in 1 2 3 4; do
  for mode in out rc; do
    rm -f "$mm/exec.log"
    MPHASE_K=$k MPHASE_MODE=$mode mrun "phase$k$mode" --cc "$mm/cc-phase" --levels O1 fib
    case $mode in out) why="more than [0-9]* bytes of output" ;; rc) why="exit 3" ;; esac
    [ $mrc -eq 1 ] && [ "$(grep -c $'\tmismatch\t' "$mm/phase$k$mode.tsv")" -eq 1 ] && grep -q "fib lean-cc-O1: mismatch (.*$why)" "$mm/phase$k$mode.err" \
      && [ "$(tail -n 1 "$mm/exec.log")" = "$k" ] \
      && pass "micro measure: a failure ($mode) at execution $k of 4 is 'mismatch', and stops the build's measurement" \
      || fail "micro measure: failure $mode at execution $k (rc=$mrc): $(tail -n 2 "$mm/phase$k$mode.err") $(tr '\n' ' ' < "$mm/exec.log" 2> /dev/null)"
  done
done
rm -f "$mm/exec.log" "$mm/hang.pid"
MPHASE_K=4 mrun script --cc "$mm/cc-phase" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: no-size" "$mm/script.err" \
  && pass "micro measure: an executable whose size cannot be read is 'no-size'" || fail "micro measure: no size (rc=$mrc): $(tail -n 2 "$mm/script.err")"
rm -f "$mm"/helper-*.pid
mrc=0; MPERF_HELPER=1 MPHASE_K=2 MPHASE_MODE=hang PATH="$mm/bin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --timeout 2 --cc "$mm/cc-phase" --levels O1 --out "$mm/phang.tsv" fib 2> "$mm/phang.err" || mrc=$?
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: timeout" "$mm/phang.err" && [ -s "$mm/hang.pid" ] && gone "$(cat "$mm/hang.pid")" \
  && [ -s "$mm/helper-fib-lean-cc-O1.pid" ] && gone "$(cat "$mm/helper-fib-lean-cc-O1.pid")" \
  && pass "micro measure: a program hanging under perf is 'timeout', and the group is killed (the workload, and a process perf left beside it)" || fail "micro measure: perf timeout (rc=$mrc)"
# An interruption kills the running program's group too. (An
# asynchronous command ignores SIGINT; restore it before the exec.)
rm -f "$mm/hang.pid"
MPHASE_K=1 MPHASE_MODE=hang PATH="$mm/bin:$PATH" python3 -c 'import os, signal, sys; signal.signal(signal.SIGINT, signal.SIG_DFL); os.execvp(sys.argv[1], sys.argv[1:])' \
  "$root/bench/micro/measure.sh" --reps 1 --timeout 60 --cc "$mm/cc-phase" --levels O1 --out "$mm/int.tsv" fib 2> "$mm/int.err" &
ipid=$!
for _ in $(seq 100); do [ -s "$mm/hang.pid" ] && break; sleep 0.1; done
kill -INT "$ipid" 2> /dev/null; mrc=0; wait "$ipid" || mrc=$?
[ $mrc -eq 130 ] && [ -s "$mm/hang.pid" ] && gone "$(cat "$mm/hang.pid")" && [ ! -e "$mm/int.tsv" ] \
  && pass "micro measure: an interrupted measurement (SIGINT) kills the running program, exits 130 and writes no report" || fail "micro measure: interruption (rc=$mrc)"
# One SIGTERM during the profiled run (execution 2, under perf and the
# wrapper): the whole group goes, perf, the wrapper and the workload (a
# descendant, not the direct child) and a process perf left beside them,
# well before the run's deadline.
rm -f "$mm/hang.pid" "$mm"/helper-*.pid
MPERF_HELPER=1 MPHASE_K=2 MPHASE_MODE=hang PATH="$mm/bin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --timeout 60 --cc "$mm/cc-phase" --levels O1 --out "$mm/pint.tsv" fib 2> "$mm/pint.err" &
ipid=$!
for _ in $(seq 100); do [ -s "$mm/hang.pid" ] && break; sleep 0.1; done
t0=$(cut -d' ' -f1 /proc/uptime); kill -TERM "$ipid" 2> /dev/null; mrc=0; wait "$ipid" || mrc=$?
[ $mrc -eq 143 ] && [ -s "$mm/hang.pid" ] && gone "$(cat "$mm/hang.pid")" && [ -s "$mm/helper-fib-lean-cc-O1.pid" ] && gone "$(cat "$mm/helper-fib-lean-cc-O1.pid")" \
  && awk -v a="$t0" -v b="$(cut -d' ' -f1 /proc/uptime)" 'BEGIN { exit !(b - a < 10) }' && [ ! -e "$mm/pint.tsv" ] \
  && pass "micro measure: one SIGTERM during the profiled run kills the workload under perf and the wrapper, exits 143 and writes no report" || fail "micro measure: SIGTERM under perf (rc=$mrc): $(tail -n 2 "$mm/pint.err")"
# Two signals back to back (SIGINT, then SIGTERM, unsynchronised): the
# group is still killed, and the signal the script records first decides
# the exit (130 or 143; the tests below deliver the second signal after
# the first is recorded, and check the exact status).
rm -f "$mm/hang.pid"
MPHASE_K=1 MPHASE_MODE=hang PATH="$mm/bin:$PATH" python3 -c 'import os, signal, sys; signal.signal(signal.SIGINT, signal.SIG_DFL); os.execvp(sys.argv[1], sys.argv[1:])' \
  "$root/bench/micro/measure.sh" --reps 1 --timeout 60 --cc "$mm/cc-phase" --levels O1 --out "$mm/int2.tsv" fib 2> "$mm/int2.err" &
ipid=$!
for _ in $(seq 100); do [ -s "$mm/hang.pid" ] && break; sleep 0.1; done
kill -INT "$ipid" 2> /dev/null; kill -TERM "$ipid" 2> /dev/null; mrc=0; wait "$ipid" || mrc=$?
{ [ $mrc -eq 130 ] || [ $mrc -eq 143 ]; } && [ -s "$mm/hang.pid" ] && gone "$(cat "$mm/hang.pid")" && [ ! -e "$mm/int2.tsv" ] \
  && pass "micro measure: SIGINT then SIGTERM sent at once: the running program is killed, exit 130 or 143 (whichever the script records first)" || fail "micro measure: two signals (rc=$mrc)"
# A SIGTERM in the start-up window of a child (the test hook signals the
# script right after starting the compile, before its cleanup is in
# place) still kills that child's group.
mstub slowpid 'exec sleep 300'
mrc=0; MICRO_TEST_SIGNAL_AFTER_SPAWN=cc-slowpid PATH="$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --cc "$mm/cc-slowpid" --levels O1 --out "$mm/window.tsv" fib 2> "$mm/window.err" || mrc=$?
wpid=$(sed -n 's/^measure: test hook: SIGTERM after starting PID \([0-9]*\)$/\1/p' "$mm/window.err")
[ $mrc -eq 143 ] && [ -n "$wpid" ] && gone "$wpid" && [ ! -e "$mm/window.tsv" ] \
  && pass "micro measure: a SIGTERM while a child is being started kills its group" || fail "micro measure: start-up window (rc=$mrc, pid ${wpid:-none})"
# A failure of the setup after the launch (the selector's creation,
# made to raise ENFILE): the error propagates, and the child, already
# started, is killed and reaped all the same.
mrc=0; python3 -I -c '
import os, selectors, sys, time
sys.dont_write_bytecode = True
sys.path.insert(0, sys.argv[1])
import measure
def boom():
    raise OSError(23, "injected ENFILE")
selectors.DefaultSelector = boom
pids = []
spawn = measure._spawn
def spy(a, e):
    p = spawn(a, e); pids.append(p.pid); return p
measure._spawn = spy
try:
    measure.run_group(["sleep", "300"], 30)
    sys.exit("run_group returned")
except OSError as e:
    assert "injected ENFILE" in str(e), e
assert len(pids) == 1 and not os.path.exists(f"/proc/{pids[0]}"), pids
assert measure._active[0] is None
' "$root/bench/micro" 2> "$mm/selfail.err" || mrc=$?
[ $mrc -eq 0 ] && pass "micro measure: a setup failure after the launch (the selector) propagates, the child killed and reaped" \
  || fail "micro measure: setup failure after launch: $(tail -n 2 "$mm/selfail.err")"
# A second signal while the first is being reported (the test hook sends
# SIGTERM from the handler of the SIGINT) changes nothing: exit 130, no
# traceback.
rm -f "$mm/hang.pid"
MICRO_TEST_SIGNAL_WHILE_STOPPING=1 MPHASE_K=1 MPHASE_MODE=hang PATH="$mm/bin:$PATH" python3 -c 'import os, signal, sys; signal.signal(signal.SIGINT, signal.SIG_DFL); os.execvp(sys.argv[1], sys.argv[1:])' \
  "$root/bench/micro/measure.sh" --reps 1 --timeout 60 --cc "$mm/cc-phase" --levels O1 --out "$mm/int3.tsv" fib 2> "$mm/int3.err" &
ipid=$!
for _ in $(seq 100); do [ -s "$mm/hang.pid" ] && break; sleep 0.1; done
kill -INT "$ipid" 2> /dev/null; mrc=0; wait "$ipid" || mrc=$?
[ $mrc -eq 130 ] && grep -q "stopped by signal 2" "$mm/int3.err" && ! grep -q Traceback "$mm/int3.err" && [ ! -e "$mm/int3.tsv" ] \
  && pass "micro measure: a second signal while the first is reported keeps the first's exit (130), with no traceback" || fail "micro measure: signal while stopping (rc=$mrc): $(tail -n 2 "$mm/int3.err")"
# The other order: SIGTERM first, then SIGINT (from the hook) while it is
# reported: exit 143.
rm -f "$mm/hang.pid"
MICRO_TEST_SIGNAL_WHILE_STOPPING=1 MPHASE_K=1 MPHASE_MODE=hang PATH="$mm/bin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --timeout 60 --cc "$mm/cc-phase" --levels O1 --out "$mm/int4.tsv" fib 2> "$mm/int4.err" &
ipid=$!
for _ in $(seq 100); do [ -s "$mm/hang.pid" ] && break; sleep 0.1; done
kill -TERM "$ipid" 2> /dev/null; mrc=0; wait "$ipid" || mrc=$?
[ $mrc -eq 143 ] && grep -q "stopped by signal 15" "$mm/int4.err" && ! grep -q Traceback "$mm/int4.err" && [ -s "$mm/hang.pid" ] && gone "$(cat "$mm/hang.pid")" \
  && pass "micro measure: SIGTERM first, then SIGINT while it is reported: exit 143" || fail "micro measure: SIGTERM then SIGINT (rc=$mrc): $(tail -n 2 "$mm/int4.err")"
# SIGTERM and SIGINT pending together (sent while the script is stopped):
# SIGINT is handled first, exit 130, and the program is killed.
rm -f "$mm/hang.pid"
MPHASE_K=1 MPHASE_MODE=hang PATH="$mm/bin:$PATH" python3 -c 'import os, signal, sys; signal.signal(signal.SIGINT, signal.SIG_DFL); os.execvp(sys.argv[1], sys.argv[1:])' \
  "$root/bench/micro/measure.sh" --reps 1 --timeout 60 --cc "$mm/cc-phase" --levels O1 --out "$mm/int5.tsv" fib 2> "$mm/int5.err" &
ipid=$!
for _ in $(seq 100); do [ -s "$mm/hang.pid" ] && break; sleep 0.1; done
kill -STOP "$ipid"
for _ in $(seq 100); do case $(ps -o stat= -p "$ipid") in T*) break ;; esac; sleep 0.05; done
st=$(ps -o stat= -p "$ipid")
kill -TERM "$ipid"; kill -INT "$ipid"; kill -CONT "$ipid"; mrc=0; wait "$ipid" || mrc=$?
[ "${st:0:1}" = T ] && [ $mrc -eq 130 ] && ! grep -q Traceback "$mm/int5.err" && [ -s "$mm/hang.pid" ] && gone "$(cat "$mm/hang.pid")" && [ ! -e "$mm/int5.tsv" ] \
  && pass "micro measure: SIGTERM and SIGINT pending together: SIGINT is handled first (exit 130)" || fail "micro measure: pending signals (rc=$mrc): $(tail -n 2 "$mm/int5.err")"
# SIGINT and SIGTERM between the two handlers' installations (the test
# hook): both wait for both handlers, SIGINT is handled first: exit 130,
# no traceback.
mrc=0; MICRO_TEST_SIGNAL_AT_START=1 PATH="$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --cc "$mm/cc-good" --levels O1 --out "$mm/int6.tsv" fib 2> "$mm/int6.err" || mrc=$?
[ $mrc -eq 130 ] && ! grep -q Traceback "$mm/int6.err" && [ ! -e "$mm/int6.tsv" ] \
  && pass "micro measure: SIGINT and SIGTERM while the handlers are installed: exit 130" || fail "micro measure: signal at start (rc=$mrc): $(tail -n 2 "$mm/int6.err")"
# Bytes read after the deadline are late: with every read of the
# workload delayed past it (the test hook), its endless output is a
# timeout, not an overflow.
mrc=0
MICRO_TEST_READ_DELAY=fib-lean-cc-O1:2.5 MPHASE_K=1 MPHASE_MODE=flood PATH="$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --timeout 1 --cc "$mm/cc-phase" --levels O1 --out "$mm/late.tsv" fib 2> "$mm/late.err" || mrc=$?
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: timeout" "$mm/late.err" \
  && pass "micro measure: output read after the deadline is a timeout, not an overflow" || fail "micro measure: late read (rc=$mrc): $(grep 'fib lean-cc-O1' "$mm/late.err")"
# An empty --cc, --base-cc or --out operand is refused (exit 2), nothing measured.
eok=1
for o in --cc --base-cc --out; do
  mrc=0; PATH="$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 "$o" "" fib > "$mm/empty.out" 2> "$mm/empty.err" || mrc=$?
  [ $mrc -eq 2 ] && grep -q -- "$o is given an empty operand" "$mm/empty.err" && [ ! -s "$mm/empty.out" ] || { eok=0; fail "micro measure: an empty $o (rc=$mrc): $(tail -n 1 "$mm/empty.err")"; }
done
[ $eok = 1 ] && pass "micro measure: an empty --cc, --base-cc or --out operand is refused, with no report"
# A failing reference execution (exit 3 after printing, no end, endless
# output) gives its program 'reference-failed' rows; the others are measured.
for m in exit:30 hang:3 flood:30; do
  MGCC_REF=${m%:*} mrun "ref${m%:*}" --cc "$mm/cc-good" --levels O1 --timeout "${m#*:}" fib sieve
  [ $mrc -eq 1 ] && [ "$(grep -c $'^sieve\t[^\t]*\treference-failed\t\t\t\t$' "$mm/ref${m%:*}.tsv")" -eq 3 ] \
    && [ "$(grep -c $'^fib\t[^\t]*\tok\t' "$mm/ref${m%:*}.tsv")" -eq 3 ] \
    && pass "micro measure: a reference that runs but fails (${m%:*}) has 'reference-failed' rows, the others measured" \
    || fail "micro measure: reference ${m%:*} (rc=$mrc): $(tail -n 3 "$mm/ref${m%:*}.err")"
done
# A compiler that runs and fails, or prints past 16 MiB, is 'build-failed'
# with no measurements; the next program is measured.
mstub failc 'case "${args[*]}" in *fib.c*) echo "failc: refused" >&2; exit 1 ;; esac'
mstub floodc 'case "${args[*]}" in *fib.c*) head -c 17000000 /dev/zero; exit 0 ;; esac'
for c in failc floodc; do
  mrun "$c" --cc "$mm/cc-$c" --levels O1 fib sieve
  [ $mrc -eq 1 ] && [ "$(grep -c $'^fib\tlean-cc-O1\tbuild-failed\t\t\t\t$' "$mm/$c.tsv")" -eq 1 ] \
    && [ "$(grep -c $'^sieve\tlean-cc-O1\tok\t' "$mm/$c.tsv")" -eq 1 ] \
    && pass "micro measure: a compiler that $( [ $c = failc ] && echo "exits 1" || echo "prints past 16 MiB") is 'build-failed', and the next program is measured" \
    || fail "micro measure: $c (rc=$mrc): $(tail -n 3 "$mm/$c.err")"
done
grep -q "fib lean-cc-O1: build-failed (failc: refused)" "$mm/failc.err" && pass "micro measure: a failing compile's diagnostic is reported" || fail "micro measure: failc diagnostic"
# A failed gcc row makes the candidate/base verdict inconclusive (the
# report is incomplete), though every candidate/base pair was measured.
counts '*-lean-cc-O1 900'
MGCC_FAIL=O1fib mrun gccfail --cc "$mm/cc-good" --base-cc "$mm/cc-good" --levels O1
[ $mrc -eq 1 ] && grep -q "fib gcc-O1: build-failed" "$mm/gccfail.err" && [ "$(grep -c $'\tbase-O1\tok\t' "$mm/gccfail.tsv")" -eq 6 ] \
  && grep -q "O1: candidate / base instructions, geometric mean 0.9000: inconclusive (the report is incomplete); over the suite's 6 programs;" "$mm/gccfail.err" \
  && ! grep -q ": fewer;" "$mm/gccfail.err" \
  && pass "micro measure: in an incomplete whole-suite report (every candidate/base pair measured) the verdict is 'inconclusive'" || fail "micro measure: gcc row failure (rc=$mrc): $(tail -n 3 "$mm/gccfail.err")"
rm -f "$mm/counts"
# A report that cannot reach its destination (stdout a pipe whose reader
# has gone) gives no comparison, and exit 1.
counts '*-lean-cc-O1 900'
mrc=0; PATH="$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --cc "$mm/cc-good" --base-cc "$mm/cc-good" --levels O1 2> "$mm/epipe.err" | true
mrc=${PIPESTATUS[0]}
[ "$mrc" -eq 1 ] && grep -q "the report could not be written" "$mm/epipe.err" && ! grep -q "candidate / base instructions" "$mm/epipe.err" \
  && ! grep -q "instructions / gcc-O1" "$mm/epipe.err" \
  && pass "micro measure: a report that cannot be written to stdout gives no comparison (neither family)" || fail "micro measure: broken stdout (rc=$mrc): $(tail -n 2 "$mm/epipe.err")"
# The same for a named output that cannot be written (/dev/full).
if [ -w /dev/full ]; then
  mrc=0; PATH="$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --cc "$mm/cc-good" --base-cc "$mm/cc-good" --levels O1 --out /dev/full 2> "$mm/efull.err" || mrc=$?
  [ "$mrc" -eq 1 ] && grep -q "the report could not be written" "$mm/efull.err" && ! grep -q "candidate / base instructions" "$mm/efull.err" \
    && ! grep -q "instructions / gcc-O1" "$mm/efull.err" \
    && pass "micro measure: a report that cannot be written to --out gives no comparison (neither family)" || fail "micro measure: --out /dev/full (rc=$mrc): $(tail -n 2 "$mm/efull.err")"
fi
# A writable destination that is not a regular file (/dev/null) takes
# the report: nothing to truncate, and the comparison is given.
mrc=0; PATH="$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --cc "$mm/cc-good" --base-cc "$mm/cc-good" --levels O1 --out /dev/null 2> "$mm/enull.err" || mrc=$?
[ "$mrc" -eq 0 ] && grep -q "candidate / base instructions" "$mm/enull.err" && ! grep -q "could not be written" "$mm/enull.err" \
  && pass "micro measure: --out on a writable non-regular file (/dev/null) publishes the report and the comparison" || fail "micro measure: --out /dev/null (rc=$mrc): $(tail -n 2 "$mm/enull.err")"
# A destination that is standard error's own file (`--out F 2>F`, or a
# hard link to F): refused before anything is measured (the comparisons,
# at standard error's offset, would overwrite the report), F left with
# the refusal alone.
rm -f "$mm/same.tsv" "$mm/same-link.tsv"
mrc=0; PATH="$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --cc "$mm/cc-good" --base-cc "$mm/cc-good" --levels O1 --out "$mm/same.tsv" 2> "$mm/same.tsv" || mrc=$?
src=$mrc; : > "$mm/same2.err"; ln -f "$mm/same2.err" "$mm/same-link.tsv"
mrc=0; PATH="$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --cc "$mm/cc-good" --levels O1 --out "$mm/same-link.tsv" 2> "$mm/same2.err" || mrc=$?
[ "$src" -eq 2 ] && grep -q "names the file standard error writes to" "$mm/same.tsv" && ! grep -q "instructions" "$mm/same.tsv" \
  && [ "$mrc" -eq 2 ] && grep -q "names the file standard error writes to" "$mm/same2.err" && ! grep -q "instructions" "$mm/same2.err" \
  && pass "micro measure: --out naming standard error's file (itself or a hard link) is refused before measuring, no report and no comparison" \
  || fail "micro measure: --out on standard error's file (rc=$src/$mrc): $(tail -n 2 "$mm/same.tsv")"
rm -f "$mm/counts"
# A compiler that exits, leaving a helper holding its output: the
# deadline passes, and the group, the helper with it, is killed.
mstub helper 'sleep 300 & echo $! > "$MM/helper.pid"; exit 0'
rm -f "$mm/helper.pid"
mrc=0; PATH="$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --build-timeout 2 --cc "$mm/cc-helper" --levels O1 --out "$mm/helper.tsv" fib 2> "$mm/helper.err" || mrc=$?
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: build-timeout" "$mm/helper.err" && [ -s "$mm/helper.pid" ] && gone "$(cat "$mm/helper.pid")" \
  && pass "micro measure: a helper left holding a compile's output is killed with its group at the deadline" || fail "micro measure: leftover helper (rc=$mrc)"
# A compile that succeeds, leaving a helper that has closed its output:
# the build is 'ok', and what is left of its group is killed.
mstub helperc '(exec > /dev/null 2>&1 < /dev/null; exec sleep 300) & echo $! > "$MM/helperc.pid"'
rm -f "$mm/helperc.pid"
mrun helperc --cc "$mm/cc-helperc" --levels O1 fib
[ $mrc -eq 0 ] && grep -q $'^fib\tlean-cc-O1\tok\t' "$mm/helperc.tsv" && [ -s "$mm/helperc.pid" ] && gone "$(cat "$mm/helperc.pid")" \
  && pass "micro measure: a helper a successful compile leaves behind (its output closed) is killed with the group" || fail "micro measure: helper after success (rc=$mrc): $(tail -n 2 "$mm/helperc.err")"
# A signal at the publication point (every run done, every comparison
# prepared): blocked, so the report and every comparison are published
# whole and the exit status is the run's (0), not 143.
counts '*-lean-cc-O1 900'
MICRO_TEST_SIGNAL_AT_PUBLISH=1 mrun pubsig --cc "$mm/cc-good" --base-cc "$mm/cc-good" --levels O0,O1
[ $mrc -eq 0 ] && [ "$(grep -c $'\tok\t' "$mm/pubsig.tsv")" -eq 36 ] && ! grep -q "stopped by signal" "$mm/pubsig.err" \
  && grep -q "O0: candidate / base instructions, geometric mean" "$mm/pubsig.err" && grep -q "O1: candidate / base instructions, geometric mean 0.9000: fewer;" "$mm/pubsig.err" \
  && grep -q "wall times are indicative only" "$mm/pubsig.err" \
  && [ "$(sed -n 's/^measure: \([^,:]*\).*/\1/p' "$mm/pubsig.err" | tr '\n' '|')" = \
       "lean-cc-O0 instructions / gcc-O1|lean-cc-O1 instructions / gcc-O1|gcc-O0 instructions / gcc-O1|base-O0 instructions / gcc-O1|base-O1 instructions / gcc-O1|O0|O1|wall times are indicative only (not protocol-grade)|" ] \
  && pass "micro measure: a SIGTERM at the publication point is held off: the whole report and every comparison (the five gcc-O1-relative lines, both candidate/base lines, the wall notice, in order), exit 0" || fail "micro measure: signal at publication (rc=$mrc): $(tail -n 3 "$mm/pubsig.err")"
rm -f "$mm/counts"
# perf's own nonzero exit, all else right: 'mismatch'.
MPERF_RCX=5 mrun perfrc --cc "$mm/cc-good" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: mismatch (profiled run: the workload exited 0, perf exit 5)" "$mm/perfrc.err" \
  && pass "micro measure: perf exiting nonzero, with full counts and the workload's exit 0, is 'mismatch'" || fail "micro measure: perf exit (rc=$mrc): $(tail -n 2 "$mm/perfrc.err")"
# Events named by their PMU (a hybrid host, on which the suite does not
# measure): 'no-counters', with the reason, whether the other PMU's rows
# are uncounted (a rounded 100.00 % on cpu_core may hide a gap) or
# positive.
MPERF_PMU=cpu_core mrun pmu --cc "$mm/cc-good" --base-cc "$mm/cc-good" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: no-counters (perf exit 0; the events are counted per PMU (cpu_atom, cpu_core): a hybrid host, on which the suite does not measure)" "$mm/pmu.err" \
  && grep -q $'^fib\tlean-cc-O1\tno-counters\t\t\t\t$' "$mm/pmu.tsv" && grep -q $'^fib\tbase-O1\tno-counters\t\t\t\t$' "$mm/pmu.tsv" \
  && grep -q "O1: candidate / base instructions: inconclusive (no programs measured by both); over 1 of the suite's 6 programs, not an enablement result$" "$mm/pmu.err" \
  && pass "micro measure: PMU-qualified counts (a hybrid host), the other PMU uncounted, are 'no-counters', the comparison inconclusive" || fail "micro measure: PMU names (rc=$mrc): $(tail -n 2 "$mm/pmu.err")"
MPERF_PMU=split mrun pmusplit --cc "$mm/cc-good" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: no-counters (perf exit 0; the events are counted per PMU (cpu_atom, cpu_core): a hybrid host" "$mm/pmusplit.err" \
  && grep -q $'^fib\tlean-cc-O1\tno-counters\t\t\t\t$' "$mm/pmusplit.tsv" \
  && pass "micro measure: counts on two PMUs are 'no-counters' too" || fail "micro measure: PMU split (rc=$mrc): $(tail -n 2 "$mm/pmusplit.err")"
# The GCC headlines: each build over gcc -O1, per program (2 and 4 for
# the candidate, 6 and 12 for gcc -O0), not over gcc -O0 (1/3).
[ -e "$mm/counts" ] && cp "$mm/counts" "$mm/counts.save"
counts 'fib-gcc-O1 500' 'sieve-gcc-O1 250' 'fib-gcc-O0 3000' 'sieve-gcc-O0 3000' '*-lean-cc-O1 1000'
mrun hdr --cc "$mm/cc-good" --levels O1 fib sieve
[ $mrc -eq 0 ] && grep -q "^measure: lean-cc-O1 instructions / gcc-O1, geometric mean: 2.828$" "$mm/hdr.err" \
  && grep -q "^measure: gcc-O0 instructions / gcc-O1, geometric mean: 8.485$" "$mm/hdr.err" \
  && pass "micro measure: the GCC headlines are each build's geometric mean over gcc -O1" || fail "micro measure: GCC headline (rc=$mrc): $(grep 'gcc-O1, geometric' "$mm/hdr.err" | tr '\n' ' ')"
if [ -e "$mm/counts.save" ]; then mv "$mm/counts.save" "$mm/counts"; else rm -f "$mm/counts"; fi
# The verdict needs the whole report: over all six programs at O0 and
# O1, every O0 and gcc row ok and one O1 row failed, both levels are
# inconclusive, though O0's comparison is complete in itself.
mstub failo1 'case "$out" in *fib-lean-cc-O1) echo "failo1: refused" >&2; exit 1 ;; esac'
[ -e "$mm/counts" ] && cp "$mm/counts" "$mm/counts.save"
counts '*-lean-cc-O* 900' '*-base-O* 1000'
mrun xlv --cc "$mm/cc-failo1" --base-cc "$mm/cc-good" --levels O0,O1
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: build-failed" "$mm/xlv.err" && [ "$(grep -c $'\tok\t' "$mm/xlv.tsv")" -eq 35 ] \
  && grep -q "O0: candidate / base instructions, geometric mean 0.9000: inconclusive (the report is incomplete); over the suite's 6 programs;" "$mm/xlv.err" \
  && grep -q "O1: candidate / base instructions, geometric mean 0.9000 (PARTIAL: 5 of 6 programs): inconclusive; over the suite's 6 programs;" "$mm/xlv.err" \
  && ! grep -qE ": (fewer|more|tie);" "$mm/xlv.err" \
  && pass "micro measure: one failed O1 row makes the complete O0 comparison inconclusive too (no verdict at either level)" || fail "micro measure: cross-level completeness (rc=$mrc): $(grep 'candidate / base' "$mm/xlv.err" | tr '\n' ' ')"
if [ -e "$mm/counts.save" ]; then mv "$mm/counts.save" "$mm/counts"; else rm -f "$mm/counts"; fi
# The waiter's count without its workload's (130 instructions, below the
# floor of 10^6, which every workload's run exceeds): 'no-counters', with empty
# fields, and the whole-suite comparison inconclusive.
[ -e "$mm/counts" ] && cp "$mm/counts" "$mm/counts.save"
counts '*-lean-cc-O1 130' '*-base-O1 50000000' '*-gcc-O* 50000000'
mrc=0; env -u MICRO_TEST_INSTR_FLOOR PATH="$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --timeout 30 --cc "$mm/cc-good" --base-cc "$mm/cc-good" --levels O1 --out "$mm/floor.tsv" 2> "$mm/floor.err" || mrc=$?
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: no-counters (130 instructions, below the floor of 1000000: the workload's own counts are missing" "$mm/floor.err" \
  && [ "$(grep -c $'\tlean-cc-O1\tno-counters\t\t\t\t$' "$mm/floor.tsv")" -eq 6 ] && [ "$(grep -c $'\tbase-O1\tok\t50000000\t' "$mm/floor.tsv")" -eq 6 ] \
  && grep -q "O1: candidate / base instructions: inconclusive (no programs measured by both); over the suite's 6 programs$" "$mm/floor.err" \
  && pass "micro measure: a count below the instruction floor (the waiter's alone) is 'no-counters', the whole-suite comparison inconclusive" || fail "micro measure: instruction floor (rc=$mrc): $(grep 'fib lean-cc-O1\|candidate / base' "$mm/floor.err" | tr '\n' ' ')"
if [ -e "$mm/counts.save" ]; then mv "$mm/counts.save" "$mm/counts"; else rm -f "$mm/counts"; fi
# size giving its report but exiting nonzero: 'no-size'.
MSIZE_RC=1 mrun sizerc --cc "$mm/cc-good" --levels O1 fib
[ $mrc -eq 1 ] && grep -q $'^fib\tlean-cc-O1\tno-size\t\t\t\t$' "$mm/sizerc.tsv" \
  && pass "micro measure: a size that reports and exits nonzero is 'no-size'" || fail "micro measure: size exit (rc=$mrc): $(tail -n 2 "$mm/sizerc.err")"
# Output of the reference's length, other bytes, exit 0, in an unprofiled
# run (the output check, the warm-up).
for k in 1 3; do
  rm -f "$mm/exec.log"
  MPHASE_K=$k MPHASE_MODE=swap mrun "swap$k" --cc "$mm/cc-phase" --levels O1 fib
  [ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: mismatch (other output)" "$mm/swap$k.err" && [ "$(tail -n 1 "$mm/exec.log")" = $k ] \
    && pass "micro measure: other bytes of the reference's length at execution $k are 'mismatch'" || fail "micro measure: same-length output at $k (rc=$mrc): $(tail -n 2 "$mm/swap$k.err")"
done
rm -f "$mm/exec.log"
# The same for SIGTERM (a CI cancellation, an outer timeout).
rm -f "$mm/hang.pid"
MPHASE_K=1 MPHASE_MODE=hang PATH="$mm/bin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --timeout 60 --cc "$mm/cc-phase" --levels O1 --out "$mm/term.tsv" fib 2> "$mm/term.err" &
ipid=$!
for _ in $(seq 100); do [ -s "$mm/hang.pid" ] && break; sleep 0.1; done
kill -TERM "$ipid" 2> /dev/null; mrc=0; wait "$ipid" || mrc=$?
[ $mrc -eq 143 ] && [ -s "$mm/hang.pid" ] && gone "$(cat "$mm/hang.pid")" && [ ! -e "$mm/term.tsv" ] \
  && pass "micro measure: a terminated measurement (SIGTERM) kills the running program, exits 143 and writes no report" || fail "micro measure: SIGTERM (rc=$mrc)"
# perf itself failing (the events refused) is 'no-counters' with its
# diagnostic, not the workload's mismatch; a count not of the whole run
# is refused.
MPERF_FAIL=1 mrun pfail --cc "$mm/cc-good" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: no-counters (perf exit 255: Error: access to performance monitoring" "$mm/pfail.err" \
  && pass "micro measure: perf refusing the events is 'no-counters', with perf's diagnostic" || fail "micro measure: perf failure (rc=$mrc): $(tail -n 2 "$mm/pfail.err")"
# perf that cannot be started (its interpreter missing) is 'no-counters'
# too, the workload having passed its own check.
mkdir -p "$mm/badperf"; printf '#!/nonexistent/interpreter\n' > "$mm/badperf/perf"; chmod +x "$mm/badperf/perf"
mrc=0; PATH="$mm/badperf:$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --cc "$mm/cc-good" --levels O1 --out "$mm/noperf.tsv" fib 2> "$mm/noperf.err" || mrc=$?
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: no-counters (cannot run .*/badperf/perf" "$mm/noperf.err" && ! grep -q "launch-failed" "$mm/noperf.err" \
  && pass "micro measure: a perf that cannot be started is 'no-counters'" || fail "micro measure: perf not startable (rc=$mrc): $(tail -n 2 "$mm/noperf.err")"
# The same perf found through an empty PATH entry (the current
# directory): taken by its absolute path, not looked up on PATH again
# (which would pass over it for the stub after it).
mrc=0; (cd "$mm/badperf" && PATH=":$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --cc "$mm/cc-good" --levels O1 --out "$mm/noperf2.tsv" fib 2> "$mm/noperf2.err") || mrc=$?
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: no-counters (cannot run $mm/badperf/perf" "$mm/noperf2.err" \
  && pass "micro measure: a perf found through an empty PATH entry is run by its absolute path" || fail "micro measure: empty PATH entry (rc=$mrc): $(grep 'fib lean-cc-O1' "$mm/noperf2.err")"
# A PATH entry with `..` after a symlink: the tool is run by the path it
# was found by, not one with the `..` collapsed (which names $mm/bin2,
# where there is none).
mkdir -p "$mm/phys/a/b" "$mm/phys/a/bin2"; ln -sfn "$mm/phys/a/b" "$mm/sl"
cp "$mm/badperf/perf" "$mm/phys/a/bin2/perf"
mrc=0; PATH="$mm/sl/../bin2:$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --cc "$mm/cc-good" --levels O1 --out "$mm/noperf3.tsv" fib 2> "$mm/noperf3.err" || mrc=$?
[ $mrc -eq 1 ] && grep -qF "fib lean-cc-O1: no-counters (cannot run $mm/sl/../bin2/perf" "$mm/noperf3.err" \
  && pass "micro measure: a tool found through a symlink and '..' is run by the path it was found by" || fail "micro measure: symlinked PATH entry (rc=$mrc): $(grep 'fib lean-cc-O1' "$mm/noperf3.err")"
# measure.sh runs the measure.py beside it physically: through a symlink
# and `..`, not the logical directory's (a decoy that exits 3).
mkdir -p "$mm/phys/a/micro2" "$mm/micro2"; cp "$root/bench/micro/measure.sh" "$root/bench/micro/measure.py" "$mm/phys/a/micro2/"
printf 'import sys\nsys.exit(3)\n' > "$mm/micro2/measure.py"
mrc=0; "$mm/sl/../micro2/measure.sh" --levels bogus > /dev/null 2> "$mm/phys.err" || mrc=$?
[ $mrc -eq 2 ] && grep -q -- "--levels is a list of distinct levels" "$mm/phys.err" \
  && pass "micro measure: measure.sh runs the measure.py of its physical directory" || fail "micro measure: measure.sh's directory (rc=$mrc): $(tail -n 1 "$mm/phys.err")"
# A symlink to measure.sh itself (from a directory with a decoy
# measure.py): the measure.py beside the script it names runs.
ln -sfn "$mm/phys/a/micro2/measure.sh" "$mm/micro2/vcc-micro"
mrc=0; "$mm/micro2/vcc-micro" --levels bogus > /dev/null 2> "$mm/phys2.err" || mrc=$?
[ $mrc -eq 2 ] && grep -q -- "--levels is a list of distinct levels" "$mm/phys2.err" \
  && pass "micro measure: a symlink to measure.sh runs the measure.py beside the script" || fail "micro measure: symlink to measure.sh (rc=$mrc): $(tail -n 1 "$mm/phys2.err")"
# A workload killed by a signal after printing the reference, under a
# perf that exits 0 for it, is a mismatch: its own wait status decides.
MPHASE_K=2 MPHASE_MODE=sig MPERF_RC0=1 mrun sig --cc "$mm/cc-phase" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: mismatch (profiled run: killed by signal 15)" "$mm/sig.err" \
  && pass "micro measure: a profiled workload killed by a signal is 'mismatch' though perf exits 0" || fail "micro measure: signal under perf (rc=$mrc): $(tail -n 2 "$mm/sig.err")"
# The wrapper tells an executable it could not start ('launch-failed')
# from a workload that ran and exited 127 ('mismatch').
MPERF_EXECFAIL=1 mrun execfail --cc "$mm/cc-good" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: launch-failed (profiled run: the executable could not be started)" "$mm/execfail.err" \
  && pass "micro measure: a profiled executable that cannot be started is 'launch-failed'" || fail "micro measure: profiled exec failure (rc=$mrc): $(tail -n 2 "$mm/execfail.err")"
MPHASE_K=2 MPHASE_MODE=rc MPHASE_RC=127 mrun exit127 --cc "$mm/cc-phase" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: mismatch (profiled run: exit 127)" "$mm/exit127.err" \
  && pass "micro measure: a profiled workload that exits 127 is 'mismatch', not a launch failure" || fail "micro measure: exit 127 (rc=$mrc): $(tail -n 2 "$mm/exit127.err")"
# The same three failures with counts below the production instruction
# floor (10^6): each keeps its own status; the floor judges only a run
# that passed every other check.
MICRO_TEST_INSTR_FLOOR=1000000 MPHASE_K=2 MPHASE_MODE=sig MPERF_RC0=1 mrun sigf --cc "$mm/cc-phase" --levels O1 fib
s1=$mrc; grep -q "fib lean-cc-O1: mismatch (profiled run: killed by signal 15)" "$mm/sigf.err"; g1=$?
MICRO_TEST_INSTR_FLOOR=1000000 MPERF_EXECFAIL=1 mrun execff --cc "$mm/cc-good" --levels O1 fib
s2=$mrc; grep -q "fib lean-cc-O1: launch-failed (profiled run: the executable could not be started)" "$mm/execff.err"; g2=$?
MICRO_TEST_INSTR_FLOOR=1000000 MPHASE_K=2 MPHASE_MODE=rc mrun rcf --cc "$mm/cc-phase" --levels O1 fib
s3=$mrc; grep -q "fib lean-cc-O1: mismatch (profiled run: exit 3)" "$mm/rcf.err"; g3=$?
[ "$s1 $g1 $s2 $g2 $s3 $g3" = "1 0 1 0 1 0" ] \
  && pass "micro measure: below the instruction floor, a signal, an exec failure and an exit 3 keep their own statuses" || fail "micro measure: failures below the floor ($s1 $g1 $s2 $g2 $s3 $g3)"
# Below the floor too, with the workload's exit 0 recorded: perf's own
# exit 5, and output of the right length but other bytes, are each
# 'mismatch', with empty fields.
MICRO_TEST_INSTR_FLOOR=1000000 MPERF_RCX=5 mrun perfrcf --cc "$mm/cc-good" --levels O1 fib
s1=$mrc; grep -q "fib lean-cc-O1: mismatch (profiled run: the workload exited 0, perf exit 5)" "$mm/perfrcf.err" && grep -q $'^fib\tlean-cc-O1\tmismatch\t\t\t\t$' "$mm/perfrcf.tsv"; g1=$?
MICRO_TEST_INSTR_FLOOR=1000000 MPHASE_K=2 MPHASE_MODE=swap mrun swapf --cc "$mm/cc-phase" --levels O1 fib
s2=$mrc; grep -q "fib lean-cc-O1: mismatch (profiled run: other output)" "$mm/swapf.err" && grep -q $'^fib\tlean-cc-O1\tmismatch\t\t\t\t$' "$mm/swapf.tsv"; g2=$?
[ "$s1 $g1 $s2 $g2" = "1 0 1 0" ] \
  && pass "micro measure: below the instruction floor, perf's nonzero exit and other output are 'mismatch', with empty fields" || fail "micro measure: perf exit and output below the floor ($s1 $g1 $s2 $g2)"
# A wrapper that cannot create the workload's process (fork failing
# under a process limit of 1), with positive counts: 'launch-failed',
# not 'mismatch'. Skipped as root, whom the limit does not bind.
if [ "$(id -u)" -ne 0 ]; then
  MPERF_NPROC=1 mrun spawnf --cc "$mm/cc-good" --levels O1 fib
  [ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: launch-failed (profiled run: the wrapper could not create the workload's process)" "$mm/spawnf.err" \
    && grep -q $'^fib\tlean-cc-O1\tlaunch-failed\t\t\t\t$' "$mm/spawnf.tsv" \
    && pass "micro measure: a wrapper that cannot fork the workload is 'launch-failed'" || fail "micro measure: spawn failure (rc=$mrc): $(tail -n 2 "$mm/spawnf.err")"
fi
# A profiled run that leaves no wait status (the workload run without
# the wrapper), with exact output, full counts and perf's exit 0: not
# 'ok', 'mismatch', its fields empty.
MPERF_NOSTATUS=1 mrun nost --cc "$mm/cc-good" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: mismatch (profiled run: no wait status recorded (perf exit 0))" "$mm/nost.err" \
  && grep -q $'^fib\tlean-cc-O1\tmismatch\t\t\t\t$' "$mm/nost.tsv" \
  && pass "micro measure: a profiled run with no recorded wait status is 'mismatch', with empty fields" || fail "micro measure: no wait status (rc=$mrc): $(tail -n 2 "$mm/nost.err")"
# A truncated record (`0` without its newline), all else right (exact
# output, full counts, perf's exit 0): no status, not exit 0.
MPERF_TRUNC=1 mrun trunc --cc "$mm/cc-good" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: mismatch (profiled run: no wait status recorded (perf exit 0))" "$mm/trunc.err" \
  && grep -q $'^fib\tlean-cc-O1\tmismatch\t\t\t\t$' "$mm/trunc.tsv" \
  && pass "micro measure: a truncated wait-status record (no newline) is no status: 'mismatch', with empty fields" || fail "micro measure: truncated status (rc=$mrc): $(tail -n 2 "$mm/trunc.err")"
# Under an inherited SIGCHLD of SIG_IGN (the kernel would reap children
# unasked, and their statuses read as 0), a timed run's exit 3 is still
# seen.
rm -f "$mm/exec.log"
mrc=0; MPHASE_K=4 MPHASE_MODE=rc PATH="$mm/bin:$mm/gccbin:$PATH" python3 -c 'import os, signal, sys; signal.signal(signal.SIGCHLD, signal.SIG_IGN); os.execvp(sys.argv[1], sys.argv[1:])' \
  "$root/bench/micro/measure.sh" --reps 1 --cc "$mm/cc-phase" --levels O1 --out "$mm/chld.tsv" fib 2> "$mm/chld.err" || mrc=$?
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: mismatch (exit 3)" "$mm/chld.err" && [ "$(tail -n 1 "$mm/exec.log")" = 4 ] \
  && pass "micro measure: an inherited SIGCHLD of SIG_IGN does not hide a failed run" || fail "micro measure: SIGCHLD ignored (rc=$mrc): $(tail -n 2 "$mm/chld.err")"
rm -f "$mm/exec.log"
# One deadline for output and exit: a program that closes its output in
# time and exits after the deadline is 'timeout'.
MPHASE_K=1 MPHASE_MODE=closesleep mrun closesleep --cc "$mm/cc-phase" --levels O1 --timeout 2 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: timeout" "$mm/closesleep.err" \
  && pass "micro measure: a program exiting after the deadline, its output closed before, is 'timeout'" || fail "micro measure: late exit (rc=$mrc): $(tail -n 2 "$mm/closesleep.err")"
# Output of the reference's length but other bytes, in the profiled run
# only, with full counts and exit 0.
rm -f "$mm/exec.log"
MPHASE_K=2 MPHASE_MODE=swap mrun swap --cc "$mm/cc-phase" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: mismatch (profiled run: other output)" "$mm/swap.err" && [ "$(tail -n 1 "$mm/exec.log")" = 2 ] \
  && pass "micro measure: a profiled run printing other bytes of the same length is 'mismatch'" || fail "micro measure: same-length output (rc=$mrc): $(tail -n 2 "$mm/swap.err")"
rm -f "$mm/exec.log"
# A successful size with no report is 'no-size', not zero bytes.
MSIZE_EMPTY=1 mrun nosize --cc "$mm/cc-good" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: no-size" "$mm/nosize.err" \
  && pass "micro measure: a size that succeeds with no report is 'no-size'" || fail "micro measure: empty size report (rc=$mrc)"
MSIZE_NOTEXT=1 mrun notext --cc "$mm/cc-good" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: no-size (no .text row" "$mm/notext.err" \
  && pass "micro measure: a size report without a .text row is 'no-size'" || fail "micro measure: no .text row (rc=$mrc)"
rm -f "$mm"/size-*.pid
mrc=0; MSIZE_HANG=1 PATH="$mm/bin:$mm/gccbin:$PATH" "$root/bench/micro/measure.sh" --reps 1 --timeout 3 --cc "$mm/cc-good" --levels O1 --out "$mm/sizehang.tsv" fib 2> "$mm/sizehang.err" || mrc=$?
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: no-size" "$mm/sizehang.err" && [ -s "$mm/size-fib-lean-cc-O1.pid" ] && gone "$(cat "$mm/size-fib-lean-cc-O1.pid")" \
  && pass "micro measure: a size that does not finish is 'no-size', and killed" || fail "micro measure: size hang (rc=$mrc)"
# A program that prints without end is cut off at the reference's length.
MPHASE_K=1 MPHASE_MODE=flood mrun flood --cc "$mm/cc-phase" --levels O1 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: mismatch (more than [0-9]* bytes of output)" "$mm/flood.err" \
  && pass "micro measure: a program printing without end is a mismatch at once, its output bounded" || fail "micro measure: flood (rc=$mrc): $(tail -n 2 "$mm/flood.err")"
# The wall time is the median of the timed runs: with --reps 5 the timed
# executions (4 … 8) take 6 s, 0.6 s, 0.05 s, 4 s and 0.1 s, so the
# median (0.6 s, execution 5) is neither the first, the middle execution
# (0.05 s), the last nor the minimum; the accepted range, 0.55 s to 4 s,
# leaves 3.4 s for the host's scheduling (the exact median, and the mean
# excluded, are the controlled-clock test's).
rm -f "$mm/exec.log"
MSIZE_REAL=1 MPHASE_SLEEP="4:6 5:0.6 6:0.05 7:4 8:0.1" mrun reps --cc "$mm/cc-phase" --levels O1 --reps 5 fib
w=$(awk -F'\t' '$2 == "lean-cc-O1" { print $6 }' "$mm/reps.tsv")
[ "$(grep -c $'\tlean-cc-O1\tok\t' "$mm/reps.tsv")" -eq 1 ] && [ "$(tail -n 1 "$mm/exec.log")" = 8 ] && [ "${w:-0}" -ge 550000000 ] && [ "$w" -lt 4000000000 ] \
  && pass "micro measure: the wall time is the median of the --reps timed runs" || fail "micro measure: median of 5 (wall $w ns, log $(tr '\n' ' ' < "$mm/exec.log"))"
# The median of the timed runs, under a controlled clock (measure.py's
# `wall`, its runs stubbed): five durations in two orders, whose median
# is at the third and then the first position (not the second either
# time), and two even samples, whose mean is rounded down (300000001.5
# to 300000001, 2.5 to 2).
mrc=0; python3 -I -c '
import sys, time
sys.dont_write_bytecode = True
sys.path.insert(0, sys.argv[1])
import measure
measure.run_checked = lambda *a, **k: None
def wall(ds):
    ts = iter([t for d in ds for t in (1000, 1000 + d)])
    time.monotonic_ns = lambda: next(ts)
    return measure.wall("exe", b"", len(ds), 1)
# Asymmetric samples (their means 7.6 and 28.25 are not their medians
# 5 and 6), the median at other positions in the unsorted order.
got = [wall(d) for d in ([1, 9, 5, 20, 3], [5, 1, 20, 3, 9], [100000001, 500000002], [4, 1], [100, 2, 1, 10])]
sys.exit(0 if got == [5, 5, 300000001, 2, 6] else f"{got}")' "$root/bench/micro" 2> "$mm/wallclk.err" || mrc=$?
[ $mrc -eq 0 ] && pass "micro measure: the wall time is the sorted median of the timed runs, an even sample's mean rounded down" || fail "micro measure: controlled-clock median: $(cat "$mm/wallclk.err")"
# An even number of timed runs: the mean of the middle two (0.1 s and
# 0.5 s give 0.3 s, not the lower one), a whole number of nanoseconds;
# the upper bound, 1.5 s, leaves the host's scheduling room (the exact
# mean and its rounding are the controlled-clock test's).
rm -f "$mm/exec.log"
MSIZE_REAL=1 MPHASE_SLEEP="4:0.1 5:0.5" mrun reps2 --cc "$mm/cc-phase" --levels O1 --reps 2 fib
w=$(awk -F'\t' '$2 == "lean-cc-O1" { print $6 }' "$mm/reps2.tsv")
[ "$(grep -c $'\tlean-cc-O1\tok\t' "$mm/reps2.tsv")" -eq 1 ] && [ "${w:-0}" -ge 300000000 ] && [ "$w" -lt 1500000000 ] && [[ $w =~ ^[0-9]+$ ]] \
  && pass "micro measure: the median of two timed runs is their mean, a whole number of nanoseconds" || fail "micro measure: median of 2 (wall $w ns)"
# The wall-time headline is the geometric mean of the per-program median
# ratios: candidate 0.4 s and 1.6 s against base 0.2 s and 0.4 s give
# ratios near 2 and 4. The headline must equal the geometric mean of the
# ratios of the report's own medians (to its 3 decimals), and not their
# ratio of sums (near 3.33 against 2.83; the two agree to 3 decimals only
# if scheduling makes the two programs' ratios nearly equal).
rm -f "$mm/exec.log"
MSIZE_REAL=1 MPHASE_SLEEPB="fib-lean-cc-O1:4:0.4 sieve-lean-cc-O1:4:1.6 fib-base-O1:4:0.2 sieve-base-O1:4:0.4" \
  mrun wallg --cc "$mm/cc-phase" --base-cc "$mm/cc-phase" --levels O1 fib sieve
wg=$(sed -n 's/.*O1: candidate \/ base instructions.*wall time, geometric mean of the per-program median ratios, \([0-9.]*\) (indicative.*/\1/p' "$mm/wallg.err")
[ $mrc -eq 0 ] && [ -n "$wg" ] && python3 -I -c '
import math, sys
w = {(r[0], r[1]): int(r[5]) for r in (l.rstrip("\n").split("\t") for l in open(sys.argv[2]).readlines()[1:]) if r[2] == "ok"}
rs = [w[(p, "lean-cc-O1")] / w[(p, "base-O1")] for p in ("fib", "sieve")]
g = math.exp(sum(map(math.log, rs)) / 2)
s = sum(w[(p, "lean-cc-O1")] for p in ("fib", "sieve")) / sum(w[(p, "base-O1")] for p in ("fib", "sieve"))
sys.exit(0 if sys.argv[1] == f"{g:.3f}" != f"{s:.3f}" else 1)' "$wg" "$mm/wallg.tsv" \
  && pass "micro measure: the wall-time headline is the geometric mean of the per-program median ratios ($wg)" || fail "micro measure: wall headline (rc=$mrc, $wg)"
rm -f "$mm/exec.log"
MPHASE_K=5 MPHASE_MODE=rc mrun reps5 --cc "$mm/cc-phase" --levels O1 --reps 3 fib
[ $mrc -eq 1 ] && grep -q "fib lean-cc-O1: mismatch (exit 3)" "$mm/reps5.err" && [ "$(tail -n 1 "$mm/exec.log")" = 5 ] \
  && pass "micro measure: a failure in the second timed run is 'mismatch'" || fail "micro measure: failure in timed run 2 (rc=$mrc)"
rm -f "$mm/exec.log"
# The default levels: O0 and O1.
mrun deflv --cc "$mm/cc-good" fib
[ $mrc -eq 0 ] && [ "$(sed 1d "$mm/deflv.tsv" | cut -f2 | tr '\n' ' ')" = "lean-cc-O0 lean-cc-O1 gcc-O0 gcc-O1 " ] \
  && pass "micro measure: without --levels, lean-cc is measured at O0 and O1" || fail "micro measure: default levels (rc=$mrc)"
# The default programs: the whole suite, and the verdict says so.
mrun defprog --cc "$mm/cc-good" --base-cc "$mm/cc-good" --levels O1
exp=""; for p in fib sieve matmul collatz interp isort; do for b in lean-cc-O1 gcc-O0 gcc-O1 base-O1; do exp="$exp$p:$b:ok "; done; done
[ $mrc -eq 0 ] && [ "$(sed 1d "$mm/defprog.tsv" | cut -f1-3 | tr '\t\n' ': ')" = "$exp" ] \
  && grep -q "O1: candidate / base instructions, geometric mean 1.0000: tie; over the suite's 6 programs;" "$mm/defprog.err" \
  && grep -q "over 2 of the suite's 6 programs, not an enablement result" "$mm/fewer.err" \
  && pass "micro measure: without programs, the whole suite is measured, and a verdict names its scope" || fail "micro measure: default programs (rc=$mrc): $(tail -n 3 "$mm/defprog.err")"
# All six named explicitly is the whole suite as well.
mrun allnamed --cc "$mm/cc-good" --base-cc "$mm/cc-good" --levels O1 isort interp collatz matmul sieve fib
[ $mrc -eq 0 ] && grep -q "O1: candidate / base instructions, geometric mean 1.0000: tie; over the suite's 6 programs;" "$mm/allnamed.err" \
  && pass "micro measure: all six programs named are the whole suite (a verdict)" || fail "micro measure: all named (rc=$mrc): $(tail -n 3 "$mm/allnamed.err")"
mrc=0; "$root/bench/micro/measure.sh" --levels O1,O1 fib > /dev/null 2> "$mm/duplv.err" || mrc=$?
[ $mrc -eq 2 ] && grep -q "a list of distinct levels" "$mm/duplv.err" && pass "micro measure: a level named twice is refused" || fail "micro measure: duplicate level (rc=$mrc)"
mrc=0; "$root/bench/micro/measure.sh" fib fib > /dev/null 2> "$mm/dup.err" || mrc=$?
[ $mrc -eq 2 ] && grep -q "a program is named twice" "$mm/dup.err" && pass "micro measure: a program named twice is refused" || fail "micro measure: duplicate (rc=$mrc)"
mrc=0; (cd "$root" && CDPATH=. bench/micro/measure.sh --help > /dev/null 2>&1) || mrc=$?
[ $mrc -eq 0 ] && pass "micro measure: the wrapper runs with CDPATH set" || fail "micro measure: CDPATH (rc=$mrc)"

# --- bench/run-all.sh, in a git checkout of its own beside a stub run.sh
#     and compare.py, with stub compilers, lake and systemd-run on PATH.
ra="$t/run-all"; rm -rf "$ra"; mkdir -p "$ra/repo/bench" "$ra/bin" "$ra/out" "$ra/cache"
cp "$root/bench/run-all.sh" "$ra/repo/bench/"
# run.sh: logs its arguments; writes --out as a run of the checkout would
# (its commit, clean, the host note); RA_FAIL names a configuration to exit
# RA_RC, recording RA_MSG as a failure; its input fingerprints are run.py's,
# or RA_INPUTS. It logs any BENCH_MANIFEST it is given.
cat > "$ra/repo/bench/run.sh" <<'SH'
#!/usr/bin/env bash
out=; tag=; note=; all="$*"
while [ $# -gt 0 ]; do case $1 in --out) out=$2; shift ;; --tag) tag=$2; shift ;; --host-note) note=$2; shift ;; esac; shift; done
printf '%s\n' "$tag $all" >> "$RA_LOG"
[ -z "${BENCH_MANIFEST+x}" ] || echo "manifest $BENCH_MANIFEST" >> "$RA_LOG"
name=${tag#run-all-}; rc=0; fail=
case " $RA_FAIL " in *" $name "*) rc=${RA_RC:-1}; fail=${RA_MSG:-compile failed (1): x} ;; esac
python3 -I -c 'import json, os, subprocess, sys
out, note, fail, repo = sys.argv[1:]
sys.path.insert(0, repo + "/bench")
import run
head = subprocess.run(["git", "-C", repo, "rev-parse", "HEAD"], capture_output=True, text=True).stdout.strip()
inputs = json.loads(os.environ["RA_INPUTS"]) if os.environ.get("RA_INPUTS") else run.input_fingerprints()
json.dump({"x": 1, "source": {"commit": head, "clean": True, "run": None}, "host": {"note": note},
           "protocol": {"inputs": inputs}, "failures": {"w": fail} if fail else {}}, open(out, "w"))' "$out" "$note" "$fail" "$(dirname "$0")/.."
exit $rc
SH
# compare.py: the pins, and a report (no verdict with --targets, exit 2).
cat > "$ra/repo/bench/compare.py" <<'PY'
import sys
PINNED_GCC = "gcc-pin 1"
PINNED_CLANG = "clang-pin 2"
if __name__ == "__main__":
    print("compare " + " ".join(sys.argv[1:]))
    if "--targets" in sys.argv:
        print("targets: NO VERDICT")
        sys.exit(2)
PY
# run.py: the variables run.py removes from the compilers' environment, and
# the checkout's input fingerprints.
cat > "$ra/repo/bench/run.py" <<'PY'
UNSET_ENV = ["CCC_OVERRIDE_OPTIONS", "CL", "_CL_"]
def input_fingerprints():
    return {"repo": {"bench/run.sh": "f"}}
PY
printf '#!/bin/sh\necho "${RA_GCC:-gcc-pin 1}"\n' > "$ra/bin/gcc14-gcc"
# clang-20: CCC_OVERRIDE_OPTIONS (exported by ra_run) changes its banner, as
# it could a real one's; run.py removes it, so the probe must too.
printf '#!/bin/sh\n[ "$1" = --no-default-config ] && echo "${CCC_OVERRIDE_OPTIONS:+override }${RA_CLANG:-clang-pin 2}"\n' > "$ra/bin/clang-20"
printf '#!/bin/sh\necho "lake $*" >> "$RA_LOG"\n' > "$ra/bin/lake"
# systemd-run: records the cap, then runs the command after the options.
cat > "$ra/bin/systemd-run" <<'SH'
#!/usr/bin/env bash
echo "cap $*" >> "$RA_LOG"
while [ $# -gt 0 ]; do case $1 in --user|--scope|-q) shift ;; -p) shift 2 ;; *) break ;; esac; done
exec "$@"
SH
chmod +x "$ra/repo/bench/run.sh" "$ra/repo/bench/run-all.sh" "$ra/bin/"*
ra_git() { git -C "$ra/repo" -c user.name=t -c user.email=t@t "$@"; }
ra_git init -q && ra_git add -A && ra_git commit -qm fixture
ra_run() { # RA_FAIL RA_RC ARGS...: run-all.sh's exit status; its log in $ra/log
  local f=$1 r=$2; shift 2
  : > "$ra/log"
  local rc=0
  PATH="$ra/bin:$PATH" BENCH_CACHE="$ra/cache" RA_LOG="$ra/log" RA_FAIL="$f" RA_RC="$r" \
    CCC_OVERRIDE_OPTIONS=x BENCH_MANIFEST="$ra/elsewhere" "$ra/repo/bench/run-all.sh" "$@" > "$ra/stdout" 2> "$ra/stderr" || rc=$?
  return $rc
}
ra_snap() { (cd "$ra/out" && find . -type f | LC_ALL=C sort | xargs sha256sum); }
want_cmds='run-all-gcc-O0 --cc gcc14-gcc -O0
run-all-gcc-O1 --cc gcc14-gcc -O1
run-all-gcc-O2 --cc gcc14-gcc -O2
run-all-gcc-O3 --cc gcc14-gcc -O3
run-all-clang-O0 --cc clang-20 --no-default-config -O0
run-all-clang-O1 --cc clang-20 --no-default-config -O1
run-all-clang-O2 --cc clang-20 --no-default-config -O2
run-all-clang-O3 --cc clang-20 --no-default-config -O3
run-all-lean-cc-O1 --cc lean-cc -O1
run-all-gcc-Os-size --cc gcc14-gcc -Os --size-only'
echo stale > "$ra/out/zz-gcc-O1.json"; echo stale > "$ra/out/old.txt"; echo keep > "$ra/out/codegen-baseline.tsv"
rc=0; ra_run "" 0 --out "$ra/out" --cpu 5 || rc=$?
got_cmds=$(grep "^run-all-" "$ra/log" | sed 's/ --cpu 5 --host-note the shared development host, not the pinned machine (bench\/run-all.sh) --tag run-all-[a-zA-Z0-9-]* --out .*$//')
n_note=$(grep "^run-all-" "$ra/log" | grep -c -- " --cpu 5 --host-note the shared development host, not the pinned machine (bench/run-all.sh) --tag run-all-" || true)
[ $rc -eq 0 ] && [ "$got_cmds" = "$want_cmds" ] && [ "$n_note" -eq 10 ] \
  && [ "$(ls "$ra/out" | grep -c '\.json$')" -eq 10 ] && [ "$(ls "$ra/out" | grep -c '\.txt$')" -eq 3 ] \
  && [ ! -e "$ra/out/zz-gcc-O1.json" ] && [ ! -e "$ra/out/old.txt" ] && grep -q keep "$ra/out/codegen-baseline.tsv" \
  && grep -q "^lake build lean-cc$" "$ra/log" && ! grep -q "^manifest " "$ra/log" \
  && [ "$(grep -c "^cap --user --scope -q -p MemoryMax=32G -p MemorySwapMax=0 " "$ra/log")" -eq 11 ] \
  && grep -q "lean-cc-O1.json --targets" "$ra/out/lean-cc-O1-vs-gcc-O1.txt" \
  && [ -z "$(ls -A "$ra/out" | grep '^\.')" ] \
  && pass "run-all.sh: lean-cc built, the ten configurations in order each capped and pinned with the host note and no BENCH_MANIFEST, the Clang probed without CCC_OVERRIDE_OPTIONS, three reports; the set replaces every .json and .txt (a stale one included), other files kept" \
  || fail "run-all.sh: full run (rc=$rc): $(tail -n 3 "$ra/stderr")"
rc=0; ra_run "lean-cc-O1" 1 --out "$ra/out" || rc=$?
[ $rc -eq 0 ] && grep -q '"compile failed (1): x"' "$ra/out/lean-cc-O1.json" \
  && pass "run-all.sh: lean-cc's exit 1 with compile refusals recorded is accepted" \
  || fail "run-all.sh: lean-cc exit 1 (rc=$rc): $(tail -n 2 "$ra/stderr")"
for f in "$ra/out/"*.json; do echo stale > "$f"; done
before=$(ra_snap)
ok=1; why=
ra_fail() { # DESCRIPTION EXPECTED-DIAGNOSTIC ENV... -- RA_FAIL RA_RC: a refused run that changes nothing
  local d=$1 msg=$2; shift 2
  local envs=(); while [ "$1" != -- ]; do envs+=("$1"); shift; done; shift
  local rc=0
  : > "$ra/log"
  env "${envs[@]}" PATH="$ra/bin:$PATH" BENCH_CACHE="$ra/cache" RA_LOG="$ra/log" RA_FAIL="$1" RA_RC="$2" \
    "$ra/repo/bench/run-all.sh" --out "$ra/out" > "$ra/stdout" 2> "$ra/stderr" || rc=$?
  if [ $rc -ne 1 ] || ! grep -q -- "$msg" "$ra/stderr" || [ "$(ra_snap)" != "$before" ] \
     || [ -n "$(ls -A "$ra/out" | grep '^\.')" ]; then ok=0; why="$why; $d (rc=$rc: $(tail -n 1 "$ra/stderr"))"; fi
}
ra_fail "a failed baseline" "gcc-O2 failed (exit 1); .* is unchanged" -- gcc-O2 1
ra_fail "lean-cc above exit 1" "lean-cc-O1 failed (exit 2)" -- lean-cc-O1 2
ra_fail "lean-cc's failed output check" "failures other than compile refusals" RA_MSG="WRONG OUTPUT" -- lean-cc-O1 1
ra_fail "another GCC" "gcc14-gcc is not the pinned" RA_GCC="gcc-pin 9" -- "" 0
ra_fail "another Clang" "clang-20 is not the pinned" RA_CLANG="clang-pin 9" -- "" 0
ra_fail "inputs other than the checkout's" "input fingerprints are not the checkout's" RA_INPUTS='{"repo": {"bench/run.sh": "g"}}' -- "" 0
echo dirty >> "$ra/repo/bench/run.sh"
ra_fail "a checkout with local changes" "the checkout has local changes" -- "" 0
ra_git checkout -q -- bench/run.sh
[ $ok -eq 1 ] && pass "run-all.sh: a failed baseline, lean-cc above exit 1 or with a failed check, another GCC or Clang, inputs other than the checkout's, or local changes change nothing (every file's bytes) and leave no scratch" \
  || fail "run-all.sh: refused runs:$why"
ok=1
for args in "--cpu x" "--cpu" "--out" "--bogus"; do
  rc=0; ra_run "" 0 $args || rc=$?
  { [ $rc -eq 2 ] && [ ! -s "$ra/log" ]; } || ok=0
done
[ $ok -eq 1 ] && pass "run-all.sh: a bad --cpu or --out, or an unknown argument, is refused before anything runs" \
  || fail "run-all.sh: bad arguments"
rc=0; (cd "$ra/repo" && CDPATH=. bash bench/run-all.sh --help > "$ra/help" 2>&1) || rc=$?
[ $rc -eq 0 ] && grep -q "Measures the whole results set" "$ra/help" \
  && pass "run-all.sh --help by its relative path, with CDPATH set" || fail "run-all.sh --help with CDPATH (rc=$rc)"

# --- The library workloads' table, the classics timed as they are, and
#     the results files' source: each line of
#     tests/bench_workloads_test.py's output is one result.
mkdir -p "$t/pinned"
pt_rc=0; pt_out=$(py "$root/tests/bench_workloads_test.py" "$t/pinned" 2>&1) || pt_rc=$?
pt_n=0
while IFS= read -r l; do
  case $l in
    "PASS: "*) pass "${l#PASS: }"; pt_n=$((pt_n+1)) ;;
    "FAIL: "*) fail "${l#FAIL: }"; pt_n=$((pt_n+1)) ;;
  esac
done <<< "$pt_out"
[ "$pt_rc" -eq 0 ] && [ "$pt_n" -eq 13 ] && pass "tests/bench_workloads_test.py ran all 13 checks" \
  || fail "tests/bench_workloads_test.py (rc=$pt_rc, $pt_n checks): $(printf '%s\n' "$pt_out" | tail -n 3)"

echo "bench: $passes passed, $fails failed"
echo "bench: $(wc -c < "$results" | tr -d ' ') results"
[ "$fails" -eq 0 ]
