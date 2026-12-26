#!/usr/bin/env bash
# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# Self-tests of the build-system harness (tests/build-systems/run.sh and
# lib.sh, and lean-cc-wrap.sh), run by tests/run.sh: the regression
# tests of PR 50's first six reviews. Each feeds a helper, or the harness, an input that must
# be refused or failed: a caller's directory to delete, a crash or an
# infrastructure failure beside expected rejections, a killed or
# timed-out invocation, a rejection without its reasons, an unexpected
# rejection where only some are allowed, an object not shown to be
# lean-cc's (a gcc object, a copy, a symbolic link to one, an executable
# no invocation made), a wrapper asked to run another compiler, a crash
# marker in a record or a build log, a tree with a link, a reasonless
# refusal, a negative probe that never reached the linker, a changed
# pinned file, a demo that hangs, a cache verified against an overriding
# manifest, a unit optimisation level that is not recorded or not one,
# a failed step's log not reported whole and in order, a rebuild's
# unchecked link hidden by the initial build's checked one in a shared
# time report,
# and required parts that do not run. Fast: no build tool runs.
#
# OUTDIR must not exist or be an empty real directory (as run.sh's); it
# is never deleted or emptied. The fixtures are made in a private
# workspace under TMPDIR, or /tmp when TMPDIR is unset or empty
# (make_workspace, as run.sh's), and OUTDIR
# receives only the published logs and timing reports
# (lean-link-times.jsonl; finish_run).
#
# Usage: tests/build-systems/selftest.sh LEAN-CC OUTDIR
set -uo pipefail
# A known environment (PR 50's sixth review): no CDPATH (so a relative
# cd cannot leave the workspace), no inherited dependency outputs (gcc
# would append to them; lean-cc refuses them), and the C locale, in which
# the build tools' crash diagnostics are matched (lib.sh, crash_marker).
unset CDPATH DEPENDENCIES_OUTPUT SUNPRO_DEPENDENCIES
export LC_ALL=C LANG=C
here=$(cd "$(dirname "$0")" && pwd)
root=$(cd "$here/../.." && pwd)
[ $# -eq 2 ] || { echo "usage: tests/build-systems/selftest.sh LEAN-CC OUTDIR" >&2; exit 2; }
cc=$1
case $cc in /*) ;; *) cc="$PWD/$cc" ;; esac
[ -x "$cc" ] && [ -f "$cc" ] || { echo "build-systems selftest: $cc is not an executable lean-cc" >&2; exit 2; }
# The caller's requirements (nightly.yml's long job sets them) are for
# run.sh's real run, not for these cases, which set their own.
unset BUILD_SYSTEMS_REQUIRE BUILD_SYSTEMS_SKIP
passes=0; fails=0
ok() { bs_tally; passes=$((passes+1)); printf 'PASS %s\n' "${1//$'\n'/ }"; }
bad() { bs_tally; fails=$((fails+1)); printf 'FAIL %s\n' "${1//$'\n'/ }"; }
# The helpers' own verdicts are recorded, not printed as results.
verdict=""
pass() { verdict="pass: $1"; }
fail() { verdict="fail: $1"; }
note() { :; }
# shellcheck source=tests/build-systems/lib.sh
. "$here/lib.sh"
prepare_outdir "$2" || exit 2
outdir=$OUTDIR_RESOLVED
# The fixtures are made in a private workspace (as run.sh's), which is
# also the working directory, and with core dumps off, so that the
# deliberate crashes below leave nothing outside it (PR 50's fifth
# review); OUTDIR gets the logs at the end.
make_workspace || exit 2
trap 'finish_run "$outdir" || exit 1' EXIT
# The completion trailer tests/run.sh checks (#773): each result line adds
# a byte to $BS_RESULTS, in the private workspace (from a subshell too; lib.sh's skip too), and the
# last line printed is "build-systems-selftest: N results", N the number of result lines.
BS_RESULTS="$WORK/.results.count"; : > "$BS_RESULTS" || exit 2
make_scratch "$WORK" selftest || exit 2
out=$SCRATCH
cd -- "$out" || exit 2
# A 1-byte core limit, not 0, so that no core-dump helper runs either
# (docs/TESTING.md, *Deliberate crashes and the core-dump helper*).
prlimit --pid $$ --core=1:1 || exit 2
export LEANCC_REAL=$cc

# expect WANT NAME: the last helper verdict starts with WANT (pass/fail).
expect() {
  case $verdict in "$1:"*) ok "$2" ;; *) bad "$2 (got: ${verdict:-no verdict})" ;; esac
  verdict=""
}
# fake_rec DIR RC TEXT: a wrapper record with exit status RC (none if
# RC is -) and standard error TEXT.
fake_rec() {
  local r; r=$(mktemp "$1/inv.XXXXXXXX")
  printf 'x.c\0' > "$r.args"; pwd -P > "$r.cwd"; printf '%b' "$3" > "$r.err"
  [ "$2" = - ] || echo "$2" > "$r.rc"
}
newdir() { make_scratch "$out" "$1"; D=$SCRATCH; }

# --- Output directories and deletion (P1 of both reviews).
newdir outdirs; base=$D
mkdir "$base/foreign"; echo keep > "$base/foreign/precious"
prepare_outdir "$base/foreign" 2>/dev/null && bad "prepare_outdir accepts a non-empty directory" \
  || { [ -f "$base/foreign/precious" ] && ok "prepare_outdir refuses a non-empty directory, and deletes nothing" || bad "prepare_outdir deleted a caller's file"; }
mkdir "$base/target"; echo keep > "$base/target/precious"; ln -s "$base/target" "$base/link"
mkdir "$base/emptytarget"; ln -s "$base/emptytarget" "$base/elink"
for spelling in "$base/link" "$base/link/" "$base/link//" "$base/elink/"; do
  if prepare_outdir "$spelling" 2>/dev/null; then bad "prepare_outdir accepts the symbolic link $spelling"
  elif [ -f "$base/target/precious" ] && [ -z "$(ls -A "$base/emptytarget")" ]; then ok "prepare_outdir refuses the symbolic link spelled ${spelling#"$base"/}, and touches nothing"
  else bad "prepare_outdir refused $spelling but changed its target"; fi
done
mkdir "$base/unlisted"; echo keep > "$base/unlisted/precious"; chmod 300 "$base/unlisted"
prepare_outdir "$base/unlisted" 2>/dev/null && bad "prepare_outdir accepts a non-empty directory it cannot list" \
  || ok "prepare_outdir refuses a directory it cannot list (write and search, no read permission)"
chmod 700 "$base/unlisted"
mkdir "$base/nlname"; : > "$base/nlname/"$'\n'
prepare_outdir "$base/nlname" 2>/dev/null && bad "prepare_outdir accepts a directory whose one entry is named by a newline" \
  || ok "prepare_outdir refuses a directory whose one entry is named by a newline"
prepare_outdir "$base/chosen"$'\n' 2>/dev/null && bad "prepare_outdir accepts a path ending in a newline" \
  || { [ ! -e "$base/chosen" ] && ok "prepare_outdir refuses a path with a newline, and creates nothing" || bad "prepare_outdir created chosen for chosen<newline>"; }
mkdir "$base/reltmp"
(cd "$base" && TMPDIR=reltmp make_workspace && [ "$WORK" = "$(realpath "$base")/reltmp/${WORK##*/}" ] && [ "$(stat -c %a "$WORK")" = 700 ]) \
  && ok "make_workspace resolves a relative TMPDIR to an absolute path (a private 0700 directory)" || bad "make_workspace: a relative TMPDIR"
(TMPDIR="$base/with space" make_workspace 2>/dev/null) && bad "make_workspace accepts a TMPDIR with a space" || ok "make_workspace refuses a TMPDIR with whitespace"
mkdir -p "$base/pubwork/sub" "$base/pubout"; echo log > "$base/pubwork/sub/a.log"; echo secret > "$base/secret"; ln -s "$base/secret" "$base/pubwork/b.log"
echo '{}' > "$base/pubwork/sub/lean-link-times.jsonl"; echo x > "$base/pubwork/sub/other.jsonl"
mkdir "$base/pubwork/sub2"; ln -s "$base/secret" "$base/pubwork/sub2/lean-link-times.jsonl"
publish_results "$base/pubwork" "$base/pubout" && [ -f "$RESULTS/sub/a.log" ] && [ ! -L "$RESULTS/sub/a.log" ] && ! [ -e "$RESULTS/b.log" ] \
  && [ -f "$RESULTS/sub/lean-link-times.jsonl" ] && [ ! -L "$RESULTS/sub/lean-link-times.jsonl" ] && cmp -s "$RESULTS/sub/lean-link-times.jsonl" "$base/pubwork/sub/lean-link-times.jsonl" \
  && ! [ -e "$RESULTS/sub2/lean-link-times.jsonl" ] && ! [ -L "$RESULTS/sub2/lean-link-times.jsonl" ] && ! [ -e "$RESULTS/sub/other.jsonl" ] \
  && ok "publish_results copies the logs and the time report as plain files, and no link" || bad "publish_results: $(ls -laR "$RESULTS" | head -5 | tr '\n' ' ')"
# Sixth review: a link to a directory whose name ends in a newline; a
# workspace parent others could change; a directory put in the place of a
# created one; logs that cannot be published.
mkdir "$base/real"$'\n' "$base/real"; ln -s "$base/real"$'\n' "$base/alias"
prepare_outdir "$base/alias/chosen" 2>/dev/null && bad "prepare_outdir accepts a path whose link resolves to a name with a newline" \
  || { [ ! -e "$base/real/chosen" ] && [ ! -e "$base/real"$'\n'"/chosen" ] && ok "prepare_outdir refuses a parent that resolves to a name with a newline, and creates nothing" || bad "prepare_outdir created chosen"; }
mkdir "$base/gw" "$base/st"; chmod 775 "$base/gw"; chmod 1777 "$base/st"
(TMPDIR="$base/gw" make_workspace 2>/dev/null) && bad "make_workspace accepts a group-writable, non-sticky TMPDIR" || ok "make_workspace refuses a group-writable TMPDIR without the sticky bit"
(TMPDIR="$base/st" make_workspace) && ok "make_workspace accepts a sticky world-writable TMPDIR (as /var/tmp)" || bad "make_workspace refused a sticky TMPDIR"
make_scratch "$base" swapped; sw=$SCRATCH; mv "$sw" "$base/moved"; mkdir "$sw"; echo keep > "$sw/precious"
remove_created "$sw" 2>/dev/null && bad "remove_created deletes a directory put in the place of a created one" \
  || { [ -f "$sw/precious" ] && ok "remove_created refuses a directory put in the place of a created one (its device:inode differs)" || bad "remove_created deleted the replacement"; }
mkdir "$base/ro"; chmod 500 "$base/ro"
(set +e; TMPDIR="$base/st" make_workspace && w=$WORK && echo x > "$w/a.log" && (finish_run "$base/ro") > "$base/ro.out" 2>&1; echo "$?:$w") > "$base/ro.res"
r=$(cat "$base/ro.res"); chmod 700 "$base/ro"
[ "${r%%:*}" = 1 ] && [ -f "${r#*:}/a.log" ] && grep -q "^FAIL .*could not be published" "$base/ro.out" \
  && ok "finish_run: logs that cannot be published fail the run (exit 1), and the workspace is kept" || bad "finish_run with an unwritable OUTDIR: $r $(cat "$base/ro.out")"
# finish_results (#773), on a workspace with two results: published and
# removed, the trailer "fr: 2 results" last, status 0; a publication or a
# removal failure is one FAIL line, counted ("fr: 3 results", still last),
# status 1.
fr_case() { # NAME OUTDIR [keep]: its status, then its output in $base/fr-NAME.out
  (set +e; TMPDIR="$base/st" make_workspace || exit 9; BS_RESULTS="$WORK/.results.count"; printf .. > "$BS_RESULTS"
   passes=2 fails=0; if [ "${3-}" = keep ]; then remove_created() { return 1; }; fi
   finish_results fr "$2") > "$base/fr-$1.out" 2>&1; echo $?
}
mkdir "$base/fr-out"; chmod 500 "$base/ro"
r1=$(fr_case good "$base/fr-out"); r2=$(fr_case unpublished "$base/ro"); r3=$(fr_case unremoved "$base/fr-out" keep)
chmod 700 "$base/ro"
fr_ok() { [ "$(tail -n 1 "$base/fr-$1.out")" = "fr: $2 results" ] && [ "$(grep -c '^FAIL ' "$base/fr-$1.out")" = "$3" ]; }
[ "$r1" = 0 ] && fr_ok good 2 0 && [ "$r2" = 1 ] && fr_ok unpublished 3 1 && [ "$r3" = 1 ] && fr_ok unremoved 3 1 \
  && grep -q '^FAIL .*could not be removed' "$base/fr-unremoved.out" \
  && ok "finish_results: the trailer is last, a publication or removal failure one FAIL line, counted" \
  || bad "finish_results: statuses $r1 $r2 $r3: $(tail -n 2 "$base/fr-good.out" "$base/fr-unpublished.out" "$base/fr-unremoved.out" | tr '\n' ' ')"
echo x > "$base/file"; prepare_outdir "$base/file" 2>/dev/null && bad "prepare_outdir accepts a file" || ok "prepare_outdir refuses a file"
prepare_outdir "$base/no/such/parent" 2>/dev/null && bad "prepare_outdir accepts a missing parent" || ok "prepare_outdir refuses a missing parent"
prepare_outdir "$base/fresh/" && [ "$OUTDIR_RESOLVED" = "$(realpath "$base")/fresh" ] && [ -d "$base/fresh" ] \
  && ok "prepare_outdir creates a new directory (trailing slash stripped)" || bad "prepare_outdir: a new directory"
prepare_outdir "$base/fresh" && ok "prepare_outdir accepts an empty real directory" || bad "prepare_outdir: an empty directory"
remove_created "$base/target" 2>/dev/null && bad "remove_created deletes a directory this run did not create" \
  || { [ -f "$base/target/precious" ] && ok "remove_created refuses a directory this run did not create" || bad "remove_created deleted it"; }
remove_created "$base/" 2>/dev/null && bad "remove_created accepts another spelling of a created directory" \
  || ok "remove_created refuses another spelling of a created directory"
make_scratch "$base" gone; g=$SCRATCH; echo x > "$g/f"
remove_created "$g" && ! [ -e "$g" ] && ok "remove_created deletes a directory this run created" || bad "remove_created: its own directory"
for s in run selftest; do
  "$here/$s.sh" "$cc" "$base/foreign" > "$base/$s-foreign.log" 2>&1; rc=$?
  [ "$rc" -eq 2 ] && [ -f "$base/foreign/precious" ] && ok "$s.sh refuses a non-empty OUTDIR (exit 2) and deletes nothing" \
    || bad "$s.sh with a non-empty OUTDIR: exit $rc"
  "$here/$s.sh" "$cc" "$base/link/" > "$base/$s-link.log" 2>&1; rc=$?
  [ "$rc" -eq 2 ] && [ -f "$base/target/precious" ] && ok "$s.sh refuses a symbolic-link OUTDIR spelled with a slash (exit 2)" \
    || bad "$s.sh with OUTDIR link/: exit $rc"
  "$here/$s.sh" "$base/no-such-lean-cc" "$base/foreign" > "$base/$s-nocc.log" 2>&1; rc=$?
  [ "$rc" -eq 2 ] && [ -f "$base/foreign/precious" ] && ok "$s.sh refuses a LEAN-CC that does not exist (exit 2), before anything" \
    || bad "$s.sh with no LEAN-CC: exit $rc"
done

# --- Failures judged per invocation (lean-cc-wrap.sh records them).
# Outside the slice: `long double`, which stays refused now that float
# and double are in the slice (#692's S3b, #878).
printf 'long double f(long double x) { return x; }\n' > "$out/rej.c"
# Stand-ins for lean-cc (the wrapper runs nothing not named lean-cc): one
# that crashes, one that fails silently.
mkdir "$out/crashing" "$out/silent"
printf '#!/usr/bin/env bash\nprlimit --pid $$ --core=1:1\nkill -SEGV $$\n' > "$out/crashing/lean-cc"; chmod +x "$out/crashing/lean-cc"
printf '#!/bin/sh\nexit 1\n' > "$out/silent/lean-cc"; chmod +x "$out/silent/lean-cc"
rej() { "$wrap" -c "$out/rej.c" -o "$out/rej.o" 2>/dev/null; }
inv() { new_invocations "$out" "$1"; I=$LEANCC_INVOCATIONS; }
inv clean; rej
clean_failure "clean" "$I" 2; expect pass "clean_failure: a build whose one failure is a slice rejection is clean"
inv mixed; rej; LEANCC_REAL="$out/crashing/lean-cc" "$wrap" -c x.c 2>/dev/null
clean_failure "mixed" "$I" 2; expect fail "clean_failure: a crash (SIGSEGV) beside an expected rejection fails"
grep -q "^139$" "$I"/inv.*.rc && ok "lean-cc-wrap.sh records a crash's exit status (139)" || bad "lean-cc-wrap.sh: no 139 recorded"
inv killed; rej; fake_rec "$I" - ""
clean_failure "killed" "$I" 2; expect fail "clean_failure: an invocation without an exit status (killed) fails"
inv timeout; rej
clean_failure "timeout" "$I" 124; expect fail "clean_failure: a build stopped by its timeout (124) fails"
clean_failure "signal" "$I" 137; expect fail "clean_failure: a build killed by a signal (137) fails"
inv ice; rej; fake_rec "$I" 1 "lean-cc: x.c: internal compiler error in lower: oops (a bug in lean-cc)\n"
clean_failure "ice" "$I" 2; expect fail "clean_failure: an internal compiler error fails"
configure_ok "ice" "$I"; expect fail "configure_ok: an internal compiler error during configure fails"
inv cpp; rej; fake_rec "$I" 1 "x.c: error: the external preprocessor exited with status 139 [cpp.failed]\nlean-cc: x.c: rejected by lean-c-frontend\n"
clean_failure "cpp" "$I" 2; expect fail "clean_failure: a preprocessor failure ([cpp.failed]) is not a frontend rejection"
configure_ok "cpp" "$I"; expect fail "configure_ok: a preprocessor failure during configure fails"
inv norej; LEANCC_REAL="$out/silent/lean-cc" "$wrap" -c x.c 2>/dev/null
clean_failure "norej" "$I" 2; expect fail "clean_failure: a failing invocation with no rejection fails"
configure_ok "norej" "$I"; expect fail "configure_ok: a probe that fails with no recognised reason fails"
inv linkfail; fake_rec "$I" 1 "/usr/bin/ld: x.o: in function \`main':\n(.text+0x2e): undefined reference to \`nosuch'\ncollect2: error: ld returned 1 exit status\nlean-cc: 'gcc' failed with exit status 1\n"
configure_ok "linkfail" "$I"; expect pass "configure_ok: a probe that compiled and failed at the link (status 1) is not a failure"
inv noinput; fake_rec "$I" 1 "lean-cc: no input files\n"
configure_ok "noinput" "$I"; expect pass "configure_ok: an invocation without input (CMake's identification) is gcc's answer, not a failure"
inv ldcrash; fake_rec "$I" 1 "collect2: fatal error: ld terminated with signal 11 [Segmentation fault], core dumped\ncompilation terminated.\nlean-cc: 'gcc' failed with exit status 1\n"
configure_ok "ldcrash" "$I"; expect fail "configure_ok: ld's crash, which collect2 reports with status 1, fails"
inv segv0; fake_rec "$I" 0 "Segmentation fault (core dumped)\n"
build_ok "segv0" "$I"; expect fail "build_ok: a crash marker in a record that exits 0 fails"
inv noreason; fake_rec "$I" 1 "lean-cc: '-fPIC' is not supported:  \n"
clean_failure "noreason" "$I" 1; expect fail "clean_failure: a refusal without its reason fails"
newdir gccfake; printf '#!/bin/sh\nexec gcc "$@"\n' > "$D/lean-cc"; chmod +x "$D/lean-cc"
inv gccout; LEANCC_REAL="$D/lean-cc" "$wrap" -fno-ident -c "$out/rej.c" -o "$out/gccout.o" 2>/dev/null; rc=$?
[ "$rc" -eq 99 ] && grep -q "is not lean-cc's; failing the compile" "$I"/inv.*.err && ! grep -q . "$I"/inv.*.out 2>/dev/null \
  && ok "lean-cc-wrap.sh fails a compile whose object has no __vcc_ symbols (exit 99), before the build can use it" || bad "lean-cc-wrap.sh accepted a gcc object (exit $rc)"
printf '/* only comments, as Automake'"'"'s dependency probes */\n' > "$out/empty.c"
inv emptyout; "$wrap" -c "$out/empty.c" -o "$out/empty.o" 2>/dev/null && grep -q . "$I"/inv.*.out \
  && ok "lean-cc-wrap.sh accepts lean-cc's empty object (a unit that defines nothing)" || bad "lean-cc-wrap.sh refused lean-cc's empty object"
inv gccempty; LEANCC_REAL="$D/lean-cc" "$wrap" -fno-ident -c "$out/empty.c" -o "$out/gccempty.o" 2>/dev/null; rc=$?
[ "$rc" -eq 99 ] && ok "lean-cc-wrap.sh fails gcc's empty object (its FILE symbol), exit 99" || bad "lean-cc-wrap.sh accepted gcc's empty object (exit $rc)"
inv gccexe; LEANCC_REAL="$D/lean-cc" "$wrap" "$out/rej.c" -nostartfiles -e f -o "$out/gccexe" 2>/dev/null; rc=$?
[ "$rc" -eq 99 ] && ok "lean-cc-wrap.sh fails a link whose executable has no __vcc_ symbols (exit 99)" || bad "lean-cc-wrap.sh accepted a gcc executable (exit $rc)"
inv killedsig; fake_rec "$I" 1 "gcc: fatal error: Killed signal terminated program collect2\ncompilation terminated.\nlean-cc: 'gcc' failed with exit status 1\n"
configure_ok "killedsig" "$I"; expect fail "configure_ok: gcc's \"Killed signal terminated program collect2\" (status 1) fails"
inv hostcrash; fake_rec "$I" 1 "lean-cc: 'gcc' failed with exit status 139\n"
configure_ok "hostcrash" "$I"; expect fail "configure_ok: a host tool's crash (status 139), reported with lean-cc's status 1, fails"
inv cfgfe; fake_rec "$I" 1 "lean-cc: conftest.c: rejected by lean-c-frontend\n"
configure_ok "cfgfe" "$I"; expect fail "configure_ok: a probe's frontend rejection without its error fails"
inv spaces; fake_rec "$I" 1 "/a b/y.c:3:4: error: a switch statement [slice.stmt]\nlean-cc: /a b/y.c: outside the slice (1 reason above)\n"
clean_failure "spaces" "$I" 2; expect pass "clean_failure: a rejection of a source whose path has a space is recognised"
# A misspelt prefix, or the spelling before the milestone-4 rename
# ([slice1.*], "outside the first slice"), is no intake rejection: the old
# id with the current summary, the current id with the old summary, and
# the old id beside a frontend rejection each fail on their own.
inv oldid; fake_rec "$I" 1 "y.c:3:4: error: a switch statement [slice1.stmt]\nlean-cc: y.c: outside the slice (1 reason above)\n"
clean_failure "oldid" "$I" 2; expect fail "clean_failure: a rejection with an old id ([slice1.stmt]) and the current summary fails"
inv oldsum; fake_rec "$I" 1 "y.c:3:4: error: a switch statement [slice.stmt]\nlean-cc: y.c: outside the first slice (1 reason above)\n"
clean_failure "oldsum" "$I" 2; expect fail "clean_failure: a rejection with the current id and the old summary (outside the first slice) fails"
inv oldfe; fake_rec "$I" 1 "y.c:3:4: error: a switch statement [slice1.stmt]\nlean-cc: y.c: rejected by lean-c-frontend\n"
clean_failure "oldfe" "$I" 2; expect fail "clean_failure: an old intake id ([slice1.stmt]) is no frontend error for a frontend rejection"
inv badspell; fake_rec "$I" 1 "y.c:3:4: error: a switch statement [slicex.stmt]\nlean-cc: y.c: outside the slice (1 reason above)\n"
clean_failure "badspell" "$I" 2; expect fail "clean_failure: a rejection whose reason has another prefix ([slicex.*]) fails"
# A reason of the whole unit has no location (the intake's [slice.string]):
# it counts toward the summary, and a summary short of it still fails.
inv unloc; fake_rec "$I" 1 "y.c:5:18: error: string literals are outside the slice [slice.expr]\nerror: string literals are outside the slice [slice.string]\nlean-cc: y.c: outside the slice (2 reasons above)\n"
clean_failure "unloc" "$I" 2; expect pass "clean_failure: a reason without a location ([slice.string]) counts toward the summary"
inv unloc1; fake_rec "$I" 1 "y.c:5:18: error: string literals are outside the slice [slice.expr]\nerror: string literals are outside the slice [slice.string]\nlean-cc: y.c: outside the slice (1 reason above)\n"
clean_failure "unloc1" "$I" 2; expect fail "clean_failure: a summary that leaves out a reason without a location fails"
inv unlocbad; fake_rec "$I" 1 "y.c:5:18: error: string literals are outside the slice [slice.expr]\nerror: string literals [slicex.string]\nlean-cc: y.c: outside the slice (1 reason above)\n"
clean_failure "unlocbad" "$I" 2; expect fail "clean_failure: a reason without a location and another prefix ([slicex.*]) fails"
# Only a diagnostic's own error: counts, from the start of its line: one
# quoted in a warning's text cannot stand in for a reason, and a bare
# error: is the intake's, not the frontend's (whose diagnostics without a
# location start lean-cfront: error:).
inv quoted; fake_rec "$I" 1 "y.c:5:18: error: string literals are outside the slice [slice.expr]\ny.c:1:1: warning: quoted: error: bad input [slice.string]\nlean-cc: y.c: outside the slice (2 reasons above)\n"
clean_failure "quoted" "$I" 2; expect fail "clean_failure: an error: quoted in a warning is no reason"
inv barefe; fake_rec "$I" 1 "error: bad input [parse.foo]\nlean-cc: y.c: rejected by lean-c-frontend\n"
clean_failure "barefe" "$I" 2; expect fail "clean_failure: a bare error: is no frontend error for a frontend rejection"
inv notesl; fake_rec "$I" 1 "y.c:5:18: error: string literals are outside the slice [slice.expr]\nnote: error: bad input [slice.string]\nlean-cc: y.c: outside the slice (2 reasons above)\n"
clean_failure "notesl" "$I" 2; expect fail "clean_failure: an error: quoted after a note: without a location is no reason"
inv notefe; fake_rec "$I" 1 "note: error: bad input [parse.foo]\nlean-cc: y.c: rejected by lean-c-frontend\n"
clean_failure "notefe" "$I" 2; expect fail "clean_failure: an error: quoted after a note: is no frontend error"
# A presumed file name (#line) may hold colons and spaces, and a location
# may have no column: each is a located diagnostic.
inv lineloc; fake_rec "$I" 1 "generated:probe.c:1:2: error: string literals are outside the slice [slice.expr]\n my file.c:3: error: a switch statement [slice.stmt]\nlean-cc: y.c: outside the slice (2 reasons above)\n"
clean_failure "lineloc" "$I" 2; expect pass "clean_failure: a #line file name with a colon or a space, and a location without a column, are located diagnostics"
inv linefe; fake_rec "$I" 1 "gen:x.c:4: error: bad input [parse.foo]\nlean-cc: y.c: rejected by lean-c-frontend\n"
clean_failure "linefe" "$I" 2; expect pass "clean_failure: the frontend's error at a #line file name with a colon, without a column, is its error"
# A location quoted after a warning's or a note's own prefix does not make
# it an error, for the frontend's verdict, the intake's count or the tally.
inv qlocfe; fake_rec "$I" 1 "probe.c:1:2: warning: #warning config.h:9: error: regenerate [cpp.warning]\nlean-cc: y.c: rejected by lean-c-frontend\n"
clean_failure "qlocfe" "$I" 2; expect fail "clean_failure: a warning quoting FILE:LINE: error: is no frontend error"
inv qlocsl; fake_rec "$I" 1 "y.c:5:18: error: string literals are outside the slice [slice.expr]\ny.c:1:1: note: see config.h:9: error: x [slice.string]\nlean-cc: y.c: outside the slice (2 reasons above)\n"
clean_failure "qlocsl" "$I" 2; expect fail "clean_failure: a note quoting FILE:LINE: error: is no reason"
inv qloctal; fake_rec "$I" 1 "y.c:3:4: error: variable length arrays are not supported yet [unsupported.vla]\nprobe.c:1:2: warning: #warning config.h:9: error: regenerate [cpp.warning]\nlean-cc: y.c: rejected by lean-c-frontend\n"
notes=; note() { notes="$notes$1;"; }
clean_failure "qloctal" "$I" 2; note() { :; }
case "$verdict:$notes" in pass:*"errors: [unsupported.vla](1);"*) case $notes in *cpp.warning*) verdict="fail: $notes" ;; esac ;; *) verdict="fail: $notes" ;; esac
expect pass "clean_failure: a warning quoting FILE:LINE: error: is not in the frontend's error tally"
# An empty presumed file name (#line 12 ""), with or without a column.
inv emptyloc; fake_rec "$I" 1 ":12:2: error: string literals are outside the slice [slice.expr]\n:12: error: a switch statement [slice.stmt]\nlean-cc: y.c: outside the slice (2 reasons above)\n"
clean_failure "emptyloc" "$I" 2; expect pass "clean_failure: an empty #line file name, with or without a column, is a located diagnostic"
inv cfrontfe; fake_rec "$I" 1 "lean-cfront: error: bad input [parse.foo]\nlean-cc: y.c: rejected by lean-c-frontend\n"
clean_failure "cfrontfe" "$I" 2; expect pass "clean_failure: the frontend's lean-cfront: error: without a location is its error"
inv crashcfg; LEANCC_REAL="$out/crashing/lean-cc" "$wrap" -c x.c 2>/dev/null
configure_ok "crashcfg" "$I"; expect fail "configure_ok: a crash during configure fails"
inv lost; rej; fake_rec "$I" 1 "lean-cc: y.c: outside the slice (2 reasons above)\n"
clean_failure "lost" "$I" 2; expect fail "clean_failure: an invocation whose rejection lost its reasons fails, beside a complete one"
inv fe; fake_rec "$I" 1 "lean-cc: y.c: rejected by lean-c-frontend\n"
clean_failure "fe" "$I" 2; expect fail "clean_failure: a frontend rejection without the frontend's error fails"
inv fe2; fake_rec "$I" 1 "y.c:3:4: error: variable length arrays are not supported yet [unsupported.vla]\nlean-cc: y.c: rejected by lean-c-frontend\n"
clean_failure "fe2" "$I" 2; expect pass "clean_failure: a frontend rejection with its error is clean"
inv drv; fake_rec "$I" 1 "lean-cc: y.c:2:9: a '%' (or '%=') that the program does not evaluate at run time is outside the verified subset: one the frontend folds\nlean-cc: 1 of 1 C inputs rejected\n"
clean_failure "drv" "$I" 2; expect pass "clean_failure: the driver's refusal of a construct outside the verified subset is clean (PR #53)"
allow="^lean-cc: '(-fPIC|-g)' is not supported: "
inv allowed; fake_rec "$I" 1 "lean-cc: '-fPIC' is not supported: position-independent code\n"; fake_rec "$I" 1 "lean-cc: '-g' is not supported: the verified backend\n"
clean_failure "allowed" "$I" 1 "$allow"; expect pass "clean_failure ALLOW: only the allowed refusals pass"
[ "$CF_REFUSED" = "-fPIC -g " ] && ok "clean_failure: the refused options are listed (-fPIC -g)" || bad "clean_failure: CF_REFUSED is '$CF_REFUSED'"
fake_rec "$I" 1 "y.c:3:4: error: variable length arrays are not supported yet [unsupported.vla]\nlean-cc: y.c: rejected by lean-c-frontend\n"
clean_failure "allowed+fe" "$I" 1 "$allow"; expect fail "clean_failure ALLOW: a frontend rejection beside the allowed refusals fails"

# --- Successful builds are inspected too.
printf 'int g(void) { return 1; }\n' > "$out/g.c"
inv okbuild; "$wrap" -c "$out/g.c" -o "$out/g.o" 2>/dev/null
build_ok "okbuild" "$I"; expect pass "build_ok: a clean successful build passes"
fake_rec "$I" 0 "PANIC at Lean.Compiler: unreachable code\n"
build_ok "panic" "$I"; expect fail "build_ok: a PANIC in a compile that exits 0 fails"
inv cpp0; fake_rec "$I" 0 "x.c: error: the external preprocessor exited with status 139 [cpp.failed]\n"
build_ok "cpp0" "$I"; expect fail "build_ok: a preprocessor failure in a compile that exits 0 fails"

# --- Provenance of objects, shown positively.
newdir tree-lean; tl=$D; inv lean-objs; L=$I
(cd "$tl" && "$wrap" -c "$out/g.c" -o g.o && mkdir -p .libs && "$wrap" -c "$out/g.c" -o.libs/h.o)
objects_by_lean "lean" "$tl" 2 "$L"; expect pass "objects_by_lean: lean-cc's outputs, with __vcc_ anchors, pass (relative -o and joined -oFILE)"
newdir tree-gcc; tg=$D
gcc -fno-ident -c "$out/g.c" -o "$tg/g.o"
objects_by_lean "gcc" "$tg" 0 "$L"; expect fail "objects_by_lean: a gcc -fno-ident object (no .comment) fails"
newdir tree-copy; tc=$D; cp "$tl/g.o" "$tc/g.o"
objects_by_lean "copy" "$tc" 0 "$L"; expect fail "objects_by_lean: a lean-cc object that no recorded invocation produced there fails"
newdir tree-fake; tf=$D; inv fake-objs
(cd "$tf" && LEANCC_REAL="$(command -v gcc)" "$wrap" -fno-ident -c "$out/g.c" -o g.o 2>/dev/null); rc=$?
[ "$rc" -eq 99 ] && ! [ -e "$tf/g.o" ] && grep -q "refusing to run" "$I"/inv.*.err \
  && ok "lean-cc-wrap.sh refuses to run a compiler that is not lean-cc (gcc), and records the refusal" || bad "lean-cc-wrap.sh ran gcc (exit $rc)"
if check_invocations "fake" "$I" build; then bad "check_invocations: the wrapper's refusal passed"; else ok "check_invocations: the wrapper's refusal (exit 99) fails the build"; fi
newdir tree-link; tk=$D
ln -s "$tg/g.o" "$tk/g.o"
objects_by_lean "link" "$tk" 0 "$L"; expect fail "objects_by_lean: a symbolic link to a gcc object fails"
ln -sf "$tl/g.o" "$tk/g.o"
objects_by_lean "link2" "$tk" 1 "$L"; expect pass "objects_by_lean: a symbolic link is resolved (realpath): one to a recorded lean-cc output passes"
newdir tree-exe; te=$D; gcc -o "$te/prog" "$out/g.c" -nostartfiles -e g 2>/dev/null
objects_by_lean "exe" "$te" 0 "$L"; expect fail "objects_by_lean: an executable that no lean-cc invocation made fails"
newdir tree-lexe; tx=$D; inv lean-exe; printf 'int main(void) { return 0; }\n' > "$out/m.c"
(cd "$tx" && "$wrap" "$out/m.c" -o prog 2>/dev/null && "$wrap" -c "$out/m.c" 2>/dev/null)
objects_by_lean "lexe" "$tx" 1 "$I"; expect pass "objects_by_lean: lean-cc's executable and its default-named object (m.o) pass"
echo tamper >> "$tx/prog"
objects_by_lean "lexe2" "$tx" 1 "$I"; expect fail "objects_by_lean: lean-cc's executable changed after its link fails"

# --- Shim PATH: a C compiler looked up is the wrapper, and lean-cc's own
# host gcc is the host's.
make_shim "$out" || bad "make_shim"
[ "$(PATH="$SHIM:$PATH" command -v gcc)" = "$SHIM/gcc" ] && [ "$(PATH="$SHIM:$PATH" command -v cc)" = "$SHIM/cc" ] \
  && ok "make_shim: gcc and cc in PATH are the wrapper" || bad "make_shim: gcc is $(PATH="$SHIM:$PATH" command -v gcc)"
inv shim; (cd "$out" && PATH="$SHIM:$PATH" gcc -c "$out/g.c" -o "$out/shim.o" 2>/dev/null) \
  && [ -n "$(cat "$I"/inv.*.out 2>/dev/null)" ] && nm "$out/shim.o" | has ' __vcc_' \
  && ok "the shim's gcc is lean-cc through the wrapper (recorded, with __vcc_ anchors), whose host gcc is the host's" || bad "the shim's gcc"
remove_created "$SHIM"; unset LEANCC_SHIM

# --- Trees without links, and build logs without crashes.
newdir linked; mkdir "$D/t"; echo x > "$D/t/f"; ln -s f "$D/t/l"
no_links "linked" "$D/t"; expect fail "no_links: a tree with a symbolic link fails"
rm "$D/t/l"; no_links "unlinked" "$D/t" && ok "no_links: a tree without links passes" || bad "no_links: a tree without links"
newdir logs; printf 'make[2]: *** [Makefile:12: example] Segmentation fault (core dumped)\nmake: *** [all] Error 2\n' > "$D/build.log"
tool_logs_ok "crashlog" "$D"; expect fail "tool_logs_ok: a sub-make's crash in the build log fails"
printf 'make[2]: *** [Makefile:12: example] Terminated\nmake: *** [all] Error 2\n' > "$D/build.log"
tool_logs_ok "termlog" "$D"; expect fail "tool_logs_ok: a recipe Make reports as Terminated (a signal) fails"
printf 'make[1]: *** [Makefile:5: gen] Error 139\n' > "$D/build.log"
tool_logs_ok "statuslog" "$D"; expect fail "tool_logs_ok: a signal-encoded status (Error 139) fails"
printf 'make[1]: *** [Makefile:5: gen] Error 1\n' > "$D/build.log"
tool_logs_ok "err1log" "$D"; expect pass "tool_logs_ok: an ordinary Error 1 is not a crash"
mkdir -p "$D/CMakeFiles"; rm "$D/build.log"; printf -- '- kind: "try_compile-v1"\n  stdout: |\n    Segmentation fault (core dumped)\n' > "$D/CMakeFiles/CMakeConfigureLog.yaml"
tool_logs_ok "yamllog" "$D"; expect fail "tool_logs_ok: a crash in CMake's CMakeConfigureLog.yaml fails"
rm "$D/CMakeFiles/CMakeConfigureLog.yaml"; printf 'Segmentation fault\n' > "$D/CMakeFiles/CMakeOutput.txt"
tool_logs_ok "txtlog" "$D"; expect fail "tool_logs_ok: a crash in a .txt under CMakeFiles fails"
rm "$D/CMakeFiles/CMakeOutput.txt"
printf 'ok\n' > "$D/build.log"; tool_logs_ok "cleanlog" "$D"; expect pass "tool_logs_ok: a log without a crash passes"
newdir tree-empty
objects_by_lean "empty" "$D" 1 "$L"; expect fail "objects_by_lean: no objects where at least one is expected fails"

# --- Every object is rebuilt after the header changes.
newdir rebuilt; touch "$D/a.o"; sleep 1; touch "$D/stamp"; sleep 1; mkdir "$D/sub"; touch "$D/sub/b.o"
rebuilt_after "stale" "$D" "$D/stamp" 2; expect fail "rebuilt_after: an object older than the header change fails"
touch "$D/a.o"; rebuilt_after "fresh" "$D" "$D/stamp" 2; expect pass "rebuilt_after: every object rebuilt passes"

# --- A build's own links ran the linked-image check: read from the lines
#     that build appended to the time report (times_mark, link_checked),
#     since Autoconf's and Meson's initial builds and rebuilds append to
#     one report (#748).
newdir times; T="$D/lean-link-times.jsonl"
tl_line() { # PROG CHECKED: a time-report line of a link of PROG, with a check-image pass or not
  printf '{"args":["a.o","-o","%s","--time-report=x"],"passes":[{"pass":"host:link","ns":1}%s],"peak_rss_kb":1}\n' \
    "$1" "$([ "$2" = 1 ] && printf ',{"pass":"check-image","ns":1}')"
}
[ "$(times_mark "$T")" = 0 ] && ok "times_mark: a report not yet written marks 0 lines" || bad "times_mark: a missing report: $(times_mark "$T")"
{ tl_line ./demo 1; tl_line test-mini 1; } > "$T"; m=$(times_mark "$T")
{ tl_line ./demo 0; tl_line sub/test-mini 1; } >> "$T"
[ "$m" = 2 ] && ok "times_mark: the lines written so far (2)" || bad "times_mark: $m lines, not 2"
# A report that exists but cannot be read (a directory here) is no mark.
mkdir "$D/unreadable.jsonl"
um=$(times_mark "$D/unreadable.jsonl" 2>/dev/null) && bad "times_mark: an unreadable report gives the mark \"$um\"" \
  || { [ -z "$um" ] && ok "times_mark: a report that cannot be read fails, with no mark" || bad "times_mark: an unreadable report printed \"$um\""; }
link_checked "$T" "$m" demo && bad "link_checked: a rebuild's unchecked link of demo passes on the initial build's checked one" \
  || ok "link_checked: a rebuild's link with no check-image pass fails, whatever the initial build's link ran"
link_checked "$T" "$m" test-mini && ok "link_checked: a rebuild's checked link passes" || bad "link_checked: the rebuild's checked link of test-mini fails"
link_checked "$T" 0 demo && bad "link_checked: one unchecked link of demo among checked ones passes" \
  || ok "link_checked: every link of the program in the build's lines must have the check-image pass"
link_checked "$T" 4 demo && bad "link_checked: a build that appended no link of demo passes" || ok "link_checked: no link of the program after the mark fails"
link_checked "$T" 4 test-mini && bad "link_checked: a build that appended no link of test-mini passes on an earlier build's checked one" \
  || ok "link_checked: only the lines after the mark count (test-mini, checked before it and not after, fails)"
link_checked "$T" 3 test-mini && ok "link_checked: the mark is exact (the checked link on the line after it passes)" || bad "link_checked: an off-by-one mark"
# A missing report is its own status (4), not "no link".
lc_rc=0; link_checked "$D/no-such.jsonl" 0 demo || lc_rc=$?
[ "$lc_rc" = 4 ] && ok "link_checked: a missing report is status 4" || bad "link_checked: a missing report gives status $lc_rc"
# A mark that is not a line count (times_mark failed) is refused, never
# read as 0: T5's only checked links are before its mark.
T5="$D/t5.jsonl"; { tl_line demo 1; tl_line test-mini 1; } > "$T5"
link_checked "$T5" 0 demo || bad "link_checked: T5's checked link of demo fails from line 0"
lc_rc=0; link_checked "$T5" "" demo || lc_rc=$?
[ "$lc_rc" = 2 ] && ok "link_checked: an empty mark is refused (status 2), not read as 0" || bad "link_checked: an empty mark gives status $lc_rc"
lc_rc=0; link_checked "$T5" x demo || lc_rc=$?
[ "$lc_rc" = 2 ] && ok "link_checked: a mark that is not a number is refused (status 2)" || bad "link_checked: the mark x gives status $lc_rc"
lc_rc=0; link_checked "$T5" 01 demo || lc_rc=$?
[ "$lc_rc" = 2 ] && ok "link_checked: a mark with a leading zero is refused (status 2), not read as octal" || bad "link_checked: the mark 01 gives status $lc_rc"
# The mark in the other direction: an unchecked link before it does not
# fail a checked one after it.
T3="$D/t3.jsonl"; { tl_line demo 0; tl_line demo 1; } > "$T3"
link_checked "$T3" 1 demo && ok "link_checked: an unchecked link before the mark does not fail a checked one after it" || bad "link_checked: a pre-mark link counted"
# Every link, not the last: a checked link after an unchecked one, or
# after a malformed line, still fails.
{ tl_line demo 0; tl_line demo 1; } > "$T3"
link_checked "$T3" 0 demo && bad "link_checked: an unchecked link followed by a checked one passes" || ok "link_checked: an unchecked link fails the report even when a checked one follows"
{ printf '{"args":"","passes":[]}\n'; tl_line demo 1; } > "$T3"
link_checked "$T3" 0 demo && bad "link_checked: a malformed line followed by a checked link passes" || ok "link_checked: a malformed line fails the report even when a checked link follows"
tl_line notdemo 1 >> "$T"
link_checked "$T" 4 demo && bad "link_checked: a link of notdemo counts as one of demo" || ok "link_checked: another program whose name ends in the name is not a link of it"
# A compile whose output is named like the program is not a link of it; a
# link whose last -o names another file is not; a joined -oFILE is.
T2="$D/t2.jsonl"
{ printf '{"args":["-c","probe.c","-o","demo"],"passes":[{"pass":"host:assemble","ns":1}],"peak_rss_kb":1}\n'
  printf '{"args":["-M","probe.c","-o","demo"],"passes":[],"peak_rss_kb":1}\n'; tl_line demo 1; } > "$T2"
link_checked "$T2" 0 demo && ok "link_checked: a compile or -M record with -o demo (no host:link) is not an unchecked link of demo" || bad "link_checked: a compile record counted as a link"
{ tl_line demo 1; printf '{"args":["a.o","-Xlinker","-S","-o","demo"],"passes":[{"pass":"host:link","ns":1}],"peak_rss_kb":1}\n'; } > "$T2"
link_checked "$T2" 0 demo && bad "link_checked: an unchecked link with -Xlinker -S, beside a checked one, passes" || ok "link_checked: a link is told by its host:link pass, not its options (-Xlinker -S: an unchecked link, beside a checked one, fails)"
printf '{"args":["a.o","-o","demo","-o","other"],"passes":[{"pass":"host:link","ns":1},{"pass":"check-image","ns":1}],"peak_rss_kb":1}\n' > "$T2"
link_checked "$T2" 0 demo && bad "link_checked: a link whose last -o is another file counts as one of demo" || ok "link_checked: the last -o is the link's output"
printf '{"args":["a.o","-o","demo","-Xlinker","-orphan-handling=place"],"passes":[{"pass":"host:link","ns":1},{"pass":"check-image","ns":1}],"peak_rss_kb":1}\n' > "$T2"
link_checked "$T2" 0 demo && ok "link_checked: an -Xlinker operand that begins with -o is the linker's, not the output (a checked link of demo passes)" || bad "link_checked: -Xlinker -orphan-handling=place taken for -o"
{ tl_line demo 1; printf '{"args":["a.o","-o","demo","-L","-objects"],"passes":[{"pass":"host:link","ns":1}],"peak_rss_kb":1}\n'; } > "$T2"
link_checked "$T2" 0 demo && bad "link_checked: an unchecked link of demo with -L -objects passes beside a checked one" || ok "link_checked: -L's operand is not an -o (an unchecked link of demo with -L -objects, beside a checked one, fails)"
# A record whose bytes are not UTF-8 is malformed, not repaired.
printf '{"args":["a.o","-o","demo","\377"],"passes":[{"pass":"host:link","ns":1},{"pass":"check-image","ns":1}],"peak_rss_kb":1}\n' > "$D/badutf8.jsonl"
lc_rc=0; link_checked "$D/badutf8.jsonl" 0 demo || lc_rc=$?
[ "$lc_rc" = 3 ] && ok "link_checked: a record that is not UTF-8 is malformed (status 3)" || bad "link_checked: a non-UTF-8 record gives status $lc_rc"
# A last record without its newline: no mark, and malformed for the reader.
tl_line demo 1 | tr -d '\n' > "$D/unterminated.jsonl"
um=$(times_mark "$D/unterminated.jsonl") && bad "times_mark: a report whose last record has no newline marks $um" || ok "times_mark: a report whose last record has no newline fails"
lc_rc=0; link_checked "$D/unterminated.jsonl" 0 demo || lc_rc=$?
[ "$lc_rc" = 3 ] && ok "link_checked: a last record without its newline is malformed (status 3)" || bad "link_checked: an unterminated record gives status $lc_rc"
{ tl_line demo 1; printf '{"args":["a.o","-odemo"],"passes":[{"pass":"host:link","ns":1}],"peak_rss_kb":1}\n'; } > "$T2"
link_checked "$T2" 0 demo && bad "link_checked: an unchecked link with a joined -odemo, beside a checked -o demo, passes" || ok "link_checked: a joined -odemo is a link of demo (unchecked, beside a checked -o demo: fails)"
printf '{"args":["a.o","-odemo"],"passes":[{"pass":"host:link","ns":1},{"pass":"check-image","ns":1}],"peak_rss_kb":1}\n' > "$T2"
link_checked "$T2" 0 demo && ok "link_checked: a checked link with a joined -odemo passes" || bad "link_checked: a checked joined -odemo link fails"
{ tl_line demo 1; printf '{"args":"","passes":[]}\n'; } > "$T2"
link_checked "$T2" 0 demo && bad "link_checked: a JSON line of the wrong shape is ignored" || ok "link_checked: a JSON line that is not a report line's shape fails"
printf 'not json\n' >> "$T"
link_checked "$T" 2 test-mini && bad "link_checked: a report line that is not JSON is ignored" || ok "link_checked: a report line that is not a report line fails"

# The three toy builds pass image_checks the mark taken before the build it
# checks: in run.sh, each image_checks call's MARK is "$tmark", and each
# part sets tmark=$(times_mark ...) on its build's or rebuild's
# new_invocations line (an active one, not a comment), after its last
# configure or setup (which links probes into the same report) and before
# that build.
if python3 -I - "$here/run.sh" <<'PY'
import re, sys
t = open(sys.argv[1]).read()
parts = re.split(r"\n# -{10,} *(\w+)\n", t)
names = dict(zip(parts[1::2], parts[2::2]))
want = {"Autoconf": ("inv-rebuild", "timeout 1800 make check > rebuild.log"), "CMake": ("inv-build", "timeout 1800 cmake --build lean"),
        "Meson": ("inv-rebuild", "timeout 1800 ninja > rebuild.log")}
initial = {"Autoconf": 'timeout 1800 make -j$jobs check > check.log', "Meson": "timeout 1800 meson compile -C lean > lean-build.log"}
ic_body = re.search(r"^image_checks\(\) \{\n(.*?)^\}", t, re.M | re.S)[1]
assert re.search(r'^ +own_link_checked "\$name" "\$times" "\$mark" "\$\(basename "\$p"\)"$', ic_body, re.M) and "link_checked" not in ic_body.replace("own_link_checked", "")
for part, (inv, build) in want.items():
    b = names[part]
    calls = re.findall(r'^ *image_checks \w+ (?:"[^"]*" ){5}"\$tmark" "[^"]*"$', b, re.M)
    # An active line (not a comment), after the part's last configure
    # before the build and before the build.
    marks = [m.start() for m in re.finditer(rf'^[ \t]*new_invocations "\$d" {inv}[^\n]*; tmark=\$\(times_mark "\$d/lean-link-times\.jsonl"\) \|\| fail "{part.lower()}: [^"\n]+"\n', b, re.M)]
    ic = b.find("image_checks ")
    assert len(calls) == 1 and len(marks) == 1 and b.count(build) == 1 and marks[0] < b.index(build) < ic and b.count("tmark=") == 1, part
    cfgs = [m.start() for m in re.finditer(r"\.\./src/configure |meson setup |-S src -B ", b) if m.start() < b.index(build)]
    assert cfgs and max(cfgs) < marks[0], part
    # A rebuild's mark follows the initial build too, whose links would
    # otherwise count for it.
    if part in initial:
        assert b.count(initial[part]) == 1 and b.index(initial[part]) < marks[0], part
PY
then ok "run.sh: each toy build's image_checks gets the mark taken before the build it checks (Autoconf's and Meson's rebuild, CMake's build), a failed mark a failure"
else bad "run.sh: an image_checks call without its build's mark"; fi

# image_checks's verdict (own_link_checked) on the shared report: the
# rebuild's unchecked link of demo fails though the initial build's was
# checked; the rebuild's checked test-mini passes.
T4="$D/t4.jsonl"; { tl_line ./demo 1; tl_line test-mini 1; tl_line ./demo 0; tl_line sub/test-mini 1; } > "$T4"
own_link_checked "shared" "$T4" 2 demo; expect fail "own_link_checked: the rebuild's unchecked link fails on the shared report"
own_link_checked "shared" "$T4" 2 test-mini; expect pass "own_link_checked: the rebuild's checked link passes on the shared report"
# The mark reaches link_checked: on T5 (checked links before line 2,
# none after) a mark of 2 fails and 0 passes, so a mark dropped to 0
# anywhere between image_checks's argument and link_checked shows. Through
# own_link_checked, then through image_checks itself (run.sh's, its replay
# and level steps stubbed).
own_link_checked "t5" "$T5" 2 demo; expect fail "own_link_checked: a build with no link after the mark fails, though checked links precede it"
own_link_checked "t5" "$T5" 0 demo; expect pass "own_link_checked: T5's checked link passes from line 0"
own_link_checked "t5" "$T5" "" demo
[[ $verdict == "fail: "*"could not be checked: no line count"* ]] && ok "own_link_checked: a failed mark has its own diagnostic" || bad "own_link_checked: a failed mark: $verdict"
verdict=""
{ tl_line demo 1; printf '{"args":"","passes":[]}\n'; } > "$T2"
own_link_checked "malformed" "$T2" 0 demo
[[ $verdict == "fail: "*"is not a time-report line"* ]] && ok "own_link_checked: a malformed report has its own diagnostic" || bad "own_link_checked: a malformed report: $verdict"
verdict=""
ic_own() { # MARK: how many of image_checks's two own-link verdicts on T5 are failures
  ( eval "$(sed -n '/^image_checks() {$/,/^}$/p' "$here/run.sh")"
    pass() { printf 'pass: %s\n' "$1"; }; fail() { printf 'fail: %s\n' "$1"; }
    ctl() { return 0; }; compile_level() { CL_WHY=stubbed; return 1; }; cc=:
    image_checks stub "$D" "$D" "$D/demo" "$D/test-mini" "$T5" "$1" "$D" ) | grep -c "^fail: stub: the build's own link of"
}
icm2=$(ic_own 2); icm0=$(ic_own 0)
[ "$icm2" = 2 ] && [ "$icm0" = 0 ] && ok "image_checks: its MARK reaches the own-link check (T5: both links fail after line 2, pass from 0)" \
  || bad "image_checks: own-link failures on T5: $icm2 from line 2 (want 2), $icm0 from line 0 (want 0)"

# --- The negative probe reached the linker.
inv probe-link; fake_rec "$I" 1 "/usr/bin/ld: conftest.o: in function \`main':\nconftest.c:(.text+0x5): undefined reference to \`mini_no_such_function'\ncollect2: error: ld returned 1 exit status\n"
probe_reached_linker "link" "$I" mini_no_such_function; expect pass "probe_reached_linker: an undefined reference at the link passes"
inv probe-cc; fake_rec "$I" 1 "lean-cc: conftest.c: outside the slice (1 reason above)\n"
probe_reached_linker "cc" "$I" mini_no_such_function; expect fail "probe_reached_linker: a probe refused by the compiler fails"

# --- The optimisation level each unit was compiled at (compile_level,
# for the linked-image check of the sources).
# args_rec DIR RC ARG...: a wrapper record with exit status RC and those
# arguments.
args_rec() {
  local r; r=$(mktemp "$1/inv.XXXXXXXX"); local rc=$2; shift 2
  printf '%s\0' "$@" > "$r.args"; pwd -P > "$r.cwd"; : > "$r.err"; echo "$rc" > "$r.rc"
}
# level_is NAME DIR SRC WANT [WHY]: compile_level gives WANT, or, for
# WANT -, fails with a reason containing WHY.
level_is() {
  if compile_level "$2" "$3"; then
    [ "$4" != - ] && [ "$CL_LEVEL" = "$4" ] && ok "compile_level: $1" || bad "compile_level: $1 (got $CL_LEVEL)"
  else
    [ "$4" = - ] && [[ $CL_WHY == *"$5"* ]] && ok "compile_level: $1 ($CL_WHY)" || bad "compile_level: $1 (failed: $CL_WHY)"
  fi
}
inv levels; args_rec "$I" 0 -DHAVE_CONFIG_H -I. -g0 -O2 -MT a.o -MD -c -o a.o ../src/a.c
args_rec "$I" 0 -c ../src/b.c -o b.o; args_rec "$I" 0 -O1 -c -O3 c.c
args_rec "$I" 1 -O0 -c ../src/a.c; args_rec "$I" 0 -O2 a.o b.o -o demo; args_rec "$I" 0 -O2 -E ../src/b.c
args_rec "$I" 0 -O2 -Xassembler -O0 -Xlinker -O1 -c e.c; args_rec "$I" 0 -O3 -MT f.c -c -o g.o g.c
args_rec "$I" 0 -O2 -c ../src/a.c -o a2.o
level_is "Autoconf's -O2 is read from the compile" "$I" a.c -O2
level_is "a compile with no level is at -O0" "$I" b.c -O0
level_is "the last level of a compile applies" "$I" c.c -O3
level_is "a level given to the assembler or the linker is not the compile's" "$I" e.c -O2
level_is "an option's operand naming the source is not a compile of it" "$I" f.c - "no successful compile of f.c"
level_is "a source no successful compile names has no level" "$I" d.c - "no successful compile of d.c"
inv levels-o; args_rec "$I" 0 -O -c h.c; args_rec "$I" 0 -O1 -c h.c
level_is "-O is -O1" "$I" h.c -O1
inv levels-rsp; args_rec "$I" 0 @flags -c r.c
level_is "a compile with a response file has no level read" "$I" r.c - "response file"
inv levels-two; args_rec "$I" 0 -O2 -c ../src/a.c; args_rec "$I" 0 -O1 -c ../src/a.c
level_is "two compiles of one source at different levels have no level" "$I" a.c - "a.c was compiled at -O1 and at -O2 in"

# --- A failed step's log for its FAIL line (log_reasons).
newdir logr
one() { printf '%s' "${1//$'\n'/\\n}"; }
printf '%s\n' "Start 1: test-mini" "1/1 Test #1: test-mini ........***Failed    0.01 sec" "" " 	" "0% tests passed, 1 tests failed out of 1" \
  "The following tests FAILED:" "	  1 - test-mini (Failed)" "Errors while running CTest" > "$D/ct.log"
g=$(log_reasons "$D/ct.log")
[ "$g" = "Start 1: test-mini | 1/1 Test #1: test-mini ........***Failed    0.01 sec |  	 | 0% tests passed, 1 tests failed out of 1 | The following tests FAILED: | 	  1 - test-mini (Failed) | Errors while running CTest" ] \
  && ok "log_reasons: every non-empty line, in order, on one line (one of only blanks too)" || bad "log_reasons: got: $(one "$g")"
printf 'bad 1\000 2\r\nexit 1\n' > "$D/nul.log"
g=$(log_reasons "$D/nul.log"); [ "$g" = 'bad 1\x00 2\x0d | exit 1' ] \
  && ok "log_reasons: a NUL and a carriage return are shown as \\xNN, not dropped" || bad "log_reasons: nul: $(one "$g")"
printf '%s\n' "difftest: corpus: excluded by tests/MANIFEST: x.c: no licence" "FAILED: configure" "# build details" "Error: missing toolchain" > "$D/c.log"
g=$(log_reasons "$D/c.log" '^difftest: corpus: excluded by tests/MANIFEST: ')
[ "$g" = "FAILED: configure | # build details | Error: missing toolchain" ] \
  && ok "log_reasons: only the lines DROP matches are left out" || bad "log_reasons: drop: got: $(one "$g")"
x=$(printf 'x%.0s' $(seq 1 1400))
printf '%s\n' "$x" > "$D/l1400.log"; printf '%s\n' "${x}y" > "$D/l1401.log"
printf 'case a.c\nreason caf\351\nexit 1\n' > "$D/latin1.log"
g=$(log_reasons "$D/latin1.log"); [ "$g" = 'case a.c | reason caf\xe9 | exit 1' ] \
  && ok "log_reasons: a byte that is not UTF-8 is shown as \\xNN, and its line kept" || bad "log_reasons: latin1: $(one "$g")"
g=$(printf 'FAIL x case caf\351.c\n' | as_text); [ "$g" = 'FAIL x case caf\xe9.c' ] \
  && ok "as_text: a FAIL line with a byte that is not UTF-8 becomes text, the byte shown" || bad "as_text: got: $(one "$g")"
g=$(log_reasons "$D/l1400.log"); [ "$g" = "$x" ] && ok "log_reasons: a log of exactly 1400 bytes is not cut" || bad "log_reasons: 1400: ${#g} bytes"
g=$(log_reasons "$D/l1401.log" '' shown.log); [ "$g" = "$x ... (cut; the whole log: shown.log)" ] \
  && ok "log_reasons: a longer one is cut at 1400, and says so and where the whole log is" || bad "log_reasons: 1401: ${g: -60}"
printf '%s\n' "${x:0:1397}éx" > "$D/utf.log"
g=$(log_reasons "$D/utf.log" '' shown.log); [ "$g" = "${x:0:1397} ... (cut; the whole log: shown.log)" ] \
  && ok "log_reasons: the cut does not split an escape" || bad "log_reasons: escape: ${g: -60}"
printf '%s\n' "${x:0:1394}éx" > "$D/utf2.log"
g=$(log_reasons "$D/utf2.log" '' shown.log); [ "$g" = "${x:0:1394}\\u00e9 ... (cut; the whole log: shown.log)" ] \
  && ok "log_reasons: an escape that fits is kept whole at the cut" || bad "log_reasons: escape kept: ${g: -60}"
printf '%s\n' "${x:0:1398}\\utils.c changed" > "$D/lit.log"
g=$(log_reasons "$D/lit.log" '' shown.log); [ "$g" = "${x:0:1398}\\u ... (cut; the whole log: shown.log)" ] \
  && ok "log_reasons: a literal backslash before the cut is kept" || bad "log_reasons: literal: ${g: -60}"
printf '%s\n' "${x:0:1396}$(printf '\360\237\230\200')x" > "$D/big-u.log"
g=$(log_reasons "$D/big-u.log" '' shown.log); [ "$g" = "${x:0:1396} ... (cut; the whole log: shown.log)" ] \
  && ok "log_reasons: a \\U escape the cut would split is left out whole" || bad "log_reasons: U: ${g: -60}"
{ echo "case 7 exit 1"; head -c 140000 /dev/zero | tr '\0' 'y'; echo; } > "$D/huge.log"
g=$(export c=1 t=1; log_reasons "$D/huge.log" '' shown.log)
[ "${g:0:16}" = "case 7 exit 1 | " ] && [ "${g: -36}" = " ... (cut; the whole log: shown.log)" ] && [ "${#g}" -le 1436 ] \
  && ok "log_reasons: a long log is cut and keeps its reason when the caller exports c and t" || bad "log_reasons: exported: ${#g} bytes, ${g:0:40}"
for loc in C en_US.iso88591 ja_JP.eucjp; do
  if [ "$loc" != C ] && ! locale -a 2>/dev/null | has -xF "$loc"; then
    echo "# as_text: the locale $loc is not installed here, so as_text is not run under it"; continue; fi
  g=$(printf 'FAIL x café € \360\237\230\200 caf\351\n' | LC_ALL=$loc as_text)
  [ "$g" = 'FAIL x caf\u00e9 \u20ac \U0001f600 caf\xe9' ] && [ -z "$(printf '%s' "$g" | LC_ALL=C tr -d '\000-\177')" ] \
    && ok "as_text: under LC_ALL=$loc, UTF-8 and other bytes become ASCII, each shown" || bad "as_text: $loc: $(one "$g")"
done
g=$(printf 'reason caf\303\251\n' > "$D/u8.log"; LC_ALL=C log_reasons "$D/u8.log")
[ "$g" = 'reason caf\u00e9' ] && ok "log_reasons: a UTF-8 character is shown, in any locale" || bad "log_reasons: u8: $(one "$g")"
: > "$D/empty.log"; g=$(log_reasons "$D/empty.log"); [ "$g" = "the log $D/empty.log has no line to report" ] \
  && ok "log_reasons: an empty log says so" || bad "log_reasons: empty: $(one "$g")"
g=$(log_reasons "$D/c.log" '.'); [ "$g" = "the log $D/c.log has no line to report" ] \
  && ok "log_reasons: a log whose every line DROP matches says so" || bad "log_reasons: all dropped: $(one "$g")"
g=$(log_reasons "$D/none.log"); [ "$g" = "the log $D/none.log is missing or cannot be read" ] \
  && ok "log_reasons: a missing log says so" || bad "log_reasons: missing: $(one "$g")"
g=$(log_reasons "$D"); [ "$g" = "the log $D is missing or cannot be read" ] \
  && ok "log_reasons: a directory is not read as an empty log" || bad "log_reasons: directory: $(one "$g")"

# --- A pinned file changed by the build.
# The fixture is a new regular file (cat, never a copy of a link), so the
# append below changes only it (PR 50's fourth review).
newdir pinned; mkdir "$D/expat-2.6.4"
pc="$root/.cache/bench/expat/unpacked/expat-2.6.4/configure"
if [ -f "$pc" ] && [ ! -L "$pc" ] && cat -- "$pc" > "$D/expat-2.6.4/configure" && [ ! -L "$D/expat-2.6.4/configure" ]; then
  pinned_unchanged "same" "$D/expat-2.6.4/configure" expat-2.6.4/configure; expect pass "pinned_unchanged: the pinned configure passes"
  echo "# regenerated" >> "$D/expat-2.6.4/configure"
  pinned_unchanged "changed" "$D/expat-2.6.4/configure" expat-2.6.4/configure; expect fail "pinned_unchanged: a regenerated configure fails"
else
  printf '#!/bin/sh\n' > "$D/configure"
  pinned_unchanged "changed" "$D/configure" expat-2.6.4/configure; expect fail "pinned_unchanged: a configure that is not the pinned one fails"
fi

# --- A hanging demo fails, within its timeout.
printf '#!/usr/bin/env bash\nsleep 30\n' > "$out/hang.sh"; chmod +x "$out/hang.sh"
DEMO_TIMEOUT=1 demo_output "hang" "$out/hang.sh" "$out/hang.out"
case $verdict in "fail: hang: demo timed out"*) ok "demo_output: a demo that hangs fails after its timeout" ;; *) bad "demo_output: hang: $verdict" ;; esac
verdict=""

# --- The pinned inputs verify against the checked-in manifest only.
newdir fake; fk=$D; newdir fakecache; fcache=$D
mkdir -p "$fk/src/zlib-1.3.1"; echo 'int tampered;' > "$fk/src/zlib-1.3.1/zlib.h"
tar -C "$fk/src" -czf "$fk/zlib-1.3.1.tar.gz" zlib-1.3.1
sum=$(sha256sum "$fk/zlib-1.3.1.tar.gz" | cut -d' ' -f1)
printf '[zlib]\nkind: bench\nupstream: x\nrevision: x\nlicence: x\nlicence-evidence: x\nredistributed: x\nused-by: x\nfetch: %s zlib-1.3.1.tar.gz https://invalid.example/zlib.tar.gz\nunpack: zlib-1.3.1.tar.gz\n' "$sum" > "$fk/MANIFEST"
mkdir -p "$fcache/zlib/unpacked"; cp "$fk/zlib-1.3.1.tar.gz" "$fcache/zlib/"
tar -C "$fcache/zlib/unpacked" -xzf "$fk/zlib-1.3.1.tar.gz"
if BENCH_CACHE="$fcache" BENCH_MANIFEST="$fk/MANIFEST" "$root/bench/fetch.sh" --verify-only --kind=bench zlib > /dev/null 2>&1; then
  if BENCH_MANIFEST="$fk/MANIFEST" verify_record zlib "$fcache" > "$out/vr-zlib.log" 2>&1; then
    bad "verify_record follows BENCH_MANIFEST: a tampered tree verifies"
  elif grep -q "kind mismatch" "$out/vr-zlib.log"; then
    bad "verify_record zlib: refused for its kind, not its contents (zlib is kind bench): $(tail -1 "$out/vr-zlib.log")"
  else ok "verify_record checks against tests/MANIFEST, not BENCH_MANIFEST (a tampered tree is refused, for its contents)"; fi
else bad "the overriding manifest's control: fetch.sh does not accept the fake tree"; fi
# Its positive control: the real pinned zlib, where a verified cache is at
# hand (BENCH_CACHE holding it); else said so.
if [ -n "${BENCH_CACHE:-}" ] && [ -d "$BENCH_CACHE/zlib/unpacked" ] \
   && "$root/bench/fetch.sh" --verify-only --kind=bench zlib > /dev/null 2>&1; then
  if verify_record zlib "$BENCH_CACHE" > "$out/vr-zlib-ok.log" 2>&1; then
    ok "verify_record zlib: the pinned zlib (kind bench) verifies"
  else bad "verify_record zlib: the pinned, verified zlib is refused: $(tail -1 "$out/vr-zlib-ok.log")"; fi
else echo "note: no verified zlib in BENCH_CACHE; verify_record's positive control not run"; fi

# --- Required parts that do not run are failures.
all="autoconf,cmake,meson,expat,zlib,inih"
BUILD_SYSTEMS_SKIP=$all "$here/run.sh" "$cc" "$out/r1" > "$out/r1.log" 2>&1; rc=$?
[ "$rc" -eq 0 ] && [ "$(grep -c '^SKIP ' "$out/r1.log")" -eq 6 ] && ok "run.sh: parts not run are skips when nothing is required" \
  || bad "run.sh: nothing required: exit $rc, $(grep -c '^SKIP ' "$out/r1.log") skips"
BUILD_SYSTEMS_REQUIRE=toy BUILD_SYSTEMS_SKIP=$all "$here/run.sh" "$cc" "$out/r2" > "$out/r2.log" 2>&1; rc=$?
[ "$rc" -ne 0 ] && [ "$(grep -c '^FAIL .*required' "$out/r2.log")" -eq 3 ] && [ "$(grep -c '^SKIP ' "$out/r2.log")" -eq 3 ] \
  && ok "run.sh: BUILD_SYSTEMS_REQUIRE=toy fails the three toy projects when they do not run" \
  || bad "run.sh: REQUIRE=toy: exit $rc, $(grep -c '^FAIL' "$out/r2.log") failures"
newdir emptycache
BUILD_SYSTEMS_REQUIRE=real BUILD_SYSTEMS_SKIP=autoconf,cmake,meson BENCH_CACHE="$D" \
  "$here/run.sh" "$cc" "$out/r3" > "$out/r3.log" 2>&1; rc=$?
[ "$rc" -ne 0 ] && [ "$(grep -c '^FAIL .*required' "$out/r3.log")" -eq 3 ] \
  && ok "run.sh: BUILD_SYSTEMS_REQUIRE=real fails the pinned projects when they are not fetched" \
  || bad "run.sh: REQUIRE=real: exit $rc: $(grep '^FAIL\|^SKIP' "$out/r3.log" | head -3 | tr '\n' ' ')"

finish_results build-systems-selftest "$outdir"
