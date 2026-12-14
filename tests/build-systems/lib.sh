# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# Helpers of tests/build-systems/run.sh, sourced by it and by
# tests/build-systems/selftest.sh (which tests them). The caller sets
# `here` (this directory), `root` (the repository), `cc` (lean-cc) and
# `out` (the output directory), and defines `pass`, `fail` and `note`.

wrap="$here/lean-cc-wrap.sh"
# The parts of the harness, and which are toy projects or pinned ones.
toy_parts="autoconf cmake meson"
real_parts="expat zlib inih"

# in_list WORD LIST: is WORD a word of the comma- or space-separated LIST?
in_list() { [[ " ${2//,/ } " == *" $1 "* ]]; }

# skip PART MESSAGE: a part that does not run. Under BUILD_SYSTEMS_REQUIRE
# (`toy`, `real`, or both), a required part that does not run is a
# failure, not a skip (PR 50's first review): CI requires the toy
# projects, the nightly job both.
skip() {
  local part=$1 msg=$2 req=${BUILD_SYSTEMS_REQUIRE:-}
  if { in_list "$part" "$toy_parts" && in_list toy "$req"; } || { in_list "$part" "$real_parts" && in_list real "$req"; }; then
    fail "$msg; required (BUILD_SYSTEMS_REQUIRE=$req), so this is a failure"
  else echo "SKIP $msg"; fi
}

# skipped PART: is PART listed in BUILD_SYSTEMS_SKIP (a local choice)?
skipped() { in_list "$1" "${BUILD_SYSTEMS_SKIP:-}"; }

# The marker of an output directory this harness made.
out_marker=".lean-cc-build-systems-output"

# prepare_outdir DIR: make DIR the harness's empty output directory. DIR
# may not exist yet, may be empty, or may be one this harness made (it
# has the marker), which is emptied. Anything else (a file, a symbolic
# link, a directory with other contents) is refused, and nothing is
# deleted (PR 50's first review). Returns 1 when refused.
prepare_outdir() {
  local d=$1
  if [ -L "$d" ] || { [ -e "$d" ] && ! [ -d "$d" ]; }; then
    echo "build-systems: $d is not a directory this harness made; refusing to use it" >&2; return 1; fi
  if [ -d "$d" ] && [ -n "$(ls -A "$d")" ]; then
    if [ -f "$d/$out_marker" ] && ! [ -L "$d/$out_marker" ]; then rm -rf "$d" || return 1
    else echo "build-systems: $d is not empty and was not made by this harness (no $out_marker); refusing to delete it" >&2; return 1; fi
  fi
  mkdir -p "$d" && : > "$d/$out_marker"
}

# new_invocations DIR: a fresh directory for the wrapper's records, made
# the current one (LEANCC_INVOCATIONS).
new_invocations() { rm -rf "$1"; mkdir -p "$1"; export LEANCC_INVOCATIONS=$1; }

# The lean-cc lines a clean failure may have: the summary of a slice
# rejection, -fsyntax-only's count, a frontend rejection, a refused
# option with its reason, and notes.
clean_line='^lean-cc: note: |^lean-cc: [^ ]+: outside the first slice \([0-9]+ reasons? above\)$|^lean-cc: [^ ]+: rejected by lean-c-frontend$|^lean-cc: [0-9]+ of [0-9]+ C inputs? rejected$|^lean-cc: '"'"'[^'"'"']+'"'"' is not supported[: ]|^lean-cc: unsupported option '"'"'[^'"'"']+'"'"' \('
rejection_line='^lean-cc: [^ ]+: outside the first slice \(|^lean-cc: [^ ]+: rejected by lean-c-frontend$|^lean-cc: '"'"'[^'"'"']+'"'"' is not supported[: ]|^lean-cc: unsupported option '"'"'[^'"'"']+'"'"' \('
# Lines that are a bug of lean-cc wherever they appear.
bug_line='internal compiler error|a bug (in|of) lean-cc|this is a bug|uncaught exception|PANIC'

# check_invocations NAME DIR MODE: judge every invocation the wrapper
# recorded in DIR. An exit status other than 0 and 1 (a crash, a signal,
# an internal error's status), a record without a status (killed), and a
# diagnostic that is a bug of lean-cc, are failures in every MODE. In
# MODE `build`, every failing invocation (status 1) must also be a clean
# rejection (a line of `rejection_line`), and every lean-cc line of it one
# of `clean_line`. In MODE `configure` (probes that may fail for their
# own reasons, such as a missing function) status 1 needs no rejection.
# Sets CI_TOTAL, CI_FAILED (status 1) and CI_BAD (the failures, a text);
# returns 1 when there is one.
check_invocations() {
  local name=$1 dir=$2 mode=$3 rc r err
  CI_TOTAL=0; CI_FAILED=0; CI_BAD=""
  for r in "$dir"/inv.*; do
    case $r in *.args|*.err|*.rc) continue ;; esac
    [ -e "$r" ] || continue
    CI_TOTAL=$((CI_TOTAL+1)); err="$r.err"
    if ! [ -f "$r.rc" ]; then CI_BAD="$CI_BAD; $(basename "$r"): killed (no exit status)"; continue; fi
    rc=$(cat "$r.rc")
    if grep -qE "$bug_line" "$err" 2>/dev/null; then CI_BAD="$CI_BAD; $(basename "$r"): $(grep -m1 -E "$bug_line" "$err")"; continue; fi
    case $rc in
      0) ;;
      1) CI_FAILED=$((CI_FAILED+1))
         if [ "$mode" = build ]; then
           if ! grep -qE "$rejection_line" "$err"; then CI_BAD="$CI_BAD; $(basename "$r"): failed with no rejection: $(grep -m1 . "$err")"
           elif grep -E '^lean-cc: ' "$err" | grep -qvE "$clean_line"; then
             CI_BAD="$CI_BAD; $(basename "$r"): $(grep -E '^lean-cc: ' "$err" | grep -vE "$clean_line" | head -1)"; fi
         fi ;;
      *) CI_BAD="$CI_BAD; $(basename "$r"): exit status $rc (a crash, a signal or an internal error): $(grep -m1 . "$err")" ;;
    esac
  done
  [ -z "$CI_BAD" ]
}

# configure_ok NAME DIR: no invocation recorded in DIR (a configure or
# setup step) crashed or reported a bug of lean-cc.
configure_ok() {
  if check_invocations "$1" "$2" configure; then pass "$1: no lean-cc invocation crashed ($CI_TOTAL invocations, $CI_FAILED failed probes)"
  else fail "$1: ${CI_BAD#; }"; fi
}

# clean_failure NAME DIR BUILD-RC: a failed build is clean: the build tool
# was not stopped by a timeout or a signal (BUILD-RC 124, or above 128),
# and every lean-cc invocation recorded in DIR succeeded or failed
# cleanly (check_invocations, MODE build), at least one of them failing.
# The reasons are summarised, from every invocation's diagnostics. Sets
# CF_REFUSED (the refused options) and CF_UNITS.
clean_failure() {
  local name=$1 dir=$2 brc=$3 all="$2/all.err" units feunits ids feids
  CF_REFUSED=""; CF_UNITS=0
  cat "$dir"/inv.*.err > "$all" 2>/dev/null || : > "$all"
  if [ "$brc" -eq 124 ] || [ "$brc" -gt 128 ]; then fail "$name: the build was stopped (exit status $brc: a timeout or a signal)"; return; fi
  if ! check_invocations "$name" "$dir" build; then fail "$name: ${CI_BAD#; }"; return; fi
  if [ "$CI_FAILED" -eq 0 ]; then fail "$name: the build failed (exit status $brc) with no failing lean-cc invocation"; return; fi
  units=$(grep -cE "^lean-cc: [^ ]+: outside the first slice \(" "$all")
  feunits=$(grep -cE "^lean-cc: [^ ]+: rejected by lean-c-frontend$" "$all")
  CF_UNITS=$units
  CF_REFUSED=$(grep -oE "^lean-cc: '[^']+' is not supported|^lean-cc: unsupported option '[^']+'" "$all" \
    | sed -e "s/^lean-cc: unsupported option '//" -e "s/^lean-cc: '//" -e "s/'.*//" | sort -u | tr '\n' ' ')
  summary() { sort | uniq -c | sort -rn | awk '{printf "%s%s(%s)", (NR>1?" ":""), $2, $1}'; }
  ids=$(grep -oE '\[(slice1|bounds1|names1|typed1|scoped1)\.[a-z0-9.-]*\]' "$all" | summary)
  feids=$(grep -E ': error: .*\[[a-z0-9]+\.[a-z0-9.-]+\]$' "$all" | grep -oE '\[[a-z0-9]+\.[a-z0-9.-]+\]$' \
    | grep -vE '^\[(slice1|bounds1|names1|typed1|scoped1)\.' | summary)
  if [ "$units" -gt 0 ] && [ -z "$ids" ]; then fail "$name: slice rejections without their reasons"
  elif [ "$feunits" -gt 0 ] && [ -z "$feids" ]; then fail "$name: frontend rejections without their diagnostics"
  else
    pass "$name: fails cleanly ($CI_FAILED of $CI_TOTAL lean-cc invocations rejected: $units units outside the slice, $feunits rejected by lean-c-frontend${CF_REFUSED:+; options refused: $CF_REFUSED})"
    [ -z "$ids" ] || note "$name: the slice's reasons: $ids"
    [ -z "$feids" ] || note "$name: lean-c-frontend's errors: $feids"
  fi
}

# objects_by_lean NAME DIR: every object under DIR (any *.o, *.lo's
# objects included, under .libs too) was compiled by lean-cc: none has
# the GCC .comment that every gcc object has (lean-cc's generated code
# has no .ident). Prints the count.
objects_by_lean() {
  local name=$1 d=$2 o n=0 bad=""
  while IFS= read -r o; do
    n=$((n+1))
    readelf -p .comment "$o" 2>/dev/null | grep -q "GCC:" && bad="$bad ${o#"$d"/}"
  done < <(find "$d" -name '*.o' -type f | sort)
  if [ -n "$bad" ]; then fail "$name: objects not compiled by lean-cc (a GCC .comment):$bad"
  else pass "$name: every object in the build tree is lean-cc's ($n objects)"; fi
}

# demo_output NAME EXE: EXE prints the expected text, within
# DEMO_TIMEOUT seconds (default 30), so a miscompiled loop fails rather
# than hangs the suite (PR 50's first review).
demo_output() {
  local rc
  timeout "${DEMO_TIMEOUT:-30}" "$2" > "$out/demo.out" 2>&1; rc=$?
  if [ "$rc" -eq 124 ]; then fail "$1: demo timed out after ${DEMO_TIMEOUT:-30}s"
  elif [ "$rc" -eq 0 ] && cmp -s "$out/demo.out" "$here/common/demo.expected"; then pass "$1: demo prints the expected text"
  else fail "$1: demo output differs (exit $rc): $(head -3 "$out/demo.out")"; fi
}

# verify_record NAME: the cached record NAME verifies against the
# checked-in tests/MANIFEST, whatever BENCH_MANIFEST says: these inputs
# are executed (PR 50's first review). The cache location stays
# BENCH_CACHE's.
verify_record() {
  BENCH_MANIFEST="$root/tests/MANIFEST" "$root/bench/fetch.sh" --verify-only --kind=tool "$1"
}
