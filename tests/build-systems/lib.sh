# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
#
# Helpers of tests/build-systems/run.sh, sourced by it and by
# tests/build-systems/selftest.sh (which tests them). The caller sets
# `here` (this directory), `root` (the repository) and `cc` (lean-cc),
# and defines `pass`, `fail` and `note`.
#
# Deletion (PR 50's first and second reviews): nothing a caller supplies
# is ever deleted or emptied. The only directories these scripts may
# delete are the ones they made with mktemp -d in the same run
# (make_scratch, recorded in `created`), and only through remove_created,
# which refuses any other path.

wrap="$here/lean-cc-wrap.sh"
# The parts of the harness, and which are toy projects or pinned ones.
toy_parts="autoconf cmake meson"
real_parts="expat zlib inih"

# in_list WORD LIST: is WORD a word of the comma- or space-separated LIST?
in_list() { [[ " ${2//,/ } " == *" $1 "* ]]; }

# skip PART MESSAGE: a part that does not run. Under BUILD_SYSTEMS_REQUIRE
# (`toy`, `real`, or both), a required part that does not run is a
# failure, not a skip: CI requires the toy projects, the nightly job both.
skip() {
  local part=$1 msg=$2 req=${BUILD_SYSTEMS_REQUIRE:-}
  if { in_list "$part" "$toy_parts" && in_list toy "$req"; } || { in_list "$part" "$real_parts" && in_list real "$req"; }; then
    fail "$msg; required (BUILD_SYSTEMS_REQUIRE=$req), so this is a failure"
  else echo "SKIP $msg"; fi
}

# skipped PART: is PART listed in BUILD_SYSTEMS_SKIP (a local choice)?
skipped() { in_list "$1" "${BUILD_SYSTEMS_SKIP:-}"; }

# The directories made by make_scratch in this run.
created=()

# make_scratch PARENT NAME: a new directory PARENT/NAME.XXXXXX (mktemp
# -d), recorded in `created`; its path in SCRATCH.
make_scratch() {
  SCRATCH=$(mktemp -d "$1/$2.XXXXXX") || return 1
  created+=("$SCRATCH")
}

# remove_created PATH: delete PATH, only if it is, as given, a directory
# make_scratch made in this run (and not a symbolic link); refused
# (returns 1, deletes nothing) otherwise. The one deletion helper.
remove_created() {
  local p=$1 c
  for c in "${created[@]}"; do
    if [ "$p" = "$c" ] && [ -d "$p" ] && ! [ -L "$p" ]; then rm -rf -- "$p"; return; fi
  done
  echo "build-systems: refusing to delete $p, which this run did not create" >&2
  return 1
}

# prepare_outdir DIR: DIR, which must not exist (it is created) or be an
# empty real directory; never deleted or emptied. Trailing slashes are
# stripped first (`DIR/` of a symbolic link would name its target), and
# the parent is resolved with realpath -e. A symbolic link, a file, a
# non-empty directory or a missing parent is refused (returns 1). The
# resolved path is in OUTDIR_RESOLVED.
prepare_outdir() {
  local d=$1 parent base listing
  while [ "${#d}" -gt 1 ] && [ "${d%/}" != "$d" ]; do d=${d%/}; done
  if [ -z "$d" ] || [ "$d" = / ]; then echo "build-systems: refusing OUTDIR '$1'" >&2; return 1; fi
  parent=$(dirname -- "$d"); base=$(basename -- "$d")
  if ! parent=$(realpath -e -- "$parent"); then echo "build-systems: the parent of OUTDIR $1 does not exist" >&2; return 1; fi
  d="$parent/$base"
  if [ -e "$d" ] || [ -L "$d" ]; then
    if ! { [ -d "$d" ] && [ ! -L "$d" ]; }; then echo "build-systems: OUTDIR $1 is not a real directory; refusing it" >&2; return 1; fi
    # Emptiness is shown, not assumed: a directory that cannot be listed
    # (no read or search permission, or ls failing) is refused (PR 50's
    # third review).
    if ! { [ -r "$d" ] && [ -x "$d" ]; } || ! listing=$(ls -A -- "$d") || [ -n "$listing" ]; then
      echo "build-systems: OUTDIR $1 is not shown to be empty (not empty, or not listable); refusing it (nothing is deleted)" >&2; return 1; fi
  else
    mkdir -- "$d" || return 1
  fi
  OUTDIR_RESOLVED=$d
}

# new_invocations PARENT NAME: a fresh directory for the wrapper's records
# (make_scratch), made the current one (LEANCC_INVOCATIONS).
new_invocations() { make_scratch "$1" "$2" && export LEANCC_INVOCATIONS=$SCRATCH; }

q="'"
# (A source path may contain spaces: PR 50's third review.)
# The lean-cc lines a clean failure may have: the summary of a slice
# rejection, -fsyntax-only's count, a frontend rejection, a refused
# option with its reason, and notes.
clean_line="^lean-cc: note: |^lean-cc: .+: outside the first slice \\([0-9]+ reasons? above\\)$|^lean-cc: .+: rejected by lean-c-frontend$|^lean-cc: [0-9]+ of [0-9]+ C inputs? rejected$|^lean-cc: ${q}[^${q}]+${q} is not supported[: ]|^lean-cc: unsupported option ${q}[^${q}]+${q} \\("
rejection_line="^lean-cc: .+: outside the first slice \\(|^lean-cc: .+: rejected by lean-c-frontend$|^lean-cc: ${q}[^${q}]+${q} is not supported[: ]|^lean-cc: unsupported option ${q}[^${q}]+${q} \\("
# Lines that are a bug of lean-cc, or a failure of its infrastructure
# (the external preprocessor stopped, crashed or could not be probed;
# the host gcc failing a query), wherever they appear and whatever the
# exit status (PR 50's second review): never a rejection. That includes
# a host tool's crash or signal, which lean-cc reports with its own exit
# status 1 (PR 50's third review).
bug_line="internal compiler error|a bug (in|of) lean-cc|this is a bug|uncaught exception|PANIC|\\[(cpp\\.(failed|probe|target|compiler|dialect|diagnostic-limit|output-limit)|internal\\.[a-z0-9.-]+)\\]|preprocessor probe failed|the host gcc failed to answer|^lean-cc: '[^']+' failed with exit status ([02-9]|[1-9][0-9]+)$"
# A host tool (the assembler, the linker through gcc) failing normally:
# status 1, as a link with an undefined symbol does. Any other status is
# a crash or a signal of the tool (bug_line; PR 50's third review).
host_fail_line="^lean-cc: '[^']+' failed with exit status 1$"
# The reasons a configure probe may fail with, besides a clean rejection:
# a host tool's status 1, and gcc's answer to an invocation without input
# (CMake's compiler identification runs the compiler with no argument).
probe_fail_line="$host_fail_line|^lean-cc: no input files$"
# The intake's reason ids, and any diagnostic id.
intake_id='\[(slice1|bounds1|names1|typed1|scoped1)\.[a-z0-9.-]*\]'
diag_id='\[[a-z0-9]+\.[a-z0-9.-]+\]$'

# record_problem REC MODE ALLOW: why the failing (status 1) record REC is
# not a clean rejection in MODE build, if it is not; empty if it is. Each
# record is judged with its own diagnostics (PR 50's second review): its
# slice summaries' reason counts add up to its intake-id errors, a
# frontend rejection has a frontend error with its id, and with ALLOW (a
# regex) every rejection line matches it.
record_problem() {
  local r=$1 allow=$3 err="$1.err" want have
  if ! grep -qE "$rejection_line" "$err"; then echo "failed with no rejection: $(grep -m1 . "$err")"; return; fi
  if grep -E '^lean-cc: ' "$err" | grep -qvE "$clean_line"; then grep -E '^lean-cc: ' "$err" | grep -vE "$clean_line" | head -1; return; fi
  want=$(grep -oE "outside the first slice \\([0-9]+ reasons? above\\)" "$err" | grep -oE '[0-9]+' | awk '{s+=$1} END{print s+0}')
  have=$(grep -E ": error: .*$intake_id\$" "$err" | grep -c .)
  [ "$want" -eq "$have" ] || { echo "its slice summaries count $want reasons, but it reports $have"; return; }
  if grep -qE '^lean-cc: .+: rejected by lean-c-frontend$' "$err" \
     && ! grep -E ": error: .*$diag_id" "$err" | grep -qvE "$intake_id\$"; then
    echo "a frontend rejection without the frontend's error"; return; fi
  if [ -n "$allow" ] && grep -E "$rejection_line" "$err" | grep -qvE "$allow"; then
    echo "an unexpected rejection: $(grep -E "$rejection_line" "$err" | grep -vE "$allow" | head -1)"; return; fi
}

# check_invocations NAME DIR MODE [ALLOW]: judge every invocation the
# wrapper recorded in DIR. An exit status other than 0 and 1, a record
# without a status (killed), and a bug or infrastructure diagnostic
# (bug_line) are failures in every MODE, and so is a status 1 without a
# recognised reason (PR 50's third review): every failing invocation must
# be a clean rejection (record_problem, with ALLOW), or, in MODE
# `configure` only (probes that may fail for their own reasons, such as a
# missing function), a probe's failure (probe_fail_line) with no other
# lean-cc line. Sets CI_TOTAL,
# CI_FAILED (status 1) and CI_BAD (the failures); returns 1 if any.
check_invocations() {
  local name=$1 dir=$2 mode=$3 allow=${4:-} rc r err p
  CI_TOTAL=0; CI_FAILED=0; CI_BAD=""
  for r in "$dir"/inv.*; do
    case $r in *.args|*.err|*.rc|*.cwd) continue ;; esac
    [ -e "$r" ] || continue
    CI_TOTAL=$((CI_TOTAL+1)); err="$r.err"
    if ! [ -f "$r.rc" ]; then CI_BAD="$CI_BAD; $(basename "$r"): killed (no exit status)"; continue; fi
    rc=$(cat "$r.rc")
    if grep -qE "$bug_line" "$err" 2>/dev/null; then CI_BAD="$CI_BAD; $(basename "$r"): $(grep -m1 -E "$bug_line" "$err")"; continue; fi
    case $rc in
      0) ;;
      1) CI_FAILED=$((CI_FAILED+1))
         if [ "$mode" = configure ] && ! grep -qE "$rejection_line" "$err" && grep -qE "$probe_fail_line" "$err" \
            && ! grep -E '^lean-cc: ' "$err" | grep -qvE "$clean_line|$probe_fail_line"; then
           :  # a probe that failed at its link, or ran without input
         else
           p=$(record_problem "$r" "$mode" "$allow")
           [ -z "$p" ] || CI_BAD="$CI_BAD; $(basename "$r"): $p"
         fi ;;
      *) CI_BAD="$CI_BAD; $(basename "$r"): exit status $rc (a crash, a signal or an internal error): $(grep -m1 . "$err")" ;;
    esac
  done
  [ -z "$CI_BAD" ]
}

# configure_ok NAME DIR: no invocation recorded in DIR (a configure or
# setup step) crashed or reported a bug or an infrastructure failure.
configure_ok() {
  if check_invocations "$1" "$2" configure; then pass "$1: no lean-cc invocation crashed ($CI_TOTAL invocations, $CI_FAILED failed probes)"
  else fail "$1: ${CI_BAD#; }"; fi
}

# build_ok NAME DIR: after a successful build, every invocation recorded
# in DIR succeeded, with no bug or infrastructure diagnostic (PR 50's
# second review: a PANIC in a compile that exits 0 is a failure).
build_ok() {
  if check_invocations "$1" "$2" build && [ "$CI_FAILED" -eq 0 ] && [ "$CI_TOTAL" -gt 0 ]; then
    pass "$1: every lean-cc invocation succeeded cleanly ($CI_TOTAL invocations)"
  elif [ "$CI_TOTAL" -eq 0 ]; then fail "$1: no lean-cc invocation was recorded"
  else fail "$1: ${CI_BAD#; }${CI_BAD:+; }$CI_FAILED invocations failed"; fi
}

# probe_reached_linker NAME DIR SYMBOL: some recorded invocation in DIR
# failed (status 1) at the link, on SYMBOL undefined: the negative probe
# compiled and was refused by the linker, not by the compiler (PR 50's
# second review).
probe_reached_linker() {
  local r ok=0
  for r in "$2"/inv.*.err; do
    [ -e "$r" ] || continue
    [ "$(cat "${r%.err}.rc" 2>/dev/null)" = 1 ] && grep -q "undefined reference to .$3'" "$r" && ok=1
  done
  [ "$ok" -eq 1 ] && pass "$1: the probe for $3 compiled and failed at the link (undefined reference)" \
    || fail "$1: no probe for $3 reached the linker"
}

# clean_failure NAME DIR BUILD-RC [ALLOW]: a failed build is clean: the
# build tool was not stopped by a timeout or a signal (BUILD-RC 124, or
# above 128), and every lean-cc invocation recorded in DIR succeeded or
# failed cleanly (check_invocations, MODE build, with ALLOW), at least
# one of them failing. The reasons are summarised. Sets CF_REFUSED.
clean_failure() {
  local name=$1 dir=$2 brc=$3 allow=${4:-} all units feunits ids feids
  CF_REFUSED=""
  make_scratch "$dir" all; all="$SCRATCH/all.err"
  cat "$dir"/inv.*.err > "$all" 2>/dev/null || : > "$all"
  if [ "$brc" -eq 124 ] || [ "$brc" -gt 128 ]; then fail "$name: the build was stopped (exit status $brc: a timeout or a signal)"; return; fi
  if ! check_invocations "$name" "$dir" build "$allow"; then fail "$name: ${CI_BAD#; }"; return; fi
  if [ "$CI_FAILED" -eq 0 ]; then fail "$name: the build failed (exit status $brc) with no failing lean-cc invocation"; return; fi
  units=$(grep -cE "^lean-cc: .+: outside the first slice \(" "$all")
  feunits=$(grep -cE "^lean-cc: .+: rejected by lean-c-frontend$" "$all")
  CF_REFUSED=$(grep -oE "^lean-cc: '[^']+' is not supported|^lean-cc: unsupported option '[^']+'" "$all" \
    | sed -e "s/^lean-cc: unsupported option '//" -e "s/^lean-cc: '//" -e "s/'.*//" | sort -u | tr '\n' ' ')
  summary() { sort | uniq -c | sort -rn | awk '{printf "%s%s(%s)", (NR>1?" ":""), $2, $1}'; }
  ids=$(grep -oE "$intake_id" "$all" | summary)
  feids=$(grep -E ": error: .*$diag_id" "$all" | grep -oE "$diag_id" | grep -vE "^$intake_id\$" | summary)
  pass "$name: fails cleanly ($CI_FAILED of $CI_TOTAL lean-cc invocations rejected: $units units outside the slice, $feunits rejected by lean-c-frontend${CF_REFUSED:+; options refused: $CF_REFUSED})"
  [ -z "$ids" ] || note "$name: the slice's reasons: $ids"
  [ -z "$feids" ] || note "$name: lean-c-frontend's errors: $feids"
}

# produced_by_lean DIR...: the real paths of the outputs (-o, with -c or
# -S) of the invocations recorded in the DIRs that exited 0, one per
# line, resolved against each invocation's working directory.
produced_by_lean() {
  local dir r a prev o c cwd
  for dir in "$@"; do
    for r in "$dir"/inv.*.args; do
      [ -e "$r" ] || continue
      r=${r%.args}
      [ "$(cat "$r.rc" 2>/dev/null)" = 0 ] || continue
      cwd=$(cat "$r.cwd" 2>/dev/null) || continue
      o=""; c=0; prev=""
      while IFS= read -r -d '' a; do
        [ "$prev" = -o ] && o=$a
        case $a in -c|-S) c=1 ;; -o) ;; -o*) o=${a#-o} ;; esac
        prev=$a
      done < "$r.args"
      [ "$c" -eq 1 ] && [ -n "$o" ] || continue
      case $o in /*) ;; *) o="$cwd/$o" ;; esac
      realpath -m -- "$o"
    done
  done
}

# objects_by_lean NAME TREE MIN DIR...: every object under TREE (*.o,
# under .libs too) was compiled by lean-cc, shown positively (PR 50's
# second review): it is the output of an invocation recorded in one of
# the DIRs that exited 0, and it carries the verified backend's section
# anchors (`__vcc_` symbols). At least MIN objects (the expected count,
# or 1 after a successful build).
objects_by_lean() {
  local name=$1 tree=$2 min=$3; shift 3
  local made o n=0 bad="" list=""
  made=$(produced_by_lean "$@")
  while IFS= read -r o; do
    n=$((n+1)); list="$list ${o#"$tree"/}"
    if ! grep -qxF -- "$(realpath -m -- "$o")" <<< "$made"; then bad="$bad ${o#"$tree"/}(not an output of lean-cc)"
    elif ! nm -- "$o" 2>/dev/null | grep -q ' __vcc_'; then bad="$bad ${o#"$tree"/}(no __vcc_ anchors)"; fi
  done < <(find "$tree" -name '*.o' -type f | sort)
  if [ -n "$bad" ]; then fail "$name: objects not shown to be lean-cc's:$bad"
  elif [ "$n" -lt "$min" ]; then fail "$name: $n objects in the build tree, expected at least $min"
  else pass "$name: every object in the build tree is lean-cc's ($n:$list)"; fi
}

# demo_output NAME EXE OUTFILE: EXE prints the expected text, within
# DEMO_TIMEOUT seconds (default 30), so a miscompiled loop fails rather
# than hangs the suite.
demo_output() {
  local rc
  timeout "${DEMO_TIMEOUT:-30}" "$2" > "$3" 2>&1; rc=$?
  if [ "$rc" -eq 124 ]; then fail "$1: demo timed out after ${DEMO_TIMEOUT:-30}s"
  elif [ "$rc" -eq 0 ] && cmp -s "$3" "$here/common/demo.expected"; then pass "$1: demo prints the expected text"
  else fail "$1: demo output differs (exit $rc): $(head -3 "$3")"; fi
}

# verify_record NAME CACHE: the record NAME in CACHE (a private snapshot
# of BENCH_CACHE's, so that what is verified is what is built: PR 50's
# third review) verifies against the checked-in tests/MANIFEST, whatever
# BENCH_MANIFEST says: these inputs are executed.
verify_record() {
  BENCH_CACHE="$2" BENCH_MANIFEST="$root/tests/MANIFEST" "$root/bench/fetch.sh" --verify-only --kind=tool "$1"
}

# rebuilt_after NAME TREE STAMP MIN: every object under TREE is newer
# than STAMP (each includes the touched header), at least MIN of them.
rebuilt_after() {
  local o n=0 old=""
  while IFS= read -r o; do n=$((n+1)); [ "$o" -nt "$3" ] || old="$old ${o#"$2"/}"; done < <(find "$2" -name '*.o' -type f | sort)
  if [ -n "$old" ]; then fail "$1: not rebuilt after mini.h changed:$old"
  elif [ "$n" -lt "$4" ]; then fail "$1: $n objects, expected $4"
  else pass "$1: touching mini.h rebuilds every object that includes it ($n)"; fi
}

# pinned_unchanged NAME FILE REL: FILE still has the checksum
# tests/MANIFEST selects for REL (a pinned input the build must not
# regenerate; PR 50's second review).
pinned_unchanged() {
  local want have
  want=$(awk -v p="$3" '$1 == "select:" && $3 == p {print $2}' "$root/tests/MANIFEST" | head -1)
  have=$(sha256sum -- "$2" 2>/dev/null | cut -d' ' -f1)
  if [ -n "$want" ] && [ "$want" = "$have" ]; then pass "$1: $3 is still the pinned file"
  else fail "$1: $3 changed during the build (sha256 ${have:-missing}, pinned ${want:-none})"; fi
}
