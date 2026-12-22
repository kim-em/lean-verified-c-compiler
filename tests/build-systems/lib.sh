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

# has GREP-ARGS: grep -q of standard input that reads all of it (#58).
# Under pipefail, `PRODUCER | grep -q` fails with the producer's SIGPIPE
# (exit 141) when grep stops at a match while the producer still writes.
has() { local r; grep -q "$@"; r=$?; cat > /dev/null; return $r; }
wrap="$here/lean-cc-wrap.sh"
# The parts of the harness, and which are toy projects or pinned ones.
toy_parts="autoconf cmake meson"
real_parts="expat zlib inih"

# in_list WORD LIST: is WORD a word of the comma- or space-separated LIST?
in_list() { [[ " ${2//,/ } " == *" $1 "* ]]; }

# skip PART MESSAGE: a part that does not run. Under BUILD_SYSTEMS_REQUIRE
# (`toy`, `real`, or both), a required part that does not run is a
# failure, not a skip: nightly.yml's long job requires both (toy alone is a
# supported local setting).
skip() {
  local part=$1 msg=$2 req=${BUILD_SYSTEMS_REQUIRE:-}
  if { in_list "$part" "$toy_parts" && in_list toy "$req"; } || { in_list "$part" "$real_parts" && in_list real "$req"; }; then
    fail "$msg; required (BUILD_SYSTEMS_REQUIRE=$req), so this is a failure"
  else bs_tally; echo "SKIP ${msg//$'\n'/ }"; fi
}

# skipped PART: is PART listed in BUILD_SYSTEMS_SKIP (a local choice)?
skipped() { in_list "$1" "${BUILD_SYSTEMS_SKIP:-}"; }

# The directories made by make_scratch in this run.
# Their device:inode, as made, in created_ids.
created=(); created_ids=()

# make_scratch PARENT NAME: a new directory PARENT/NAME.XXXXXX (mktemp
# -d), recorded in `created` with its device:inode; its path in SCRATCH.
make_scratch() {
  SCRATCH=$(mktemp -d "$1/$2.XXXXXX") || return 1
  created+=("$SCRATCH"); created_ids+=("$(stat -c %d:%i -- "$SCRATCH")")
}

# remove_created PATH: delete PATH, only if it is, as given, a directory
# make_scratch made in this run (and not a symbolic link), still the same
# directory (its device:inode as made: one put in its place is refused,
# PR 50's sixth review); refused (returns 1, deletes nothing) otherwise.
# The one deletion helper.
remove_created() {
  local p=$1 i
  for i in "${!created[@]}"; do
    if [ "$p" = "${created[$i]}" ] && [ -d "$p" ] && ! [ -L "$p" ] \
       && [ "$(stat -c %d:%i -- "$p")" = "${created_ids[$i]}" ]; then rm -rf -- "$p"; return; fi
  done
  echo "build-systems: refusing to delete $p, which this run did not create" >&2
  return 1
}

# resolve_path PATH: PATH resolved with realpath -e, in RESOLVED, its bytes
# kept (command substitution would strip a trailing newline, so a `.` is
# printed after it); a missing path, or one that resolves to a name with a
# newline (through a link: PR 50's sixth review), is refused (returns 1).
resolve_path() {
  local r
  r=$(realpath -e -- "$1" && printf .) || return 1
  r=${r%.}; r=${r%$'\n'}
  case $r in *$'\n'*) echo "build-systems: $1 resolves to a path with a newline; refusing it" >&2; return 1 ;; esac
  RESOLVED=$r
}

# safe_chain DIR: every directory from / to DIR (resolved) is owned by
# this user or root, and is not writable by its group or others unless it
# is sticky (this harness's own rule for its fixtures; the driver checks
# no directory for other users, docs/DRIVER.md), so that no other user can
# replace an entry made in DIR (PR 50's sixth review).
safe_chain() {
  local d=$1 p="" part m u me
  me=$(id -u)
  local IFS=/
  for part in "" ${d#/}; do
    p="$p${part:+/$part}"; [ -n "$p" ] || p=/
    u=$(stat -c %u -- "$p") && m=$((8#$(stat -c %a -- "$p"))) || return 1
    if [ "$u" != "$me" ] && [ "$u" != 0 ]; then
      echo "build-systems: $p (in the workspace's parent $d) is owned by another user ($u); refusing it" >&2; return 1; fi
    if (( m & 8#022 )) && ! (( m & 8#1000 )); then
      echo "build-systems: $p (in the workspace's parent $d) is writable by its group or others and not sticky; refusing it (set TMPDIR to a private directory)" >&2; return 1; fi
    [ "$p" != / ] || p=""
  done
  return 0
}

# prepare_outdir DIR: DIR, which must not exist (it is created) or be an
# empty real directory; never deleted or emptied. Trailing slashes are
# stripped first (`DIR/` of a symbolic link would name its target), and
# the parent is resolved with realpath -e. A symbolic link, a file, a
# non-empty directory, a missing parent or a path with a newline is
# refused (returns 1). The resolved path is in OUTDIR_RESOLVED. Nothing is
# built in it: the harness builds in a private workspace (make_workspace)
# and copies its logs into OUTDIR at the end (publish_results).
prepare_outdir() {
  local d=$1 parent base listing
  # A newline in the path is refused before anything (command
  # substitution would strip a trailing one: PR 50's fifth review).
  case $d in *$'\n'*) echo "build-systems: refusing OUTDIR with a newline in its path" >&2; return 1 ;; esac
  while [ "${#d}" -gt 1 ] && [ "${d%/}" != "$d" ]; do d=${d%/}; done
  if [ -z "$d" ] || [ "$d" = / ]; then echo "build-systems: refusing OUTDIR '$1'" >&2; return 1; fi
  parent=$(dirname -- "$d"); base=$(basename -- "$d")
  if ! resolve_path "$parent"; then echo "build-systems: the parent of OUTDIR $1 does not exist, or is refused" >&2; return 1; fi
  parent=$RESOLVED
  d="$parent/$base"
  if [ -e "$d" ] || [ -L "$d" ]; then
    if ! { [ -d "$d" ] && [ ! -L "$d" ]; }; then echo "build-systems: OUTDIR $1 is not a real directory; refusing it" >&2; return 1; fi
    # Emptiness is shown, not assumed: a directory that cannot be listed
    # (no read or search permission, or find failing) is refused (PR 50's
    # third review), and each entry prints one `x`, whatever its name (a
    # name of newlines included: the fourth review).
    if ! { [ -r "$d" ] && [ -x "$d" ]; } || ! listing=$(find "$d" -mindepth 1 -maxdepth 1 -printf x) || [ -n "$listing" ]; then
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
# option with its reason (some text, not just the prefix: PR 50's fourth
# review), notes, and the driver's own refusals of a construct the frontend
# folds unchecked (a folded '%', an overflowing constant expression, a
# pointer's conversion to _Bool in a static initialiser: Driver/FoldedRem,
# Driver/Overflow, Driver/BoolInit, PR #53), which say they are outside
# the verified subset.
driver_refusal="^lean-cc: .+: .*outside the verified subset([ :;(]|$)"
clean_line="$driver_refusal|^lean-cc: note: |^lean-cc: .+: outside the slice \\([0-9]+ reasons? above\\)$|^lean-cc: .+: rejected by lean-c-frontend$|^lean-cc: [0-9]+ of [0-9]+ C inputs? rejected$|^lean-cc: ${q}[^${q}]+${q} is not supported:? +[^[:space:]]|^lean-cc: unsupported option ${q}[^${q}]+${q} \\([^[:space:])]"
rejection_line="$driver_refusal|^lean-cc: .+: outside the slice \\(|^lean-cc: .+: rejected by lean-c-frontend$|^lean-cc: ${q}[^${q}]+${q} is not supported:? +[^[:space:]]|^lean-cc: unsupported option ${q}[^${q}]+${q} \\([^[:space:])]"
# Lines that are a bug of lean-cc, or a failure of its infrastructure
# (the external preprocessor stopped, crashed or could not be probed;
# the host gcc failing a query), wherever they appear and whatever the
# exit status (PR 50's second review): never a rejection. That includes
# a host tool's crash or signal, which lean-cc reports with its own exit
# status 1 (PR 50's third review), and any crash or signal marker of a
# nested tool, such as collect2's for a crashed ld, which gcc reports
# with status 1 (crash_marker; PR 50's fourth review), and gcc's own report
# of a subprocess killed by a signal (`Killed signal terminated program
# collect2`: the sixth review).
# Make reports a recipe killed by a signal as `*** [TARGET] SIGNAL-TEXT`,
# and a shell's signal-encoded status (126 and above) as `Error N` (PR 50's
# fifth review).
make_signal="\\*\\*\\* \\[[^]]*\\] (Terminated|Killed|Interrupt|Hangup|Aborted|Quit|Alarm clock|Bus error|Illegal instruction|Floating point exception|Broken pipe|Trace/breakpoint trap|User defined signal [12]|CPU time limit exceeded|File size limit exceeded|Profiling timer expired|Segmentation fault)|\\*\\*\\* .*Error (12[6-9]|1[3-9][0-9]|2[0-9][0-9])( |$)"
crash_marker="signal terminated program|Killed signal|Segmentation fault|core dumped|terminated by signal|terminated with signal|collect2: fatal error: ld terminated|internal compiler error|Killed$|Aborted$|Bus error|$make_signal"
bug_line="$crash_marker|a bug (in|of) lean-cc|this is a bug|uncaught exception|PANIC|\\[(cpp\\.(failed|probe|target|compiler|dialect|diagnostic-limit|output-limit)|internal\\.[a-z0-9.-]+)\\]|preprocessor probe failed|the host gcc failed to answer|^lean-cc: '[^']+' failed with exit status ([02-9]|[1-9][0-9]+)$"
# A host tool (the assembler, the linker through gcc) failing normally:
# status 1, as a link with an undefined symbol does. Any other status is
# a crash or a signal of the tool (bug_line; PR 50's third review).
host_fail_line="^lean-cc: '[^']+' failed with exit status 1$"
# The reasons a configure probe may fail with, besides a clean rejection:
# a host tool's status 1, and gcc's answer to an invocation without input
# (CMake's compiler identification runs the compiler with no argument).
probe_fail_line="$host_fail_line|^lean-cc: no input files$"
# The intake's reason ids, and any diagnostic id.
intake_id='\[(slice|bounds|names|typed|scoped)\.[a-z0-9.-]*\]'
# An id shaped like an intake id but spelt otherwise ([slice1.stmt], the
# spelling before the milestone-4 rename, or [slicex.stmt]) is neither an
# intake id nor a frontend's: a record with one is no clean rejection.
intake_like='\[(slice|bounds|names|typed|scoped)[a-z0-9]*\.[a-z0-9.-]*\]'
diag_id='\[[a-z0-9]+\.[a-z0-9.-]+\]$'
# An error diagnostic as the tools write it, from the start of its line,
# so that an error: quoted in a message's text (after a warning: or a
# note:) is not one: located, FILE:LINE:COL: error: or FILE:LINE: error:
# (the file name as the presumed one is spelt, #line, C17 6.10.4p4, which
# may be empty or hold colons and spaces, but not ": ", which ends the
# prefix: a location quoted in a warning's or a note's text is past it),
# or, with
# no location, the frontend's lean-cfront: error:. The intake's
# diagnostics of the whole unit, which have no location ([slice.string]),
# start with error: alone (intake_error_line); a bare error: is no
# frontend's.
loc='([^:]|:[^ ])*:[0-9]+(:[0-9]+)?'
error_line="^($loc|lean-cfront): error: .*"
intake_error_line="^($loc: )?error: .*$intake_like\$"

# record_problem REC MODE ALLOW: why the failing (status 1) record REC is
# not a clean rejection in MODE build, if it is not; empty if it is. Each
# record is judged with its own diagnostics (PR 50's second review): its
# slice summaries' reason counts add up to its intake-id errors, a
# frontend rejection has a frontend error with its id, and with ALLOW (a
# regex) every rejection line matches it.
record_problem() {
  local r=$1 allow=$3 err="$1.err" want have
  if ! grep -qE "$rejection_line" "$err"; then echo "failed with no rejection: $(grep -m1 . "$err")"; return; fi
  if grep -E '^lean-cc: ' "$err" | has -vE "$clean_line"; then grep -E '^lean-cc: ' "$err" | grep -vE "$clean_line" | head -1; return; fi
  if grep -E "$intake_error_line" "$err" | has -vE "$intake_id\$"; then
    echo "a reason id lean-cc does not use: $(grep -oE "$intake_like\$" "$err" | grep -vE "^$intake_id\$" | head -1)"; return; fi
  want=$(grep -oE "outside the slice \\([0-9]+ reasons? above\\)" "$err" | grep -oE '[0-9]+' | awk '{s+=$1} END{print s+0}')
  have=$(grep -E "$intake_error_line" "$err" | grep -E "$intake_id\$" | grep -c .)
  [ "$want" -eq "$have" ] || { echo "its slice summaries count $want reasons, but it reports $have"; return; }
  if grep -qE '^lean-cc: .+: rejected by lean-c-frontend$' "$err" \
     && ! grep -E "$error_line.*$diag_id" "$err" | has -vE "$intake_id\$"; then
    echo "a frontend rejection without the frontend's error"; return; fi
  if [ -n "$allow" ] && grep -E "$rejection_line" "$err" | has -vE "$allow"; then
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
    case $r in *.args|*.err|*.rc|*.cwd|*.out) continue ;; esac
    [ -e "$r" ] || continue
    CI_TOTAL=$((CI_TOTAL+1)); err="$r.err"
    if ! [ -f "$r.rc" ]; then CI_BAD="$CI_BAD; $(basename "$r"): killed (no exit status)"; continue; fi
    rc=$(cat "$r.rc")
    if grep -qE "$bug_line" "$err" 2>/dev/null; then CI_BAD="$CI_BAD; $(basename "$r"): $(grep -m1 -E "$bug_line" "$err")"; continue; fi
    case $rc in
      0) ;;
      1) CI_FAILED=$((CI_FAILED+1))
         if [ "$mode" = configure ] && ! grep -qE "$rejection_line" "$err" && grep -qE "$probe_fail_line" "$err" \
            && ! grep -E '^lean-cc: ' "$err" | has -vE "$clean_line|$probe_fail_line"; then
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

# compile_level DIR SRC: the optimisation level the successful compiles
# (-c, exit status 0) recorded in DIR gave the C file named SRC (an input
# operand whose basename is SRC): the last -O word of each, -O0 when it
# has none and -O1 for -O, as lean-cc reads it (docs/DRIVER.md,
# *Code-generation settings*). The operand of a separate-argument option
# (-o, -MT, -Xassembler and the others lean-cc-wrap.sh skips) is neither
# a level nor an input. Sets CL_LEVEL to it; returns 1, with the reason
# in CL_WHY, when no such compile is recorded, two of them have
# different levels, or one has a response file (@FILE, which lean-cc
# expands and this does not). A build's own default flags can carry a
# level (with CFLAGS unset, Autoconf's has -O2 whenever the compiler defines
# __GNUC__, as lean-cc does, with -g too when the compiler accepts it,
# which lean-cc does since M11 D1b3a), and the linked-image check of the sources
# must elaborate each unit at the level it was compiled at.
compile_level() {
  local dir=$1 src=$2 r a c hit rsp lvl prev seen=""
  CL_LEVEL=""; CL_WHY=""
  for r in "$dir"/inv.*.args; do
    [ -e "$r" ] || continue
    [ "$(cat "${r%.args}.rc" 2>/dev/null)" = 0 ] || continue
    c=""; hit=""; rsp=""; lvl=-O0; prev=""
    while IFS= read -r -d '' a; do
      case $prev in
        -o|-I|-D|-U|-include|-imacros|-isystem|-iquote|-idirafter|-MF|-MT|-MQ|-x|-L|-l|-u|-T|-Xlinker|-Xassembler|-Xpreprocessor|-z) prev=""; continue ;;
      esac
      case $a in
        -c) c=1 ;;
        -O) lvl=-O1 ;;
        -O*) lvl=$a ;;
        @*) rsp=1 ;;
        -*) ;;
        *) [ "$(basename -- "$a")" = "$src" ] && hit=1 ;;
      esac
      prev=$a
    done < "$r"
    [ -n "$c" ] && [ -n "$hit" ] || continue
    if [ -n "$rsp" ]; then CL_WHY="a compile of $src in $dir has a response file, whose level is not read here"; return 1; fi
    if [ -z "$seen" ]; then seen=$lvl
    elif [ "$seen" != "$lvl" ]; then
      # In sorted order, so that the text does not depend on the records' names.
      if [[ $seen < $lvl ]]; then CL_WHY="$src was compiled at $seen and at $lvl in $dir"
      else CL_WHY="$src was compiled at $lvl and at $seen in $dir"; fi
      return 1
    fi
  done
  [ -n "$seen" ] || { CL_WHY="no successful compile of $src is recorded in $dir"; return 1; }
  CL_LEVEL=$seen
}

# as_text: standard input as ASCII, whatever the locale: each byte that
# is not part of valid UTF-8, and each ASCII control character but newline
# and tab (NUL, a carriage return, DEL), shown as \xNN, and each character of valid
# UTF-8 past ASCII as \uNNNN (or \UNNNNNNNN), so that a FAIL line is text
# for tests/run.sh's grep in any locale (which drops a line it takes for
# binary, or for invalid in its locale's encoding) and a name keeps its
# identity. A backslash already in the input is left as it is.
as_text() { python3 -I -c 'import sys
t = sys.stdin.buffer.read().decode("utf-8", "backslashreplace")
sys.stdout.buffer.write("".join("\\x%02x" % ord(c) if (c < " " and c not in "\n\t") or c == "\x7f" else c if c < "\x80" else "\\u%04x" % ord(c) if c <= "\uffff" else "\\U%08x" % ord(c) for c in t).encode("ascii"))'; }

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
  units=$(grep -cE "^lean-cc: .+: outside the slice \(" "$all")
  feunits=$(grep -cE "^lean-cc: .+: rejected by lean-c-frontend$" "$all")
  CF_REFUSED=$(grep -oE "^lean-cc: '[^']+' is not supported|^lean-cc: unsupported option '[^']+'" "$all" \
    | sed -e "s/^lean-cc: unsupported option '//" -e "s/^lean-cc: '//" -e "s/'.*//" | sort -u | tr '\n' ' ')
  summary() { sort | uniq -c | sort -rn | awk '{printf "%s%s(%s)", (NR>1?" ":""), $2, $1}'; }
  ids=$(grep -oE "$intake_id" "$all" | summary)
  feids=$(grep -E "$error_line.*$diag_id" "$all" | grep -oE "$diag_id" | grep -vE "^$intake_id\$" | summary)
  pass "$name: fails cleanly ($CI_FAILED of $CI_TOTAL lean-cc invocations rejected: $units units outside the slice, $feunits rejected by lean-c-frontend${CF_REFUSED:+; options refused: $CF_REFUSED})"
  [ -z "$ids" ] || note "$name: the slice's reasons: $ids"
  [ -z "$feids" ] || note "$name: lean-c-frontend's errors: $feids"
}

# produced_by_lean DIR...: the outputs of the invocations recorded in
# the DIRs that exited 0, as the wrapper hashed them when lean-cc left
# them ("SHA256 REAL-PATH", REC.out), one per line.
produced_by_lean() {
  local dir r
  for dir in "$@"; do
    for r in "$dir"/inv.*.out; do
      [ -e "$r" ] || continue
      [ "$(cat "${r%.out}.rc" 2>/dev/null)" = 0 ] && cat -- "$r"
    done
  done
}

# marked FILE: the ELF file FILE carries lean-cc's mark (its __vcc_
# symbols, or lean-cc's empty object for a unit that defines nothing): the
# rule of lean-cc-wrap.sh, which checks each output as it is made (a copy:
# the wrapper is copied into the shim directory, so it sources nothing).
marked() {
  local syms
  syms=$(nm -a -- "$1" 2>/dev/null)
  grep -q ' __vcc_' <<< "$syms" && return 0
  [ -z "$syms" ] && [ "$(head -c 18 -- "$1" | tail -c 2 | od -An -tu1 | tr -d ' ')" = 10 ] || return 1
  readelf -SW -- "$1" 2>/dev/null | awk '
    /^ *\[ *[0-9]+\]/ { sub(/^ *\[ *[0-9]+\] */, ""); n=$1; t=$2; z=$5
      if ((t == "PROGBITS" || t == "NOBITS") && n !~ /^\.note/ && z !~ /^0+$/) bad=1 }
    END { exit bad }'
}

# is_elf FILE: FILE (followed) starts with the ELF magic.
is_elf() { [ "$(head -c 4 -- "$1" 2>/dev/null | od -An -c | tr -d ' ')" = '177ELF' ]; }

# objects_by_lean NAME TREE MIN DIR...: provenance by construction (PR 50's
# second and fourth reviews). Every object (*.o) and every other ELF file
# (an executable, a configure-time a.out) under TREE, a symbolic link
# included (resolved with realpath -e), is, with its current contents, an
# output of an invocation recorded in one of the DIRs that exited 0 (an
# object at that path; another ELF file anywhere, since CMake copies the
# executables of its try_compile checks), and
# every object also carries the verified backend's section anchors
# (`__vcc_` symbols). At least MIN objects (the expected count, 1 after a
# successful build, or 0).
objects_by_lean() {
  local name=$1 tree=$2 min=$3; shift 3
  local made f rp sha n=0 e=0 bad="" list=""
  made=$(produced_by_lean "$@")
  while IFS= read -r -d '' f; do
    case $f in *.o) ;; *) is_elf "$f" || continue ;; esac
    case $f in *.o) n=$((n+1)); list="$list ${f#"$tree"/}" ;; *) e=$((e+1)) ;; esac
    if ! rp=$(realpath -e -- "$f" 2>/dev/null) || ! [ -f "$rp" ]; then bad="$bad ${f#"$tree"/}(not a file)"; continue; fi
    sha=$(sha256sum -- "$rp" | cut -d' ' -f1)
    if { [[ $f == *.o ]] && ! grep -qxF -- "$sha $rp" <<< "$made"; } || ! grep -q -- "^$sha " <<< "$made"; then
      bad="$bad ${f#"$tree"/}$([ -L "$f" ] && echo "(a link to $rp)")(not an output of lean-cc as recorded)"
    elif [[ $f == *.o ]] && ! marked "$rp"; then bad="$bad ${f#"$tree"/}(no __vcc_ anchors)"; fi
  done < <(find "$tree" \( -type f -o -type l \) -print0 | sort -z)
  if [ -n "$bad" ]; then fail "$name: files not shown to be lean-cc's:$bad"
  elif [ "$n" -lt "$min" ]; then fail "$name: $n objects in the build tree, expected at least $min"
  else pass "$name: every object and ELF file in the tree is lean-cc's ($n objects:$list; $e other ELF files)"; fi
}

# no_links NAME TREE: TREE has no symbolic link (a tree a build or a
# fixture uses is a private copy, made with cp -RL: PR 50's fourth
# review). Returns 1 (a failure) if it has.
no_links() {
  local l; l=$(find "$2" -type l -print -quit)
  [ -z "$l" ] || { fail "$1: the tree has a symbolic link: $l"; return 1; }
}

# tool_logs_ok NAME PATH...: no log of the build tools under the PATHs
# (every *.log and *.yaml, such as CMake's CMakeConfigureLog.yaml, and
# every *.txt under CMakeFiles or meson-logs) shows a crash or a signal
# (crash_marker): a job outside the wrapper, such as a sub-make, crashing
# (PR 50's fourth and fifth reviews).
tool_logs_ok() {
  local name=$1 hit; shift
  hit=$(find "$@" -type f \( -name '*.log' -o -name '*.yaml' -o \( \( -path '*/CMakeFiles/*' -o -path '*/meson-logs/*' \) -name '*.txt' \) \) -print0 2>/dev/null \
    | xargs -0 -r grep -HE -m1 -- "$crash_marker" 2>/dev/null | head -1)
  if [ -n "$hit" ]; then fail "$name: a build tool's log shows a crash: $hit"
  else pass "$name: no build tool's log shows a crash"; fi
}

# make_workspace: the private directory every build and fixture is made
# in (PR 50's fifth review): mktemp -d (mode 0700) under TMPDIR (or /tmp),
# resolved first with realpath -e, so that the path is absolute and has no
# symbolic link (a relative TMPDIR would name another place after a cd),
# and whose every directory passes safe_chain;
# a TMPDIR with whitespace (CC must be one word) or a newline is refused.
# Sets WORK.
make_workspace() {
  local t=${TMPDIR:-/tmp}
  case $t in *$'\n'*|*[[:space:]]*) echo "build-systems: TMPDIR has whitespace or a newline; refusing it" >&2; return 1 ;; esac
  resolve_path "$t" && t=$RESOLVED && [ -d "$t" ] && [ -w "$t" ] || { echo "build-systems: TMPDIR $t is not a writable directory" >&2; return 1; }
  case $t in *[[:space:]]*) echo "build-systems: TMPDIR resolves to a path with whitespace; refusing it" >&2; return 1 ;; esac
  safe_chain "$t" || return 1
  make_scratch "$t" vcc-build-systems || return 1
  chmod 700 "$SCRATCH" || return 1
  WORK=$SCRATCH
}

# publish_results WORK OUTDIR: the logs of WORK (every regular *.log,
# *.yaml, meson-log.txt and lean-link-times.jsonl, as plain files, no
# link followed or copied)
# copied into a new directory OUTDIR/logs.XXXXXX, written from inside it
# (the shell's working directory), so that an entry another process adds
# to OUTDIR cannot redirect a write. Sets RESULTS.
publish_results() {
  RESULTS=$(mktemp -d "$2/logs.XXXXXX") || return 1
  (set -o pipefail; cd -- "$1" && find . -type f \( -name '*.log' -o -name '*.yaml' -o -name meson-log.txt -o -name lean-link-times.jsonl \) -print0 \
     | tar --null -T - -cf -) \
    | (cd -- "$RESULTS" && tar -xf - --no-same-owner --no-same-permissions)
}

# bs_tally: one byte in $BS_RESULTS (if set) for a result line, the
# completion trailer's tally (#773); a counter that cannot be written is
# a failure, reported (the trailer then disagrees with the result lines).
bs_tally() {
  [ -n "${BS_RESULTS:-}" ] || return 0
  printf . >> "$BS_RESULTS" || { fails=$((fails+1)); echo "FAIL build-systems: the result counter $BS_RESULTS cannot be written"; }
}
# finish_run OUTDIR: the logs published into OUTDIR, then the workspace
# removed: run.sh and selftest.sh call it before their completion trailer
# (#773), and as their EXIT trap on an early exit. If publication fails
# the run fails (a FAIL line, status 1) and the workspace is kept, with
# the only copy of the logs (PR 50's sixth review); if removal fails, so
# does the run (a FAIL line, status 1).
finish_run() {
  cd / || :
  if publish_results "$WORK" "$1"; then
    remove_created "$WORK" || { echo "FAIL build-systems: the workspace could not be removed: $WORK"; return 1; }
  else echo "FAIL build-systems: the logs could not be published into $1; the workspace is kept: $WORK"; return 1; fi
}
# finish_results NAME OUTDIR: the end of run.sh and selftest.sh: the logs
# published (finish_run), the summary, then the completion trailer
# "NAME: N results" as the last line (#773), N the result lines counted
# in $BS_RESULTS, a publication or removal failure (its FAIL line) one
# more; status 0 if none failed.
finish_results() {
  local n
  trap - EXIT
  n=$(wc -c < "$BS_RESULTS" | tr -d ' ') || { echo "FAIL build-systems: the result counter $BS_RESULTS cannot be read"; finish_run "$2"; exit 2; }
  finish_run "$2" || { n=$((n + 1)); fails=$((fails + 1)); }
  echo "---"; echo "$passes passed, $fails failed"
  echo "$1: $n results"
  [ "$fails" -eq 0 ]
}

# make_shim PARENT: a directory (make_scratch, under PARENT, the
# workspace) holding only copies of the wrapper, as cc, gcc, c99 and
# clang: put first in PATH for the lean-cc builds, so that a build that
# looks a C compiler up finds only the wrapper (PR 50's fourth review).
# Sets SHIM and exports LEANCC_SHIM.
make_shim() {
  local n
  make_scratch "$1" shim || return 1
  SHIM=$SCRATCH
  for n in cc gcc c99 clang; do cp -- "$wrap" "$SHIM/$n" && chmod 755 "$SHIM/$n" || return 1; done
  export LEANCC_SHIM=$SHIM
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
# BENCH_MANIFEST says: these inputs are executed. The pinned projects are
# kind tool, except zlib, which is kind bench because it is also the input
# of the zlib-adler32 benchmark workload (docs/BENCHMARKS.md, Libraries).
verify_record() {
  local kind=tool
  [ "$1" = zlib ] && kind=bench
  BENCH_CACHE="$2" BENCH_MANIFEST="$root/tests/MANIFEST" "$root/bench/fetch.sh" --verify-only --kind="$kind" "$1"
}

# times_mark FILE: the number of lines of the time report FILE (each
# record lean-cc's --time-report appends is one JSON object on one line;
# an invocation that stops before its timed build, such as -### or an
# argument error, appends none), so the records written so far; 0
# when it does not exist yet: a mark taken before a build, so that
# link_checked reads only the lines that build appended. Autoconf's and
# Meson's initial builds and their rebuilds append to one report (#748).
# A report that exists but cannot be read, or whose last record has no
# newline, is a failure (status 1, no output), never a mark that would let
# an earlier build's links count.
times_mark() {
  local n
  [ -e "$1" ] || { echo 0; return 0; }
  [ ! -s "$1" ] || [ "$(tail -c 1 -- "$1" | od -An -c | tr -d ' ')" = '\n' ] || return 1
  n=$(wc -l < "$1") || return 1
  n=${n//[[:space:]]/}
  case $n in ''|*[!0-9]*) return 1 ;; esac
  printf '%s\n' "$n"
}

# link_checked TIMES MARK PROG: a line of the time report TIMES after its
# first MARK lines is a link of PROG, and every such line has a
# check-image pass: that build's own links of PROG all ran the
# linked-image check, whatever an earlier build's did. A link is an
# invocation whose report has a host:link pass (the host linker stage
# completed; the driver can still exit nonzero after it, as when the
# image check refuses the image, and build_ok checks the driver's exit
# status separately); it is of
# PROG when its effective output (the last -o FILE or -oFILE) has the
# basename PROG (the toy projects' programs have distinct basenames, and
# their links name the output with -o FILE or -oFILE; the separate
# operand of an option that takes one, -Xlinker, -L or -I say, is that
# option's, never an -o). A
# line that is not a report line (an object with an `args` list of
# strings and a `passes` list of objects with a string `pass`) fails,
# with status 3; a MARK that is not a line count in canonical decimal
# (times_mark failed) fails with status 2; a report that is missing or
# cannot be read with status 4; no link, or an unchecked one, with
# status 1.
link_checked() {
  [[ $2 =~ ^(0|[1-9][0-9]*)$ ]] || return 2
  [ -f "$1" ] && [ -r "$1" ] || return 4
  python3 -I -c 'import json, os, sys
prog, links, bad, unchecked = sys.argv[2], 0, False, False
# The driver options whose operand is the next word (Driver/Args.lean).
SEPARATE = {"-Xlinker", "-Xassembler", "-Xpreprocessor", "-I", "-D", "-U", "-isystem", "-iquote", "-idirafter",
            "-include", "-imacros", "-iprefix", "-iwithprefix", "-iwithprefixbefore", "-isysroot", "-imultilib",
            "-MF", "-MT", "-MQ", "--sysroot", "-B", "-l", "-L", "-T", "-u", "-z", "--param", "-x"}
try:
    with open(sys.argv[1], "rb") as f:
        parts = f.read().split(b"\n")
except OSError:
    sys.exit(4)
# A last record without its newline is malformed (times_mark does not count it).
if parts[-1] != b"":
    sys.exit(3)
parts.pop()
lines = parts[int(sys.argv[3]):]
for line in lines:
    try:
        r = json.loads(line.decode("utf-8"))
        args, ps = r["args"], r["passes"]
        ok = isinstance(args, list) and all(isinstance(a, str) for a in args) and isinstance(ps, list) \
            and all(isinstance(p, dict) and isinstance(p.get("pass"), str) for p in ps)
    except (ValueError, KeyError, TypeError):  # UnicodeDecodeError is a ValueError
        ok = False
    if not ok:
        bad = True
        continue
    passes = [p["pass"] for p in ps]
    if "host:link" not in passes:
        continue
    out, i = None, 0
    while i < len(args):
        if args[i] in SEPARATE:
            i += 2
            continue
        if args[i] == "-o" and i + 1 < len(args):
            out, i = args[i + 1], i + 2
            continue
        if args[i].startswith("-o") and len(args[i]) > 2:
            out = args[i][2:]
        i += 1
    if out is not None and os.path.basename(out) == prog:
        links += 1
        unchecked = unchecked or "check-image" not in passes
sys.exit(3 if bad else 0 if links and not unchecked else 1)' "$1" "$3" "$2"
}

# published LOG: LOG's name for a reader of the published logs (finish_run
# copies the workspace's logs into OUTDIR/logs.* and removes it).
published() { printf '%s under the published logs (OUTDIR/logs.*)' "${1#"$WORK"/}"; }

# own_link_checked NAME TIMES MARK PROG: image_checks's verdict on the
# build's own link of PROG (link_checked after line MARK of TIMES), as
# pass or fail; a report or a mark that cannot be read has its own
# diagnostic.
own_link_checked() {
  local rc=0
  link_checked "$2" "$3" "$4" || rc=$?
  case $rc in
    0) pass "$1: the build's own link of $4 ran the linked-image check" ;;
    2) fail "$1: the build's own link of $4 could not be checked: no line count of $(published "$2") was taken before the build (mark \"$3\")" ;;
    3) fail "$1: the build's own link of $4 could not be checked: a line of $(published "$2") after line $3 is not a time-report line" ;;
    4) fail "$1: the build's own link of $4 could not be checked: its time report $(published "$2") is missing or cannot be read" ;;
    *) fail "$1: the build's own link of $4 ran no linked-image check (a link of it with no check-image pass, or none, in $(published "$2") after line $3)" ;;
  esac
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
