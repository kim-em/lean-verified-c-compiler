#!/usr/bin/env bash
# scripts/daily-main.sh: the daily full local run of main (ledger 57:b;
# docs/TESTING.md, *Daily local run of main*).
#
# Usage: scripts/daily-main.sh [--no-issue]
#
# 1. Fetches origin/main into the repository at $DAILY_MAIN_REPO and makes
#    or refreshes a dedicated detached worktree at it, $DAILY_MAIN_STATE/wt.
#    A new worktree's .lake is seeded from the warm tree ($VCC_WARM, a
#    worktree of the same repository, by vcc-newwt's reflink copy) only if
#    the two trees' sources match (*.lean, lakefile*, lake-manifest.json,
#    lean-toolchain); otherwise it starts without one and the shared Lake
#    artifact cache fills it.
# 2. Runs the full local suite there, in one user scope capped at
#    MemoryMax=64G (no swap) and 32 CPUs (CPUQuota; LEAN_NUM_THREADS=32,
#    as this Lake has no -j), with a clean environment, files of at most
#    10 GiB and each step under a timeout: c-testsuite and actionlint
#    fetched at their tests/MANIFEST pins (bench/fetch.sh), lake build, the checks of /var/tmp/gate.sh
#    (statement-deps, check-axioms, audit, spec-imports, pipefail-lint, the
#    mutation-check and tracker unit tests) and tests/run.sh with every
#    area. A failed build skips the rest. The scope is stopped afterwards,
#    so nothing it started outlives the run.
# 3. Compares the failures with the earlier runs under
#    $DAILY_MAIN_STATE/runs (a gate check by its name, the tests by the
#    names on their FAIL lines) and, for new ones, files one issue on
#    kim-em/lean-verified-c-compiler ("Daily main run DATE TIME AEDT: N new
#    failures", AEST in winter), unless an open issue of this script's already lists them
#    all (scripts/daily_main.py; --no-issue files none and leaves them for
#    the next run). A run left unreported (the host stopped) is reported by
#    the next one first. If the report step itself fails, one issue says so.
#
# Run by cron, from the installed copy in $DAILY_MAIN_BIN (outside
# /var/tmp, whose idle entries are cleaned); each run works from a snapshot of
# its own, made as it starts (Snapshots, below), so installing another
# version while a run goes on does not affect it. When main's version of this
# script and scripts/daily_main.py differ, it runs them instead, and
# installs them once they report a run of their own in which the suite
# got as far as the tests; if they do not (or take over 22 hours), it
# reports that, and runs the suite itself unless theirs got that far. One run at a time (flock); a run that
# finds another still going exits, and the next run reports that. Exit
# status: 0 no failures, 1 failures, 2 a usage error or no report.
set -uo pipefail
self=$(readlink -f "$0"); helper=$(dirname "$self")/daily_main.py

# opendirs DIR [FIND-ARGS]: give the owner rwx on every directory under
# DIR that lacks it (a test killed while it had one at mode 0000), each
# before find descends into it. Directories only: .lake files are
# read-only hardlinks into the Lake cache, and keep their modes.
opendirs() { local d=$1; shift; find "$d" "$@" -type d ! -perm -u=rwx -exec chmod u+rwx {} \; ; }
# rmtree DIR: remove such a tree.
rmtree() { opendirs "$1"; rm -rf "$1" || { echo "daily-main: could not remove all of $1" >&2; return 1; }; }

# --- The suite, inside the scope: scripts/daily-main.sh --suite WT RUN CACHE.
if [ "${1:-}" = --suite ]; then
  [ $# = 4 ] || { echo "daily-main: --suite WT RUN CACHE" >&2; exit 2; }
  wt=$2; run=$3; cache=$4
  cd "$wt" || exit 3
  mkdir -p "$run/tmp" "$cache" && [ -w "$run/tmp" ] || { echo "daily-main: no scratch directory $run/tmp" >&2; exit 3; }
  export TMPDIR=$run/tmp LEAN_NUM_THREADS=32 BENCH_CACHE=$cache
  ulimit -f $((10 * 1024 * 1024))  # KiB: no file over 10 GiB
  prlimit --pid $$ --core=1:1 || exit 3  # no core dumps or systemd-coredump runs: for a pipe core_pattern the kernel starts the helper at limit 0, but not at 1 (docs/TESTING.md, *Deliberate crashes and the core-dump helper*)
  names=(fetch-c-testsuite fetch-actionlint build statement-deps check-axioms audit spec-imports pipefail-lint mutation-check-test tracker-test tests)
  printf '%s\n' "${names[@]}" > "$run/plan.txt" || exit 3
  # step NAME LIMIT CMD...: run CMD under `timeout LIMIT`, its output in
  # logs/NAME.log, and record its exit status in checks.tsv.
  step() {
    local name=$1 limit=$2 rc; shift 2
    echo "daily-main: $(TZ=Australia/Sydney date +'%H:%M %Z'): $name"
    # A log that cannot be made: the check is not run, and has no result
    # (the run's setup says why).
    if ! : > "$run/logs/$name.log"; then
      echo "the suite could not write logs/$name.log; $name was not run" >> "$run/setup.txt"; return 125
    fi
    timeout -k 5m "$limit" "$@" >> "$run/logs/$name.log" 2>&1; rc=$?
    printf '%s\t%s\t%s\n' "$name" "$rc" "$*" >> "$run/checks.tsv" || exit 3
    return "$rc"
  }
  # Staging left by an interrupted fetch goes first.
  for d in "$cache"/.tmp*; do [ ! -e "$d" ] || rmtree "$d"; done
  step fetch-c-testsuite 30m bench/fetch.sh c-testsuite
  # actionlint only as fetched and verified by this run.
  step fetch-actionlint 30m bench/fetch.sh actionlint && export ACTIONLINT="$cache/actionlint/unpacked/actionlint"
  if step build 4h lake build; then
    step statement-deps 1h bash scripts/statement-deps.sh
    step check-axioms 1h bash scripts/check-axioms.sh
    step audit 1h bash scripts/audit.sh
    step spec-imports 1h bash scripts/spec-imports.sh
    step pipefail-lint 1h bash scripts/pipefail-lint.sh --repo .
    step mutation-check-test 1h python3 tests/mutation_check_test.py
    step tracker-test 1h python3 -I tests/tracker_test.py
    step tests 8h tests/run.sh
  else
    for n in "${names[@]:3}"; do printf '%s\tskip\t(the build failed)\n' "$n" >> "$run/checks.tsv" || exit 3; done
  fi
  exit 0
fi

slug=kim-em/lean-verified-c-compiler
# (An empty path would make git -C use the current directory.)
repo=$(readlink -e "${DAILY_MAIN_REPO:-/local/home/kmorrsn/lean-verified-c-compiler}") && [ -n "$repo" ] \
  || { echo "daily-main: no repository at ${DAILY_MAIN_REPO:-the default path}" >&2; exit 2; }
mkdir -p "${DAILY_MAIN_STATE:-/var/tmp/daily-main}" || exit 2
state=$(readlink -e "${DAILY_MAIN_STATE:-/var/tmp/daily-main}") && [ -n "$state" ] || exit 2
warm=${VCC_WARM:-/var/tmp/vcc-warm}
wt=$state/wt
bin=${DAILY_MAIN_BIN:-$HOME/.local/share/vcc-daily-main}
export LAKE_ARTIFACT_CACHE=${LAKE_ARTIFACT_CACHE:-true} LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-$HOME/.cache/lake}
export XDG_RUNTIME_DIR=${XDG_RUNTIME_DIR:-/run/user/$(id -u)}

no_issue=
if [ $# -gt 0 ]; then
  [ $# = 1 ] && [ "$1" = --no-issue ] || { echo "usage: scripts/daily-main.sh [--no-issue]" >&2; exit 2; }
  no_issue=--no-issue
fi

# gh is not required: without it the failures wait in pending.json. Without
# what only the suite needs, the run reports a setup failure (below).
for t in git python3 timeout flock setsid sha256sum; do
  command -v "$t" > /dev/null || { echo "daily-main: $t is not on PATH ($PATH)" >&2; exit 2; }
done
mkdir -p "$state/runs" "$bin" || exit 2
bin=$(readlink -e "$bin") && [ -n "$bin" ] || exit 2  # compared with readlink -f paths below
: >> "$bin/.lock" || exit 2  # (the lock file of Snapshots, below)
# Snapshots: a run works from a copy of this script and its helper of its
# own, in a fresh directory $state/.self.PID.XXXXXX (PID: the process that
# removes it at its exit), and never from a version directory in $bin: that
# may go while the run goes on (a version installed by another state's run,
# or by hand), and the helper is opened by path at each step that uses it;
# a report step once found it gone (#675).
# - A run started by cron or by hand makes its snapshot as it starts, before
#   it takes the state's lock, from the pair it was started from, or, if
#   that has gone already, from the pair its entry point ($0) names now.
#   The copy is made under a shared lock on $bin/.lock, which installing a
#   version (staging it, switching the link, removing older versions) takes
#   exclusively, so no version goes while it is resolved and copied.
# - A candidate (main's version, below) runs from a snapshot its launcher
#   makes from the worktree, under the state's lock; one run by an older
#   launcher, from $bin, makes its own snapshot as it starts, under that
#   lock too.
# A snapshot whose process is gone (a run that was killed) is removed by the
# next run, under the state's lock.
# snapshot DIR: copy the pair into DIR (see above).
snapshot() {
  local src srch
  { flock -s -w 600 3 || return 1
    src=$self; srch=$helper
    if [ ! -f "$src" ] || [ ! -f "$srch" ]; then src=$(readlink -f "$0"); srch=$(dirname "$src")/daily_main.py; fi
    cp -- "$src" "$1/daily-main.sh" && cp -- "$srch" "$1/daily_main.py" && chmod +x "$1/daily-main.sh" || return 1
    [ "$src" = "$self" ] || echo "daily-main: $self went before it was copied; running $src (what $0 names now)"
  } 3< "$bin/.lock"
}
# insnap: whether this script runs from a snapshot in this state.
insnap() { [[ "$self" == "$state"/.self.*/daily-main.sh ]] && [ "$(dirname "$(dirname "$self")")" = "$state" ]; }
# own_snapshot: copy this script and its helper into a fresh snapshot,
# made the running version (copy=its directory, which the caller's EXIT
# trap removes).
own_snapshot() {
  copy=$(mktemp -d "$state/.self.$$.XXXXXX") || { copy=; echo "daily-main: cannot make a directory in $state" >&2; exit 2; }
  snapshot "$copy" || { echo "daily-main: cannot copy $self and $helper into $copy" >&2; exit 2; }
  self=$copy/daily-main.sh; helper=$copy/daily_main.py
}

# One run at a time: the rest of this script runs under flock(1), which
# holds the lock itself (-o: the run's processes do not inherit it, so none
# left behind can keep it).
# The run gets a process group of its own (setsid), and a signal to this,
# the entry point, goes to that group (the run, a candidate, the suite's
# processes), whose traps stop the suite; nothing else in the caller's
# group is touched.
if [ -z "${DAILY_MAIN_LOCKED:-}" ]; then
  copy=
  trap 'rm -rf ${copy:+"$copy"}' EXIT
  own_snapshot
  DAILY_MAIN_LOCKED=1 setsid -w flock -n -o -E 75 "$state/lock" bash "$self" "$@" &
  lpid=$!
  trap 'trap - INT TERM HUP; kill -TERM -- "-$lpid"; wait "$lpid"; exit 2' INT TERM HUP
  wait "$lpid"; rc=$?
  if [ "$rc" = 75 ]; then
    # Recorded, so that the next run reports it rather than a day passing
    # unseen.
    echo "daily-main: $(date -u) another run holds $state/lock; not running"
    # Written whole, then renamed into place: a reader sees all of it.
    sk=$state/skipped.$(date -u +%Y%m%dT%H%M%S).$$
    echo "a run at $(TZ=Australia/Sydney date '+%Y-%m-%d %H:%M %Z') did not start: the previous run was still going" \
      > "$state/.skip.$$" && mv -f "$state/.skip.$$" "$sk"
    exit 0
  fi
  exit "$rc"
fi

# Under the lock. Snapshots whose process is gone go. A run not started
# from a snapshot in this state (a candidate of an older launcher, which
# runs it from $bin) makes one now.
copy=; ccopy=
trap 'rm -rf ${copy:+"$copy"} ${ccopy:+"$ccopy"}' EXIT
for d in "$state"/.self.*; do
  p=${d#"$state"/.self.}; p=${p%%.*}
  { [[ "$p" =~ ^[0-9]+$ ]] && ! kill -0 "$p" 2> /dev/null; } || continue
  rm -rf "$d"
done
insnap || own_snapshot

# err MESSAGE: a setup error, kept in the run's setup.txt as soon as there
# is a run directory (so that an interrupted run still has it).
errs=(); run=
err() {
  errs+=("$*"); echo "daily-main: setup: $*" >&2
  [ -z "$run" ] || printf '%s\n' "$*" >> "$run/setup.txt" || echo "daily-main: cannot write $run/setup.txt" >&2
}
# The scopes of this state's runs are named daily-main-STATEHASH-RUN.
scope_prefix=daily-main-$(printf '%s' "$state" | sha256sum | cut -c1-8)

# --- Anything left by a run that was killed: its scope (which would still
#     be using the worktree) and scratch.
#     If one cannot be listed or stopped, the worktree is left alone and
#     the suite not run; the report says why.
# scope_gone UNIT: whether systemd confirms that UNIT is not running (a
# failed query is no confirmation).
scope_gone() {
  local st
  st=$(systemctl --user show -p ActiveState --value "$1") || return 1
  [ "$st" = inactive ] || [ "$st" = failed ] || [ -z "$st" ]
}
# clear_scopes: stop the scopes earlier runs left; clear=0 unless each is
# confirmed stopped.
clear_scopes() {
  local units u
  clear=1
  if units=$(systemctl --user list-units --all --plain --no-legend "$scope_prefix-*.scope"); then
    while read -r u _; do
      [ -n "$u" ] || continue
      echo "daily-main: stopping $u, left by an earlier run"
      systemctl --user stop "$u"
      scope_gone "$u" || { echo "daily-main: $u not confirmed stopped" >&2; err "cannot confirm that a scope left by an earlier run has stopped"; clear=0; }
    done <<< "$units"
  else
    err "cannot list the scopes of earlier runs (systemctl --user list-units failed)"; clear=0
  fi
}
nosuite=
for t in lake systemd-run systemctl; do
  command -v "$t" > /dev/null || { err "$t is not on PATH ($PATH): the suite is not run"; nosuite=1; }
done
# A candidate's launcher's setup errors (a failed fetch, say) are its too.
if [ -n "${DAILY_MAIN_FROM_MAIN:-}" ] && [ -n "${DAILY_MAIN_ERRS:-}" ]; then
  while IFS= read -r l; do [ -z "$l" ] || err "$l"; done <<< "$DAILY_MAIN_ERRS"
fi
clear_scopes
if [ "$clear" = 1 ]; then for d in "$state"/runs/2*/tmp; do [ ! -d "$d" ] || rmtree "$d"; done; fi

# --- origin/main, and the worktree at it.
#     A candidate (below) tests the revision its launcher fetched.
# Git's per-repository environment (GIT_DIR, GIT_INDEX_FILE, ...) from the
# caller would redirect every git command below (and vcc-newwt's).
unset $(git rev-parse --local-env-vars)
# No index refreshes written into another tree by a read-only git status.
export GIT_OPTIONAL_LOCKS=0
if [ -n "${DAILY_MAIN_FROM_MAIN:-}" ] && [ -n "${DAILY_MAIN_REV:-}" ]; then
  rev=$DAILY_MAIN_REV
else
  fetched=0
  for i in 1 2 3; do
    if timeout -k 1m 10m git -C "$repo" fetch -q --no-auto-maintenance --no-write-fetch-head --no-write-commit-graph --no-tags --no-prune --refmap= \
         origin '+refs/heads/main:refs/remotes/origin/main'; then fetched=1; break; fi
    sleep 60
  done
  [ "$fetched" = 1 ] || err "git fetch origin main failed three times (testing the last fetched origin/main)"
  rev=$(git -C "$repo" rev-parse --verify -q 'refs/remotes/origin/main^{commit}') || { echo "daily-main: no origin/main in $repo" >&2; exit 2; }
fi
common=$(readlink -e "$(git -C "$repo" rev-parse --path-format=absolute --git-common-dir)") && [ -n "$common" ] \
  || { echo "daily-main: $repo has no git directory" >&2; exit 2; }

# is_daily_wt: $wt is a worktree of $repo whose administrative directory
# names $wt (not a copied .git file pointing at another tree's).
is_daily_wt() {
  local gd
  [ "$(git -C "$wt" rev-parse --show-toplevel 2>/dev/null)" = "$wt" ] \
    && [ "$(readlink -f "$(git -C "$wt" rev-parse --path-format=absolute --git-common-dir 2>/dev/null)")" = "$common" ] \
    && gd=$(git -C "$wt" rev-parse --path-format=absolute --git-dir 2>/dev/null) \
    && [ "$(cd "$gd" && readlink -f "$(cat gitdir 2>/dev/null)")" = "$wt/.git" ]  # (relative to $gd, if relative)
}
if [ "$clear" = 1 ] && [ -e "$wt" ] && ! is_daily_wt; then
  # Not a worktree of $repo any more (pruned, half made, another clone's): remake it.
  echo "daily-main: $wt is not a worktree of $repo; removing it"
  rmtree "$wt"
fi
if [ "$clear" = 1 ] && [ ! -e "$wt" ]; then
  # Only this path's registration, if git still has one (no repository-wide
  # prune: other agents' worktrees are theirs).
  git -C "$repo" worktree remove --force "$wt" 2> /dev/null
  if [ -d "$warm/.lake" ] && wrev=$(git -C "$warm" rev-parse --verify -q HEAD) \
     && [ "$(readlink -f "$(git -C "$warm" rev-parse --path-format=absolute --git-common-dir)")" = "$common" ] \
     && command -v vcc-newwt > /dev/null \
     && git -C "$repo" diff --quiet "$wrev" "$rev" -- '*.lean' 'lakefile*' lake-manifest.json lean-toolchain; then
    if ! vcc-newwt "$wt" "$rev" --detach; then
      # A refusal, or a copy that failed part way: no partial seed is kept.
      echo "daily-main: vcc-newwt failed; a worktree without .lake"
      if [ -e "$wt" ]; then git -C "$repo" worktree remove --force "$wt" 2>/dev/null; [ ! -e "$wt" ] || rmtree "$wt"; fi
    fi
  fi
  [ -e "$wt" ] || git -C "$repo" worktree add -q --detach "$wt" "$rev" || err "could not make the worktree $wt at $rev"
fi
# refresh: the worktree exactly at $rev; have=$rev if so.
refresh() {
  have=
  [ "$clear" = 1 ] && [ -z "$nosuite" ] || return 0
  [ -d "$wt" ] || { err "the worktree $wt is missing: the suite is not run"; return 0; }
  # Exactly main's files: tracked files restored (also any that /var/tmp's
  # cleaning removed), untracked and ignored ones removed, except .lake.
  # A test killed part way can leave a directory without permissions,
  # which git clean cannot remove.
  if is_daily_wt && opendirs "$wt" -path "$wt/.lake" -prune -o \
     && git -C "$wt" checkout -q -f --detach "$rev" && git -C "$wt" reset -q --hard "$rev" \
     && git -C "$wt" clean -q -ffdx -e /.lake && st=$(git -C "$wt" status --porcelain --untracked-files=all) && [ -z "$st" ] \
     && [ "$(git -C "$wt" rev-parse --verify -q HEAD)" = "$rev" ]; then have=$rev
  else err "could not refresh $wt to $rev: the suite is not run"; fi
}
refresh
# ran_suite RUN: whether RUN's suite got as far as the tests (a result or
# a skip recorded for them).
# (As daily_main.py reads checks.tsv: one well-formed tests row, a result,
# or a skip after a failed build.)
ran_suite() { timeout 1m python3 -I "$helper" ran-suite --run "$1"; }
# cand_run RUN: RUN is the run the candidate made, new since it started,
# at the launcher's revision, and its suite got as far as the tests.
cand_run() {
  [ -n "$1" ] && [ "$(dirname "$1")" = "$state/runs" ] && [ -f "$1/meta.json" ] && ! grep -qxF "$(basename "$1")" <<< "$before" \
    && python3 -I -c 'import json,sys; sys.exit(json.load(open(sys.argv[1]))["rev"] != sys.argv[2])' "$1/meta.json" "$rev" \
    && ran_suite "$1"
}

# --- Main's version of this script, if it has one that differs from the
#     running one and parses: run as a candidate, still under this lock,
#     and installed only if it gets as far as a report (exit 0 or 1).
#     Otherwise this, the installed version, goes on and reports that.
if [ -n "$have" ] && [ -z "${DAILY_MAIN_FROM_MAIN:-}" ] && { [ -f "$wt/scripts/daily-main.sh" ] || [ -f "$wt/scripts/daily_main.py" ]; } \
   && ! { [ -f "$wt/scripts/daily-main.sh" ] && [ -f "$wt/scripts/daily_main.py" ]; }; then
  err "main has only one of scripts/daily-main.sh and scripts/daily_main.py; the installed version ran instead"
elif [ -n "$have" ] && [ -z "${DAILY_MAIN_FROM_MAIN:-}" ] && [ -f "$wt/scripts/daily-main.sh" ] && [ -f "$wt/scripts/daily_main.py" ] \
   && ! { cmp -s "$wt/scripts/daily-main.sh" "$self" && cmp -s "$wt/scripts/daily_main.py" "$helper"; }; then
  if bash -n "$wt/scripts/daily-main.sh" && python3 -I -c 'import ast,sys; ast.parse(open(sys.argv[1]).read())' "$wt/scripts/daily_main.py"; then
    # Each version lives in its own directory $bin/v-HASH; $bin/daily-main.sh
    # is a symbolic link to the installed one, switched in one rename. The
    # candidate runs from a snapshot of main's pair in this state (as every
    # run does), staged in $bin only when it is installed.
    # (Each file hashed by itself, then the pair: no two pairs share a name
    # by moving bytes from one file to the other.)
    ver=v-$( { sha256sum < "$wt/scripts/daily-main.sh"; sha256sum < "$wt/scripts/daily_main.py"; } | sha256sum | cut -c1-16)
    cand=$bin/$ver; proof=$bin/proof.$$; crunf=$bin/run.$$; crc=staging; pr=; crun=
    before=$(ls -1 "$state/runs")  # the runs before the candidate's
    if ccopy=$(mktemp -d "$state/.self.$$.XXXXXX") && cp "$wt/scripts/daily-main.sh" "$wt/scripts/daily_main.py" "$ccopy/" \
       && chmod +x "$ccopy/daily-main.sh" && rm -f "$proof" "$crunf"; then
      echo "daily-main: running main's version of this script"
      DAILY_MAIN_FROM_MAIN=1 DAILY_MAIN_REV=$rev DAILY_MAIN_PROOF=$proof DAILY_MAIN_RUNFILE=$crunf \
        DAILY_MAIN_ERRS="$(printf '%s\n' "${errs[@]}")" timeout --foreground -k 10m 22h bash "$ccopy/daily-main.sh" "$@"; crc=$?
      pr=$(cat "$proof" 2> /dev/null); crun=$(cat "$crunf" 2> /dev/null); rm -f "$proof" "$crunf"
    fi
    # Installed only on proof of a report of a suite that ran: the
    # candidate names its run, which has report.json and the tests' row.
    # (Its own run: the one it announced on starting it, at this revision.)
    if { [ "$crc" = 0 ] || [ "$crc" = 1 ]; } && [ "$pr" = "$crun" ] && cand_run "$pr" && [ -f "$pr/report.json" ]; then
      # Under $bin/.lock, exclusively (no run copies a version meanwhile,
      # and no other state installs one): the exact pair the candidate ran,
      # as $ver if that is already it, else staged at a fresh path and
      # renamed into place ($ver, or $ver.PID if a differing $ver exists:
      # the installed version is never removed before the switch); the
      # link switched through a name of this process's own; then every
      # other version removed (no run uses one: each runs from its
      # snapshot). A version that cannot be removed is reported, after
      # the switch.
      tgt=$cand; stage=$bin/.stage.$$; left=
      if { flock -x -w 600 3 \
             && if cmp -s "$ccopy/daily-main.sh" "$cand/daily-main.sh" && cmp -s "$ccopy/daily_main.py" "$cand/daily_main.py"; then :
                else { [ ! -e "$cand" ] || tgt=$cand.$$; } && rm -rf "$stage" "$tgt" && mkdir "$stage" \
                       && cp "$ccopy/daily-main.sh" "$ccopy/daily_main.py" "$stage/" && chmod +x "$stage/daily-main.sh" "$stage/daily_main.py" \
                       && mv -T "$stage" "$tgt"; fi \
             && ln -sfn "$(basename "$tgt")/daily-main.sh" "$bin/daily-main.sh.new.$$" && mv -fT "$bin/daily-main.sh.new.$$" "$bin/daily-main.sh" \
             && { for d in "$bin"/v-*; do [ "$d" = "$tgt" ] || rm -rf "$d" || left="$left $d"; done; :; }; } 3< "$bin/.lock"; then
        [ -z "$left" ] || echo "daily-main: installed $(basename "$tgt"), but could not remove:$left" >&2
      else rm -rf "$stage" "$bin/daily-main.sh.new.$$"; echo "daily-main: could not install main's version" >&2; exit 2; fi
      exit "$crc"
    fi
    if [ "$crc" = staging ]; then err "could not stage main's version of scripts/daily-main.sh in $state; the installed version ran instead"
    elif [ "$crc" = 124 ]; then err "main's version of scripts/daily-main.sh did not finish within 22 hours; the installed version ran instead"
    else err "main's version of scripts/daily-main.sh exited $crc without a report of a run that reached the tests; the installed version ran instead"; fi
    # Whatever it left running is stopped before this version goes on;
    # then its staging goes.
    clear_scopes
    if [ "$clear" = 1 ]; then [ -z "$ccopy" ] || rm -rf "$ccopy"; ccopy=; rm -f "$proof" "$crunf"; fi
    # A candidate that ran the whole suite (reported or not) is not
    # followed by another: its run is reported as it is (below, if it was
    # not), and this version's run reports only why (a setup failure).
    # Otherwise the worktree is checked (and restored) again first.
    if [ "$clear" = 1 ] && cand_run "$crun"; then
      echo "daily-main: main's version ran the suite (run $(basename "$crun")); not running it again"
      have=
    else
      refresh
    fi
  else
    err "main's scripts/daily-main.sh or scripts/daily_main.py does not parse; the installed version ran instead"
  fi
fi

# --- Lock skips recorded since the last run.
skips=()
for f in "$state"/skipped.*; do
  [ -f "$f" ] || continue
  while IFS= read -r l; do err "$l"; done < "$f"
  skips+=("$f")
done

# report_failed RUN STATUS: the report step failed on RUN: one issue says
# so, unless one is open (whichever run's it names).
report_failed() {
  local t titles
  echo "daily-main: no report for $(basename "$1") (daily_main.py exited $2)" >&2
  [ -z "$no_issue" ] && command -v gh > /dev/null || return 0
  t="Daily main run $(timeout 1m python3 -I "$helper" date 2> /dev/null || TZ=Australia/Sydney date '+%Y-%m-%d %H:%M %Z'): the report step failed"
  if titles=$(timeout 5m gh -R "$slug" issue list --state open --limit 5000 --json title --jq '.[].title') \
     && ! grep -q -- '^Daily main run .*: the report step failed$' <<< "$titles"; then
    timeout 5m gh -R "$slug" issue create --title "$t" \
      --body "scripts/daily-main.sh's report step (scripts/daily_main.py) exited $2 without writing report.json for run $(basename "$1"), so the daily run of main reports nothing until it is fixed. The run's logs are in \`$1\` on the dev host."
  fi
}

# --- Runs left unreported (the host stopped part way), oldest first,
#     once no scope of theirs can still be writing to them.
[ "$clear" = 1 ] && for d in "$state"/runs/2*; do
  [ -d "$d" ] && [ -f "$d/meta.json" ] && [ ! -f "$d/report.json" ] || continue
  echo "daily-main: reporting the earlier run $(basename "$d"), left unreported"
  timeout -k 5m 2h python3 -I "$helper" report --state "$state" --run "$d" --slug "$slug" $no_issue; drc=$?
  # Kept (retention keeps unreported runs) and retried next time.
  [ -f "$d/report.json" ] || report_failed "$d" "$drc"
done

# --- Keep the newest 30 runs, and every one not yet reported.
prune() {
  local old d
  mapfile -t old < <(find "$state/runs" -mindepth 1 -maxdepth 1 -type d -name '2*' | sort | head -n -30)
  for d in "${old[@]}"; do [ -f "$d/report.json" ] || [ ! -f "$d/meta.json" ] || continue; rmtree "$d"; done
}
# --- The run directory, made afresh.
id=$(date -u +%Y%m%dT%H%M%SZ)-${rev:0:12}
run=$state/runs/$id; i=1
while ! mkdir "$run" 2> /dev/null; do i=$((i+1)); [ "$i" -le 9 ] || exit 2; run=$state/runs/$id-$i; done
id=$(basename "$run")
mkdir "$run/logs" && echo setup > "$run/state.txt" || exit 2
# (A candidate tells its launcher its run, or runs nothing.)
[ -z "${DAILY_MAIN_RUNFILE:-}" ] || echo "$run" > "$DAILY_MAIN_RUNFILE" || exit 2
[ "${#errs[@]}" = 0 ] || printf '%s\n' "${errs[@]}" > "$run/setup.txt" || exit 2
date_aedt=$(timeout 1m python3 -I "$helper" date) || date_aedt=$(TZ=Australia/Sydney date '+%Y-%m-%d %H:%M %Z')
subject=$(git -C "$repo" log -1 --format=%s "$rev")
python3 -I -c 'import json,os,sys; json.dump(dict(rev=sys.argv[1], subject=sys.argv[2], date=sys.argv[3], wt=sys.argv[4], state=sys.argv[5]), open(sys.argv[6] + ".tmp", "w")); os.replace(sys.argv[6] + ".tmp", sys.argv[6])' \
  "$rev" "$subject" "$date_aedt" "$wt" "$state" "$run/meta.json" || exit 2
[ "${#skips[@]}" = 0 ] || rm -f "${skips[@]}"  # now in this run's setup.txt
echo "daily-main: $(date -u) run $id ($date_aedt), main at $rev"

# --- The suite, unless the worktree is not at main. Its environment is
#     only what it needs (no inherited CC_UNDER_TEST, seed ranges or the
#     like), and its cache directory is keyed by tests/MANIFEST, so a pin
#     change starts a fresh one.
# The toolchains the suite uses (main's, and the lake area's pin) must be
# installed already: the suite installs none into the shared elan home.
if [ -n "$have" ]; then
  # (elan's home resolved once, here, and passed to the suite as is.)
  elan_home=$(realpath -m -- "${ELAN_HOME:-$HOME/.elan}")
  tcs=("$(tr -d '[:space:]' < "$wt/lean-toolchain" 2> /dev/null)")
  # Every lake_tc assignment (one or more; none at all when tests/run.sh
  # still installs a toolchain is unreadable).
  # Each line assigning lake_tc must be one this reads (a plain, local or
  # export assignment of one value, quoted or not).
  mapfile -t lts < <(sed -n -E "s/^[[:space:]]*((local|export|declare)([[:space:]]+-[a-z]+)*[[:space:]]+)?lake_tc=['\"]?([^'\"[:space:]]*)['\"]?[[:space:]]*\$/\4/p" "$wt/tests/run.sh" 2> /dev/null)
  nas=$(grep -c -E '(^|[^A-Za-z0-9_$])lake_tc=' "$wt/tests/run.sh" 2> /dev/null)
  if [ "${#lts[@]}" -gt 0 ] && [ "${#lts[@]}" = "${nas:-0}" ]; then tcs+=("${lts[@]}")
  elif [ "${nas:-0}" != 0 ] || grep -q 'elan toolchain install' "$wt/tests/run.sh" 2> /dev/null; then tcs+=("")
  fi
  for tc in "${tcs[@]}"; do
    if ! [[ "$tc" =~ ^[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+:[A-Za-z0-9_.-]+$ ]]; then
      err "cannot read a toolchain the suite uses (lean-toolchain, or tests/run.sh's lake_tc): the suite is not run"; have=
    elif [ ! -d "$elan_home/toolchains/$(printf '%s' "$tc" | sed 's|/|--|; s|:|---|')" ]; then
      err "the toolchain $tc is not installed (elan toolchain install $tc): the suite is not run"; have=
    fi
  done
fi
if [ -n "$have" ]; then
  mh=$(sha256sum "$wt/tests/MANIFEST" | cut -c1-16)
  for d in "$state"/bench-cache*; do [ "$d" = "$state/bench-cache-$mh" ] || [ ! -e "$d" ] || rmtree "$d"; done
  unit=$scope_prefix-$id
  envs=(HOME="$HOME" USER="$(id -un)" LOGNAME="$(id -un)" PATH="$PATH" XDG_RUNTIME_DIR="$XDG_RUNTIME_DIR"
        LAKE_ARTIFACT_CACHE="$LAKE_ARTIFACT_CACHE" LAKE_CACHE_DIR="$LAKE_CACHE_DIR")
  [ -n "${LANG:-}" ] && envs+=(LANG="$LANG")
  # elan's home for the suite is the run's own: elan's settings, and a
  # symbolic link to each toolchain checked above in the shared home, so
  # that what elan writes (known-projects, tmp) stays in it. The frontend's
  # header cache (XDG_CACHE_HOME) is this state's too.
  # (Not made in full: no suite.)
  priv=$state/elan
  if { [ ! -e "$priv" ] || rmtree "$priv"; } && mkdir -p "$priv/toolchains" "$state/xdg-cache" \
     && { [ ! -f "$elan_home/settings.toml" ] || cp "$elan_home/settings.toml" "$priv/"; }; then
    for tc in "${tcs[@]}"; do
      t=$(printf '%s' "$tc" | sed 's|/|--|; s|:|---|')
      [ -e "$priv/toolchains/$t" ] || ln -s "$elan_home/toolchains/$t" "$priv/toolchains/$t" \
        || { err "cannot link $tc into $priv: the suite is not run"; have=; }
    done
  else err "cannot make the run's elan home $priv: the suite is not run"; have=; fi
fi
if [ -n "$have" ]; then
  envs+=(ELAN_HOME="$priv" XDG_CACHE_HOME="$state/xdg-cache")
  # In the background, so that a signal to this script is handled at
  # once (by `wait`), not when the suite ends.
  trap 'systemctl --user stop "$unit.scope"; wait; [ ! -d "$run/tmp" ] || rmtree "$run/tmp"; exit 2' INT TERM HUP
  echo suite > "$run/state.txt"
  systemd-run --user --scope --quiet --collect --unit="$unit" -p MemoryMax=64G -p MemorySwapMax=0 -p CPUQuota=3200% \
    -- env -i "${envs[@]}" bash "$self" --suite "$wt" "$run" "$state/bench-cache-$mh" &
  wait "$!"; src=$?
  systemctl --user stop "$unit.scope" 2> /dev/null
  if ! scope_gone "$unit.scope"; then
    # Left for the next run to report, once the scope is confirmed stopped.
    echo "daily-main: cannot confirm that $unit.scope has stopped; this run is left unreported" >&2
    exit 2
  fi
  trap - INT TERM HUP
  [ -s "$run/plan.txt" ] || err "the suite did not start (systemd-run exited $src)"
  [ "$src" = 0 ] || [ ! -s "$run/plan.txt" ] || err "the suite's scope exited $src"
  [ ! -d "$run/tmp" ] || rmtree "$run/tmp"
fi
echo done > "$run/state.txt" || err "cannot write $run/state.txt"

timeout -k 5m 2h python3 -I "$helper" report --state "$state" --run "$run" --slug "$slug" $no_issue; rrc=$?

prune  # whatever the report did

if [ ! -f "$run/report.json" ]; then
  # (A candidate leaves that to its launcher, which reports the run.)
  if [ -z "${DAILY_MAIN_FROM_MAIN:-}" ]; then report_failed "$run" "$rrc"; else echo "daily-main: no report (daily_main.py exited $rrc)" >&2; fi
  exit 2
fi
[ -z "${DAILY_MAIN_PROOF:-}" ] || echo "$run" > "$DAILY_MAIN_PROOF"
echo "daily-main: $(date -u) done"
exit "$rrc"
