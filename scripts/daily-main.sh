#!/usr/bin/env bash
# scripts/daily-main.sh: the daily full local run of main (ledger 57:b;
# docs/TESTING.md, *Daily local run of main*).
#
# Usage: scripts/daily-main.sh [--no-issue]
#
# 1. Fetches origin/main into the repository at $DAILY_MAIN_REPO and makes
#    or refreshes a dedicated detached worktree at it, $DAILY_MAIN_STATE/wt.
#    A new worktree's .lake is seeded from the warm tree ($VCC_WARM, by
#    vcc-newwt's reflink copy) only if the two trees' sources match
#    (*.lean, lakefile*, lake-manifest.json, lean-toolchain); otherwise it
#    starts without one and the shared Lake artifact cache fills it.
# 2. Runs the full local suite there, in one user scope capped at
#    MemoryMax=64G (no swap) and 32 CPUs (CPUQuota; LEAN_NUM_THREADS=32,
#    as this Lake has no -j), each step under a timeout: lake build, the
#    checks of /var/tmp/gate.sh (statement-deps, check-axioms, audit,
#    spec-imports, pipefail-lint, the mutation-check and tracker unit
#    tests) and tests/run.sh with every area, with c-testsuite and
#    actionlint fetched into $DAILY_MAIN_STATE/bench-cache as CI fetches
#    them. A failed build skips the rest.
# 3. Compares the failures with the earlier runs under
#    $DAILY_MAIN_STATE/runs and, for new ones, files one issue on
#    kim-em/lean-verified-c-compiler ("Daily main run DATE AEDT: N new
#    failures"), unless an open issue of this script's already lists them
#    all (scripts/daily_main.py; --no-issue files none and leaves them for
#    the next run).
#
# Run by cron, from the installed copy in $DAILY_MAIN_BIN (outside
# /var/tmp, whose idle entries are cleaned), which replaces itself with
# main's version of this script and scripts/daily_main.py whenever main's
# differ. One run at a time (flock); a run that finds
# another still going exits. Exit status: 0 no failures, 1 failures, 2 a
# usage error or no report.
set -uo pipefail
slug=kim-em/lean-verified-c-compiler
repo=${DAILY_MAIN_REPO:-/local/home/kmorrsn/lean-verified-c-compiler}
state=${DAILY_MAIN_STATE:-/var/tmp/daily-main}
warm=${VCC_WARM:-/var/tmp/vcc-warm}
wt=$state/wt
bin=${DAILY_MAIN_BIN:-$HOME/.local/share/vcc-daily-main}
self=$(readlink -f "$0"); here=$(dirname "$self"); helper=$here/daily_main.py
export LAKE_ARTIFACT_CACHE=${LAKE_ARTIFACT_CACHE:-true} LAKE_CACHE_DIR=${LAKE_CACHE_DIR:-$HOME/.cache/lake}
export XDG_RUNTIME_DIR=${XDG_RUNTIME_DIR:-/run/user/$(id -u)}

# --- The suite, inside the scope: scripts/daily-main.sh --suite WT RUN.
if [ "${1:-}" = --suite ]; then
  [ $# = 3 ] || { echo "daily-main: --suite WT RUN" >&2; exit 2; }
  wt=$2; run=$3
  cd "$wt" || exit 2
  export TMPDIR=$run/tmp LEAN_NUM_THREADS=32 BENCH_CACHE=$state/bench-cache
  [ -x "$BENCH_CACHE/actionlint/unpacked/actionlint" ] && export ACTIONLINT="$BENCH_CACHE/actionlint/unpacked/actionlint"
  mkdir -p "$TMPDIR" "$run/logs"
  names=(build statement-deps check-axioms audit spec-imports pipefail-lint mutation-check-test tracker-test tests)
  printf '%s\n' "${names[@]}" > "$run/plan.txt"
  # step NAME LIMIT CMD...: run CMD under `timeout LIMIT`, its output in
  # logs/NAME.log, and record its exit status in checks.tsv.
  step() {
    local name=$1 limit=$2 rc; shift 2
    echo "daily-main: $(date -u +%H:%M) UTC: $name"
    timeout -k 5m "$limit" "$@" > "$run/logs/$name.log" 2>&1; rc=$?
    printf '%s\t%s\t%s\n' "$name" "$rc" "$*" >> "$run/checks.tsv"
    return "$rc"
  }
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
    for n in "${names[@]:1}"; do printf '%s\tskip\t(the build failed)\n' "$n" >> "$run/checks.tsv"; done
  fi
  exit 0
fi

no_issue=
case "${1:-}" in
  "") ;;
  --no-issue) [ $# = 1 ] || { echo "usage: scripts/daily-main.sh [--no-issue]" >&2; exit 2; }; no_issue=--no-issue ;;
  *) echo "usage: scripts/daily-main.sh [--no-issue]" >&2; exit 2 ;;
esac

mkdir -p "$state/runs" "$bin" || exit 2
# One run at a time: the rest of this script runs under flock(1), which
# holds the lock itself (-o: the run's processes do not inherit it, so none
# left behind can keep it).
if [ -z "${DAILY_MAIN_LOCKED:-}" ]; then
  DAILY_MAIN_LOCKED=1 flock -n -o -E 75 "$state/lock" bash "$self" "$@"; rc=$?
  if [ "$rc" = 75 ]; then
    # Recorded, so that the next run reports it rather than a day passing
    # unseen.
    echo "daily-main: $(date -u) another run holds $state/lock; not running"
    echo "a run at $(date -u '+%Y-%m-%d %H:%M UTC') did not start: the previous run was still going" >> "$state/skipped.txt"
    exit 0
  fi
  exit "$rc"
fi
errs=()
err() { errs+=("$*"); echo "daily-main: setup: $*" >&2; }
if [ -s "$state/skipped.txt" ]; then
  while IFS= read -r l; do err "$l"; done < "$state/skipped.txt"
  rm -f "$state/skipped.txt"
fi
for t in git lake python3 gh systemd-run timeout flock; do
  command -v "$t" > /dev/null || err "$t is not on PATH ($PATH)"
done

# --- origin/main, and the worktree at it.
fetched=0
for i in 1 2 3; do
  if git -C "$repo" fetch -q origin main; then fetched=1; break; fi
  sleep 60
done
[ "$fetched" = 1 ] || err "git fetch origin main failed three times (testing the last fetched origin/main)"
rev=$(git -C "$repo" rev-parse --verify -q 'origin/main^{commit}') || { echo "daily-main: no origin/main in $repo" >&2; exit 2; }

if [ -e "$wt" ] && [ "$(git -C "$wt" rev-parse --show-toplevel 2>/dev/null)" != "$(readlink -f "$wt")" ]; then
  # Not a worktree any more (pruned, or half made): remake it. Its .lake's
  # files are read-only hardlinks into the Lake cache, so only directories
  # are made writable.
  echo "daily-main: $wt is not a worktree; removing it"
  find "$wt" -type d -exec chmod u+w {} +
  rm -rf "$wt"
fi
if [ ! -e "$wt" ]; then
  git -C "$repo" worktree prune
  made=0
  if [ -d "$warm/.lake" ] && wrev=$(git -C "$warm" rev-parse --verify -q HEAD) \
     && git -C "$repo" diff --quiet "$wrev" "$rev" -- '*.lean' 'lakefile*' lake-manifest.json lean-toolchain \
     && command -v vcc-newwt > /dev/null; then
    if vcc-newwt "$wt" "$rev" --detach; then made=1; else echo "daily-main: vcc-newwt refused; a worktree without .lake"; fi
  fi
  if [ "$made" = 0 ] && [ ! -e "$wt" ]; then
    git -C "$repo" worktree add -q --detach "$wt" "$rev" && made=1
  fi
  [ "$made" = 1 ] || err "could not make the worktree $wt at $rev"
fi
if [ -d "$wt" ]; then
  # Exactly main's files: tracked files restored (also any that /var/tmp's
  # 30-day cleaning removed), untracked and ignored ones removed, except
  # .lake.
  { git -C "$wt" checkout -q -f --detach "$rev" && git -C "$wt" reset -q --hard "$rev" \
      && git -C "$wt" clean -q -ffdx -e /.lake; } || err "could not refresh $wt to $rev"
fi
have=$(git -C "$wt" rev-parse --verify -q HEAD 2>/dev/null)
[ "$have" = "$rev" ] || { err "the worktree $wt is at '${have:-nothing}', not $rev"; have=; }

# --- Main's version of this script, if it has one that differs from the
#     running one: installed and run instead (once).
if [ -n "$have" ] && [ -z "${DAILY_MAIN_FROM_MAIN:-}" ] && [ -f "$wt/scripts/daily-main.sh" ] && [ -f "$wt/scripts/daily_main.py" ] \
   && ! { cmp -s "$wt/scripts/daily-main.sh" "$self" && cmp -s "$wt/scripts/daily_main.py" "$helper"; }; then
  for f in daily-main.sh daily_main.py; do
    cp "$wt/scripts/$f" "$bin/$f.new" && chmod +x "$bin/$f.new" && mv -f "$bin/$f.new" "$bin/$f" \
      || { echo "daily-main: could not install main's $f" >&2; exit 2; }
  done
  echo "daily-main: running main's version of this script"
  exec env DAILY_MAIN_FROM_MAIN=1 bash "$bin/daily-main.sh" "$@"
fi

# --- The run directory.
id=$(date -u +%Y%m%dT%H%M%SZ)-${rev:0:12}
run=$state/runs/$id
mkdir -p "$run/logs" || exit 2
date_aedt=$(python3 -I "$helper" date) || date_aedt=$(TZ=Australia/Sydney date '+%Y-%m-%d %H:%M %Z')
subject=$(git -C "$repo" log -1 --format=%s "$rev")
python3 -I -c 'import json,sys; json.dump(dict(rev=sys.argv[1], subject=sys.argv[2], date=sys.argv[3], wt=sys.argv[4], state=sys.argv[5]), open(sys.argv[6], "w"))' \
  "$rev" "$subject" "$date_aedt" "$(readlink -f "$wt")" "$(readlink -f "$state")" "$run/meta.json" || exit 2
echo "daily-main: $(date -u) run $id ($date_aedt), main at $rev"

# --- The suite, unless the worktree is not at main.
if [ -n "$have" ]; then
  (cd "$wt" && BENCH_CACHE="$state/bench-cache" timeout 30m bench/fetch.sh c-testsuite actionlint) > "$run/logs/fetch.log" 2>&1 \
    || err "bench/fetch.sh c-testsuite actionlint failed: $(tail -1 "$run/logs/fetch.log")"
  systemd-run --user --scope --quiet --collect -p MemoryMax=64G -p MemorySwapMax=0 -p CPUQuota=3200% \
    -- bash "$self" --suite "$wt" "$run"
  src=$?
  [ -f "$run/plan.txt" ] || err "the suite did not start (systemd-run exited $src)"
  [ "$src" = 0 ] || [ ! -f "$run/plan.txt" ] || err "the suite's scope exited $src (killed?)"
  if [ -d "$run/tmp" ]; then find "$run/tmp" -type d -exec chmod u+w {} +; rm -rf "$run/tmp"; fi
fi
[ "${#errs[@]}" = 0 ] || printf '%s\n' "${errs[@]}" > "$run/setup.txt"

python3 -I "$helper" report --state "$state" --run "$run" --slug "$slug" $no_issue; rrc=$?
[ -f "$run/report.json" ] || { echo "daily-main: no report (daily_main.py exited $rrc)" >&2; exit 2; }

# --- Keep the newest 30 runs.
mapfile -t old < <(find "$state/runs" -mindepth 1 -maxdepth 1 -type d -name '2*' | sort | head -n -30)
for d in "${old[@]}"; do find "$d" -type d -exec chmod u+w {} +; rm -rf "$d"; done
echo "daily-main: $(date -u) done"
exit "$rrc"
