#!/usr/bin/env bash
# Self-test of the Cerberus witness tooling (docs/design/CERBERUS-WITNESS.md,
# *Self-test*). Runs scripts/cerberus_witness.py with fake Cerberus
# binaries, to check that only a run killed by the script's own watchdog is
# `exhausted`, that a run killed by any other signal (even one landing
# between the timeout and the watchdog's kill) is a runner error, and
# the Lean theorem-name check; then, if the pinned Cerberus is installed,
# runs scripts/cerberus-witness.sh on a probe that loops forever.
# Usage: tests/cerberus/selftest.sh   (exit 0 when every check passes)
set -uo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
st="$root/tests/cerberus/selftest"
t=$(mktemp -d) || exit 2
trap 'rm -rf "$t"' EXIT
fails=0
pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; fails=$((fails + 1)); }

fake() { # name body: a fake cerberus that runs BODY (sh)
  printf '#!/bin/sh\n%s\n' "$2" > "$t/$1"; chmod +x "$t/$1"
}
fake sleeper 'exec sleep 1000'
# A wrapper that starts a long run and is then killed from outside (as the
# OOM killer or an operator would), well before the bound.
fake extkill 'sleep 1000 & kill -KILL $$'
fake exit137 'exit 137'
fake defined 'echo "{\"status\":\"Defined\",\"details\":{\"value\":\"Specified(0)\",\"blocked\":false}}"'

helper() { # cerberus bound expected lean-file lean-mode probe -> rc, output in $t/out
  python3 -I "$root/scripts/cerberus_witness.py" --cerberus "$1" --version fake --bound "$2" \
    --expected "$3" --lean-file "$4" --lean-check "$5" -- "$6" > "$t/out" 2>&1
}
expect() { # name want-rc got-rc [grep pattern]
  if [ "$3" -eq "$2" ] && { [ $# -lt 4 ] || grep -qE -- "$4" "$t/out"; }; then pass "$1"
  else fail "$1 (exit $3, wanted $2)"; sed 's/^/    /' "$t/out"; fi
}

probe="$st/p90_loop.c"
helper "$t/sleeper" 1 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
expect "watchdog fires at the bound: exhausted" 0 $rc '^p90_loop +none +exhausted '
helper "$t/extkill" 30 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
expect "killed by an external SIGKILL before the bound: runner error" 2 $rc 'killed by signal 9 .* not by the 30s watchdog'
helper "$t/exit137" 30 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
expect "exit status 137 without the watchdog: runner error" 2 $rc 'exit status 137'
# A run that dies of SIGTERM between the timeout and the watchdog's kill
# (made deterministic by the helper's test-only hook): never `exhausted`.
CERB_WITNESS_SELFTEST_RACE=before-poll helper "$t/sleeper" 1 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
expect "SIGTERM after the bound, before the watchdog polls: runner error" 2 $rc 'killed by signal 15 .* not by the 1s watchdog'
CERB_WITNESS_SELFTEST_RACE=before-kill helper "$t/sleeper" 1 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
expect "SIGTERM after the bound, just before the watchdog's kill: runner error" 2 $rc 'status after the watchdog.s SIGKILL is -15'

# The Lean name check, on a probe Cerberus (faked) finds defined.
cp "$probe" "$t/p91_def.c"
echo 'p91_def  none  none  agree  1 | Specified(0)' > "$t/EXPECTED"
lean() { printf '%s\n' "$@" > "$t/W.lean"; }
lean 'theorem probe_p91_none : True := trivial'
helper "$t/defined" 5 "$t/EXPECTED" "$t/W.lean" auto "$t/p91_def.c"; rc=$?
expect "lean check: theorem with the recorded verdict" 0 $rc '^p91_def .* ok +1 exec'
lean 'theorem probe_p91_every : True := trivial'
helper "$t/defined" 5 "$t/EXPECTED" "$t/W.lean" auto "$t/p91_def.c"; rc=$?
expect "lean check: theorem names another verdict" 1 $rc 'found probe_p91_every'
lean 'theorem probe_p91_none : True := trivial' 'theorem probe_p91_some : True := trivial'
helper "$t/defined" 5 "$t/EXPECTED" "$t/W.lean" auto "$t/p91_def.c"; rc=$?
expect "lean check: a second theorem with another verdict" 1 $rc 'WRONG'
lean '-- theorem probe_p91_none : True := trivial' '/- theorem probe_p91_none -/' 'theorem probe_p910_none : True := trivial'
helper "$t/defined" 5 "$t/EXPECTED" "$t/W.lean" auto "$t/p91_def.c"; rc=$?
expect "lean check: commented-out or other-id theorems do not count" 1 $rc 'no theorem probe_p91_none'
helper "$t/defined" 5 "$t/EXPECTED" "$t/W.lean" off "$t/p91_def.c"; rc=$?
expect "lean check off: not checked" 0 $rc
helper "$t/defined" 5 "$t/EXPECTED" "$t/none.lean" auto "$t/p91_def.c"; rc=$?
expect "lean check auto, no Lean file: off" 0 $rc 'Lean check: off'
helper "$t/defined" 5 "$t/EXPECTED" "$t/none.lean" on "$t/p91_def.c"; rc=$?
expect "lean check on, no Lean file: setup error" 2 $rc

# The real binary on a probe that loops forever (no EXPECTED entry, so 1).
opam=${OPAM:-$HOME/.local/bin/opam}
if { [ -x "$opam" ] || opam=$(command -v opam); } &&
   "$opam" switch list --short 2>/dev/null | grep -qxF "${CERB_OPAM_SWITCH:-cerberus}"; then
  "$root/scripts/cerberus-witness.sh" -t 2 --no-lean-check "$probe" > "$t/out" 2>&1; rc=$?
  expect "real cerberus, infinite loop, 2s bound: exhausted" 1 $rc '^p90_loop +none +exhausted '
else
  echo "SKIP real cerberus (switch not installed)"
fi

[ "$fails" -eq 0 ] && echo "selftest: all passed" || echo "selftest: $fails failed"
[ "$fails" -eq 0 ]
