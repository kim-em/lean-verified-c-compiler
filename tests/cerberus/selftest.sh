#!/usr/bin/env bash
# Self-test of the Cerberus witness tooling (docs/design/CERBERUS-WITNESS.md,
# *Self-test*). Runs scripts/cerberus_witness.py with fake Cerberus
# binaries, to check that only a run killed by the script's own watchdog is
# `exhausted`, that a run killed by any other signal (even one landing
# between the timeout and the watchdog's kill) is a runner error, except
# for the known limit (an outside SIGKILL at the moment of the watchdog's
# own), and the Lean check of VerifiedCC/Spike/WitnessCheck.lean's format
# and verdict list; then, if the pinned Cerberus is installed,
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
    --expected "$3" --lean-file "$4" --lean-root /nonexistent --lean-check "$5" -- "$6" > "$t/out" 2>&1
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
# The same orderings with an outside SIGKILL. Before the poll, the run is
# found dead of a signal we did not send: a runner error. Just before our
# kill, its status is that of our own kill: reported `exhausted`, the
# known limit (docs/design/CERBERUS-WITNESS.md, *Classification*). This
# test records that limit; it is not a property wanted.
CERB_WITNESS_SELFTEST_RACE=before-poll:KILL helper "$t/sleeper" 1 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
expect "outside SIGKILL after the bound, before the watchdog polls: runner error" 2 $rc 'killed by signal 9 .* not by the 1s watchdog'
CERB_WITNESS_SELFTEST_RACE=before-kill:KILL helper "$t/sleeper" 1 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
expect "outside SIGKILL just before the watchdog's kill: indistinguishable, exhausted (known limit)" 0 $rc '^p90_loop +none +exhausted '

# Interrupting the helper while it waits (Ctrl-C, i.e. SIGINT, or SIGTERM)
# must not leave the run, which is in its own session, running: the helper
# kills the run's whole group (here a shell and its child sleep) and exits
# 2 (a runner error). The launcher resets SIGINT to its default, because a
# background job of a non-interactive shell starts with SIGINT ignored.
fake pidsleeper 'echo $$ > "$CERB_PIDS.tmp"; sleep 1000 & echo $! >> "$CERB_PIDS.tmp"; mv "$CERB_PIDS.tmp" "$CERB_PIDS"; wait'
for sig in INT TERM; do
  rm -f "$t/pids"
  CERB_PIDS="$t/pids" python3 -I -c 'import os, signal, sys
signal.signal(signal.SIGINT, signal.SIG_DFL)
os.execvp(sys.argv[1], sys.argv[1:])' python3 -I "$root/scripts/cerberus_witness.py" \
    --cerberus "$t/pidsleeper" --version fake --bound 600 --expected "$st/EXPECTED" \
    --lean-file /nonexistent --lean-root /nonexistent --lean-check off -- "$probe" > "$t/out" 2>&1 &
  hp=$!
  for _ in $(seq 100); do [ -s "$t/pids" ] && break; sleep 0.1; done
  kill -"$sig" "$hp"; wait "$hp"; rc=$?
  left=""
  for pid in $(cat "$t/pids" 2>/dev/null); do kill -0 "$pid" 2>/dev/null && left="$left $pid"; done
  if [ -s "$t/pids" ] && [ -z "$left" ]; then
    expect "SIG$sig to the helper while it waits: run's group killed, runner error" 2 $rc 'interrupted'
  else
    fail "SIG$sig to the helper while it waits: left running:${left:- (no run started)}"
    for pid in $left; do kill -KILL "$pid" 2>/dev/null; done
  fi
done

# Malformed output: an Error record with an empty or blank diagnostic is a
# runner error (exit 2), and the other probes are still run.
fake emptymsg 'echo "{\"status\":\"Error\",\"details\":{\"kind\":\"CORE\",\"msg\":\"\"}}"; exit 1'
fake blankmsg 'echo "{\"status\":\"Error\",\"details\":{\"kind\":\"CORE\",\"msg\":\"\\n \"}}"; exit 1'
for f in emptymsg blankmsg; do
  python3 -I "$root/scripts/cerberus_witness.py" --cerberus "$t/$f" --version fake --bound 5 \
    --expected "$st/EXPECTED" --lean-file /nonexistent --lean-root /nonexistent --lean-check off \
    -- "$probe" "$probe" > "$t/out" 2>&1; rc=$?
  if [ "$(grep -c '^error: .*malformed Error record' "$t/out")" -eq 2 ]; then
    expect "Error record with a $f: runner error, every probe still run" 2 $rc 'summary: 2 probes.* 2 runner errors'
  else fail "Error record with a $f: not diagnosed for both probes"; sed 's/^/    /' "$t/out"; fi
done
# A deeply nested JSON record (json raises RecursionError, not ValueError).
fake deepjson 'python3 -c "print(\"[\" * 100000 + \"]\" * 100000)"'
helper "$t/deepjson" 5 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
expect "deeply nested JSON record: runner error" 2 $rc 'non-JSON output line'
# An EXPECTED file that is not UTF-8: a setup error (2), not a traceback.
printf '\xff\xfe\n' > "$t/BADEXP"
helper "$t/defined" 5 "$t/BADEXP" /nonexistent off "$probe"; rc=$?
expect "EXPECTED not UTF-8: setup error" 2 $rc '^error: '

# The Lean check, on a probe Cerberus (faked) finds defined. The check
# file must have the fixed format, list exactly EXPECTED's in-overlap
# verdicts, and be imported by the root module.
cp "$probe" "$t/p91_def.c"
echo 'p91_def  none  none  agree  1 | Specified(0)' > "$t/EXPECTED"
echo 'import VerifiedCC.Spike.WitnessCheck' > "$t/Root.lean"
head='/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.WitnessProbes

/-!
# Check
-/

namespace VerifiedCC.Spike.WitnessProbes
'
lean() { { printf '%s' "$head"; printf '%s\n' "$@" 'end VerifiedCC.Spike.WitnessProbes'; } > "$t/W.lean"; }
lh() { # cerberus-mode root -> as helper, with $t/W.lean
  python3 -I "$root/scripts/cerberus_witness.py" --cerberus "$t/defined" --version fake --bound 5 \
    --expected "$t/EXPECTED" --lean-file "$t/W.lean" --lean-root "$2" --lean-check "$1" \
    -- "$t/p91_def.c" > "$t/out" 2>&1
}
ok91='example (fm : FloatModel) : VerdictNone fm p91 0 [] := probe_p91_none fm'
lean "$ok91"
lh auto "$t/Root.lean"; rc=$?
expect "lean check: the line with the recorded verdict" 0 $rc '^p91_def .* ok +1 exec'
lean 'example (fm : FloatModel) : VerdictEvery fm p91 := probe_p91_every fm'
lh auto "$t/Root.lean"; rc=$?
expect "lean check: the line has another verdict" 1 $rc 'found probe_p91_every'
lean "$ok91" 'example (fm : FloatModel) : VerdictEvery fm p92 := probe_p92_every fm'
lh auto "$t/Root.lean"; rc=$?
expect "lean check: a line for a probe EXPECTED does not have" 1 $rc 'p92: EXPECTED has verdict \(no in-overlap entry\)'
lean
lh auto "$t/Root.lean"; rc=$?
expect "lean check: no line for the probe" 1 $rc 'p91: EXPECTED has verdict none, the Lean file \(no line\)'
# Anything not of the fixed forms is refused, whatever it says: a theorem
# by name only, a commented-out line, a comment opened in the docstring,
# a command that would stop elaboration, a line pairing one probe's
# program with another's theorem, a duplicate.
for bad in 'theorem probe_p91_none : True := trivial' "-- $ok91" "/- $ok91 -/" \
           "$ok91 -- x" '#exit' "set_option maxHeartbeats 0 in" \
           'example (fm : FloatModel) : VerdictNone fm p92 0 [] := probe_p91_none fm' \
           "$ok91
$ok91"; do
  lean "$bad" "$ok91"
  lh auto "$t/Root.lean"; rc=$?
  expect "lean check refuses: $(head -1 <<<"$bad")" 2 $rc 'fixed format'
done
lean "$ok91"; sed -i 's|^# Check$|# Check /- nested|' "$t/W.lean"
lh auto "$t/Root.lean"; rc=$?
expect "lean check refuses: a comment opened inside the docstring" 2 $rc 'comment delimiter'
lean "$ok91"; echo 'theorem x : True := trivial' >> "$t/W.lean"
lh auto "$t/Root.lean"; rc=$?
expect "lean check refuses: text after the namespace" 2 $rc 'after the end'
lean "$ok91"
echo '-- import VerifiedCC.Spike.WitnessCheck' > "$t/NoRoot.lean"
lh auto "$t/NoRoot.lean"; rc=$?
expect "lean check: check file not imported by the root module" 2 $rc 'does not import'
lh off "$t/NoRoot.lean"; rc=$?
expect "lean check off: not checked" 0 $rc
rm -f "$t/W.lean"
lh auto "$t/Root.lean"; rc=$?
expect "lean check auto, no Lean file: off" 0 $rc 'Lean check: off'
lh on "$t/Root.lean"; rc=$?
expect "lean check on, no Lean file: setup error" 2 $rc
# The repository's own check file against the real EXPECTED: one probe
# run with the fake (so its Cerberus result differs, exit 1), but no Lean
# problem, and its Lean column ok.
python3 -I "$root/scripts/cerberus_witness.py" --cerberus "$t/defined" --version fake --bound 5 \
  --expected "$root/tests/cerberus/EXPECTED" --lean-file "$root/VerifiedCC/Spike/WitnessCheck.lean" \
  --lean-root "$root/VerifiedCC.lean" --lean-check on -- "$root/tests/cerberus/p01_roundtrip_exposed.c" \
  > "$t/out" 2>&1; rc=$?
if grep -q '^lean:' "$t/out"; then fail "repository WitnessCheck.lean matches EXPECTED"; sed 's/^/    /' "$t/out"
else expect "repository WitnessCheck.lean matches EXPECTED" 1 $rc '^p01_roundtrip_exposed .* ok +1 exec'; fi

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
