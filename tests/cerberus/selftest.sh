#!/usr/bin/env bash
# Self-test of the Cerberus witness tooling (docs/design/CERBERUS-WITNESS.md,
# *Self-test*). Runs scripts/cerberus_witness.py with fake Cerberus
# binaries, to check that only a run killed by the script's own watchdog is
# `exhausted`, that a run killed by any other signal (even one landing
# between the timeout and the watchdog's kill) is a runner error, except
# for the known limit (an outside SIGKILL at the moment of the watchdog's
# own), and the Lean check of VerifiedCC/Spike/WitnessCheck.lean's format
# and verdict list; then, if the pinned Cerberus is installed,
# runs scripts/cerberus-witness.sh on a probe that loops forever (`exhausted`),
# one with an unspecified order of calls (`some`) and a valid C11 program
# Cerberus rejects (`unsupported`).
# Usage: tests/cerberus/selftest.sh   (exit 0 when every check passes)
set -uo pipefail
root=$(cd "$(dirname "$0")/../.." && pwd)
st="$root/tests/cerberus/selftest"
t=$(mktemp -d) || exit 2
trap 'rm -rf "$t"' EXIT
fails=0
pass() { echo "PASS $1"; }
fail() { echo "FAIL $1"; fails=$((fails + 1)); }
# has GREP-ARGS: grep -q of standard input that reads all of it (#58).
# Under pipefail, `PRODUCER | grep -q` fails with the producer's SIGPIPE
# (exit 141) when grep stops at a match while the producer still writes.
has() { local r; grep -q "$@"; r=$?; cat > /dev/null; return $r; }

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

# Interrupting the helper (Ctrl-C, i.e. SIGINT, or SIGTERM) must not leave
# the run, which is in its own session, running: the helper kills the
# run's whole group (here a shell and its child sleep) and exits 2 (a
# runner error). The launcher starts the helper with SIGINT reset to its
# default (a background job of a non-interactive shell starts with SIGINT
# ignored), records its pid and, once it has been reaped, its exit status.
# In mode `subreaper` the launcher is a child subreaper (prctl
# PR_SET_CHILD_SUBREAPER) that never reaps the orphans reparented to it, so
# the killed sleep stays a zombie while it is checked: a process counts as
# left running only if it exists and is not a zombie (/proc/PID/stat), not
# merely if `kill -0` still finds it.
cat > "$t/launch.py" <<'PY'
import ctypes, os, signal, sys, time
mode, hpid, rcf, cmd = sys.argv[1], sys.argv[2], sys.argv[3], sys.argv[5:]
if mode == 'subreaper' and ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0) != 0:
    sys.exit('prctl(PR_SET_CHILD_SUBREAPER) failed: errno %d' % ctypes.get_errno())
pid = os.fork()
if pid == 0:
    signal.signal(signal.SIGINT, signal.SIG_DFL)
    os.execvp(cmd[0], cmd)
with open(hpid + '.tmp', 'w') as f:
    f.write('%d\n' % pid)
os.rename(hpid + '.tmp', hpid)
_, st = os.waitpid(pid, 0)
with open(rcf + '.tmp', 'w') as f:
    f.write('%d\n' % os.waitstatus_to_exitcode(st))
os.rename(rcf + '.tmp', rcf)
if mode == 'subreaper':
    time.sleep(600)  # killed by the test; orphans stay unreaped meanwhile
PY
live() { # pid: exists and is not a zombie (or dead)
  local s
  s=$(cat "/proc/$1/stat" 2>/dev/null) || return 1
  s=${s##*) }
  case ${s%% *} in Z|X|x) return 1 ;; esac
}
waitfor() { for _ in $(seq 100); do [ -s "$1" ] && return 0; sleep 0.1; done; return 1; }
fake pidsleeper 'echo $$ > "$CERB_PIDS.tmp"; sleep 1000 & echo $! >> "$CERB_PIDS.tmp"; mv "$CERB_PIDS.tmp" "$CERB_PIDS"; wait'
interrupt() { # label mode sig point [bound]: point "" (the test signals the
              # helper while it waits), after-spawn (the helper's hook signals
              # it in the startup window, once the run has written its pids)
              # or after-timeout (the hook signals it once the wait has timed
              # out, before the cleanup); bound 600 s unless given
  local lp rc left pid
  rm -f "$t/pids" "$t/hpid" "$t/rc"
  CERB_PIDS="$t/pids" CERB_WITNESS_SELFTEST_RACE=${4:+$4:$3} CERB_WITNESS_SELFTEST_WAIT=${4:+$t/pids} \
    python3 -I "$t/launch.py" "$2" "$t/hpid" "$t/rc" -- python3 -I "$root/scripts/cerberus_witness.py" \
    --cerberus "$t/pidsleeper" --version fake --bound "${5:-600}" --expected "$st/EXPECTED" \
    --lean-file /nonexistent --lean-root /nonexistent --lean-check off -- "$probe" > "$t/out" 2>&1 &
  lp=$!
  if [ -z "$4" ]; then
    waitfor "$t/pids" && waitfor "$t/hpid" && kill -"$3" "$(cat "$t/hpid")"
  fi
  waitfor "$t/rc"; rc=$(cat "$t/rc" 2>/dev/null || echo 99)
  left=""
  for pid in $(cat "$t/pids" 2>/dev/null); do
    for _ in $(seq 20); do live "$pid" || break; sleep 0.1; done
    live "$pid" && left="$left $pid"
  done
  if [ -s "$t/pids" ] && [ -z "$left" ]; then
    expect "$1" 2 "$rc" 'interrupted'
  else
    fail "$1: left running:${left:- (no run started)}"
    for pid in $left; do kill -KILL "$pid" 2>/dev/null; done
  fi
  kill "$lp" 2>/dev/null; wait "$lp" 2>/dev/null
}
for sig in INT TERM; do
  interrupt "SIG$sig to the helper while it waits: run's group killed, runner error" plain "$sig" ""
  interrupt "SIG$sig to the helper while it waits, under a subreaper that delays reaping" subreaper "$sig" ""
  interrupt "SIG$sig to the helper right after the run starts, before its cleanup is set up" plain "$sig" after-spawn
  interrupt "SIG$sig to the helper right after the timeout, before its cleanup" plain "$sig" after-timeout 2
done

# The run's leader is reaped only after its group is killed. A leader that
# exits between the timeout and the watchdog's check (the hook's SIGTERM,
# before-poll) leaving a child behind: the check must not reap it (it
# uses waitid(WNOWAIT)), so the group is still killed by its own id (the
# child is not left running) and the run is classified by its status. Then
# the hook `reap-early`, which reaps the leader before the cleanup, the
# ordering that must not happen: the cleanup refuses to signal the group
# (whose id may be reused) and reports a runner error.
rm -f "$t/pids"
CERB_PIDS="$t/pids" CERB_WITNESS_SELFTEST_RACE=before-poll helper "$t/pidsleeper" 1 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
left=""
for pid in $(cat "$t/pids" 2>/dev/null); do
  for _ in $(seq 20); do live "$pid" || break; sleep 0.1; done
  live "$pid" && { left="$left $pid"; kill -KILL "$pid" 2>/dev/null; }
done
if [ -s "$t/pids" ] && [ -z "$left" ]; then
  expect "leader exits after the timeout, before the check: not reaped early, group killed" 2 $rc \
    'killed by signal 15 .* not by the 1s watchdog'
  grep -q 'reaped before' "$t/out" && fail "leader exits after the timeout: reaped before the group was killed"
else
  fail "leader exits after the timeout, before the check: left running:${left:- (no run started)}"
fi
CERB_WITNESS_SELFTEST_RACE=reap-early helper "$t/sleeper" 1 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
expect "leader reaped before the cleanup: group not signalled, runner error" 2 $rc \
  'reaped before its process group was killed'

# No child left running, whatever happened to the leader (checks the pids
# in $t/pids after the helper has returned).
none_left() { # label want-rc rc [pattern]
  local left="" pid
  for pid in $(cat "$t/pids" 2>/dev/null); do
    for _ in $(seq 20); do live "$pid" || break; sleep 0.1; done
    live "$pid" && { left="$left $pid"; kill -KILL "$pid" 2>/dev/null; }
  done
  if [ -s "$t/pids" ] && [ -z "$left" ]; then expect "$1" "$2" "$3" "${4:-.}"
  else fail "$1: left running:${left:- (no run started)}"; sed 's/^/    /' "$t/out"; fi
}
# The same early reap, of a leader that has a child: the group is still
# not signalled, but the helper is a child subreaper, so the orphaned
# child is its own and is killed by its pid.
rm -f "$t/pids"
CERB_PIDS="$t/pids" CERB_WITNESS_SELFTEST_RACE=reap-early helper "$t/pidsleeper" 1 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
none_left "leader with a child reaped before the cleanup: the orphan is killed, runner error" 2 $rc \
  'reaped before its process group was killed.*; its orphans were killed'
# A child that leaves the run's process group (setsid) is not reached by
# the group kill; as an orphan of the subreaper helper it is killed too.
defrec='echo "{\"status\":\"Defined\",\"details\":{\"value\":\"Specified(0)\",\"blocked\":false}}"'
fake escaper "setsid sleep 1000 & echo \$! > \"\$CERB_PIDS.tmp\"; mv \"\$CERB_PIDS.tmp\" \"\$CERB_PIDS\"; $defrec"
rm -f "$t/pids"
CERB_PIDS="$t/pids" helper "$t/escaper" 30 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
none_left "a child that left the run's process group is killed (subreaper)" 1 $rc '^p90_loop +none +none '
# A child that left the group and whose process name (comm, set by
# prctl(PR_SET_NAME)) is not UTF-8 and holds a space and parentheses: the
# orphan sweep reads /proc/PID/stat as bytes, takes the parent pid from
# the fields after the last `)`, and kills it (before the twentieth review
# it died of a UnicodeDecodeError on the record of any such process). The
# child records its comm (hex) so the test checks the name was set.
cat > "$t/badcomm.py" <<'PY'
import ctypes, os, sys, time
if ctypes.CDLL(None).prctl(15, b'\xff\xfe) x (\xc3', 0, 0, 0) != 0:
    sys.exit(1)
pids = os.environ['CERB_PIDS']
with open('/proc/self/comm', 'rb') as f, open(pids + '.comm', 'w') as g:
    g.write(f.read().hex())
with open(pids + '.tmp', 'w') as f:
    f.write('%d\n' % os.getpid())
os.rename(pids + '.tmp', pids)
time.sleep(1000)
PY
fake badcomm "setsid python3 -I \"$t/badcomm.py\" &
for _ in \$(seq 100); do [ -s \"\$CERB_PIDS\" ] && break; sleep 0.1; done; $defrec"
rm -f "$t/pids" "$t/pids.comm"
CERB_PIDS="$t/pids" helper "$t/badcomm" 30 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
case $(cat "$t/pids.comm" 2>/dev/null) in
  fffe2920782028c3*) none_left "an orphan whose process name is not UTF-8 is killed (stat read as bytes)" 1 $rc \
                       '^p90_loop +none +none ' ;;
  *) fail "an orphan whose process name is not UTF-8: name not set ($(cat "$t/pids.comm" 2>/dev/null))"
     for pid in $(cat "$t/pids" 2>/dev/null); do kill -KILL "$pid" 2>/dev/null; done ;;
esac

# A launcher that ignores SIGCHLD (inherited across exec): Linux would
# reap the run's leader at once, so the helper resets SIGCHLD to SIG_DFL,
# and the leader, exiting before its child, stays unreaped until the
# group (and the child) is killed. The run also starts with SIGCHLD not
# ignored (SigIgn bit 17 clear).
fake leaver "grep '^SigIgn' /proc/\$\$/status > \"\$CERB_SIGIGN\"; sleep 1000 & echo \$! > \"\$CERB_PIDS.tmp\"; mv \"\$CERB_PIDS.tmp\" \"\$CERB_PIDS\"; $defrec"
rm -f "$t/pids" "$t/sigign"
CERB_PIDS="$t/pids" CERB_SIGIGN="$t/sigign" python3 -I -c 'import os, signal, sys
signal.signal(signal.SIGCHLD, signal.SIG_IGN)
os.execvp(sys.argv[1], sys.argv[1:])' python3 -I "$root/scripts/cerberus_witness.py" --cerberus "$t/leaver" \
  --version fake --bound 30 --expected "$st/EXPECTED" --lean-file /nonexistent --lean-root /nonexistent \
  --lean-check off -- "$probe" > "$t/out" 2>&1; rc=$?
none_left "helper launched with SIGCHLD ignored, leader exits before its child: child killed" 1 $rc \
  '^p90_loop +none +none '
grep -q 'reaped before' "$t/out" && fail "SIGCHLD ignored: the leader was reaped before the cleanup"
m=$(awk '{ print $2 }' "$t/sigign" 2>/dev/null)
if [ -n "$m" ] && [ $(( 0x$m & 0x10000 )) -eq 0 ]; then pass "the run starts with SIGCHLD not ignored"
else fail "the run starts with SIGCHLD not ignored (SigIgn ${m:-?})"; fi

# A lone result record may omit its execution index, but one it has must
# be 0 (an integer).
for x in 0 7 true '"0"'; do
  fake "exec$x" "echo '{\"execution\":$x,\"status\":\"Defined\",\"details\":{\"value\":\"Specified(0)\",\"blocked\":false}}'"
  helper "$t/exec$x" 5 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
  if [ "$x" = 0 ]; then expect "lone record with execution 0: accepted" 1 $rc '^p90_loop +none +none '
  else expect "lone record with execution $x: runner error" 2 $rc "lone record has execution index"; fi
done
helper "$t/defined" 5 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
expect "lone record without an execution index: accepted" 1 $rc '^p90_loop +none +none '
fake twoexec "for i in 0 2; do echo \"{\\\"execution\\\":\$i,\\\"status\\\":\\\"Defined\\\",\\\"details\\\":{\\\"value\\\":\\\"Specified(0)\\\",\\\"blocked\\\":false}}\"; done"
helper "$t/twoexec" 5 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
expect "two records with execution 0, 2: runner error" 2 $rc 'execution indices are not 0..1'

# Malformed output: an Error record with an empty or blank diagnostic is a
# runner error (exit 2), and the other probes are still run.
fake emptymsg 'echo "{\"status\":\"Error\",\"details\":{\"kind\":\"CORE\",\"msg\":\"\"}}"; exit 1'
# The blank msg is the JSON escape \n and a space. The fakes run under
# /bin/sh, and dash's echo (Ubuntu's sh) turns a \n into a newline, which
# would split the record: printf '%s\n' writes it as it is.
fake blankmsg "printf '%s\\n' '{\"status\":\"Error\",\"details\":{\"kind\":\"CORE\",\"msg\":\"\\n \"}}'; exit 1"
for f in emptymsg blankmsg; do
  python3 -I "$root/scripts/cerberus_witness.py" --cerberus "$t/$f" --version fake --bound 5 \
    --expected "$st/EXPECTED" --lean-file /nonexistent --lean-root /nonexistent --lean-check off \
    -- "$probe" "$probe" > "$t/out" 2>&1; rc=$?
  if [ "$(grep -c '^error: .*malformed Error record' "$t/out")" -eq 2 ]; then
    expect "Error record with a $f: runner error, every probe still run" 2 $rc 'summary: 2 probes.* 2 runner errors'
  else fail "Error record with a $f: not diagnosed for both probes"; sed 's/^/    /' "$t/out"; fi
done
# After a Cerberus Error record the host cc checks the probe; a cc that
# stalls is killed at the bound (with its group) and is a runner error
# (exit 2), not `unsupported` (twenty-first review).
fake errrec 'echo "{\"status\":\"Error\",\"details\":{\"kind\":\"CORE\",\"msg\":\"no\"}}"; exit 1'
mkdir -p "$t/stallcc"
printf '#!/bin/sh\necho $$ > "$CERB_PIDS.tmp"; mv "$CERB_PIDS.tmp" "$CERB_PIDS"\nexec sleep 1000\n' > "$t/stallcc/cc"
chmod +x "$t/stallcc/cc"
rm -f "$t/pids"
CERB_PIDS="$t/pids" PATH="$t/stallcc:$PATH" helper "$t/errrec" 2 "$st/EXPECTED" /nonexistent off "$probe"; rc=$?
left=""
for pid in $(cat "$t/pids" 2>/dev/null); do live "$pid" && { left=$pid; kill -KILL "$pid"; }; done
if [ ! -s "$t/pids" ]; then fail "stalling host cc after an Error record: fake cc not run"
elif [ -n "$left" ]; then fail "stalling host cc after an Error record: cc left running ($left)"
else expect "stalling host cc after an Error record: killed at the bound, runner error" 2 $rc \
  'host cc -fsyntax-only still running at the 2s bound'; fi
# A deeply nested JSON record (json raises RecursionError, not ValueError).
# From Python 3.14 the recursion check is on the C stack's size, so the
# depth json reaches grows with the stack limit (100000 levels parse
# under 16 MiB, and 10^6 under an unlimited stack): the witness runs here
# with its stack limit at most 8 MiB as ulimit -s reports it, in whole
# KiB (8192, the usual default, which a runner may raise: a larger or
# unlimited soft limit is lowered to it, and a limit that cannot be read
# or lowered fails the case), and the record is 10^6 levels deep, so that
# json fails on every Python.
# The fake writes ASCII bytes under python3 -I, so that no PYTHON*
# variable (an output encoding with a BOM, say) makes the line fail to
# parse for another reason.
fake deepjson 'python3 -I -c "import sys; sys.stdout.buffer.write(b\"[\" * 1000000 + b\"]\" * 1000000 + b\"\\n\")"'
(s=$(ulimit -S -s) && { [ "$s" = unlimited ] || [[ "$s" =~ ^[0-9]+$ ]]; } || exit 98
 if [ "$s" = unlimited ] || [ "$s" -gt 8192 ]; then ulimit -S -s 8192 || exit 99; fi
 helper "$t/deepjson" 5 "$st/EXPECTED" /nonexistent off "$probe"); rc=$?
if [ "$rc" -eq 98 ]; then fail "deeply nested JSON record: the stack limit cannot be read"
elif [ "$rc" -eq 99 ]; then fail "deeply nested JSON record: the stack limit ($(ulimit -S -s)) cannot be lowered to 8 MiB"
else expect "deeply nested JSON record: runner error" 2 $rc 'non-JSON output line'; fi
# An EXPECTED file that is not UTF-8: a setup error (2), not a traceback.
printf '\xff\xfe\n' > "$t/BADEXP"
helper "$t/defined" 5 "$t/BADEXP" /nonexistent off "$probe"; rc=$?
expect "EXPECTED not UTF-8: setup error" 2 $rc '^error: '
# A probe must be self-contained (twenty-fourth review): only the probe
# file is snapshotted, so a quoted include of a file beside it (in any
# spelling, or through a macro) is a setup error naming the directive; a
# system header is fine.
mkdir "$t/inc"; printf 'int local_x;\n' > "$t/inc/local.h"
for d in '#include "local.h"' '  #  include"local.h"' '%:include "local.h"' '??=include "local.h"' \
         '#inc\\\nlude "local.h"' '#define H "local.h"\n#include H' '/* c */ #include_next "local.h"'; do
  printf '// spike-verdict: none\n%b\nint main(void) { return 0; }\n' "$d" > "$t/inc/p94_local.c"
  helper "$t/defined" 5 "$st/EXPECTED" /nonexistent off "$t/inc/p94_local.c"; rc=$?
  expect "probe with ${d//\\n/ }: not self-contained, setup error" 2 $rc 'p94_local.c .*not self-contained: line [23] has .*(include|H)'
done
# A comment is replaced by a space before directives are matched
# (twenty-fifth review: `#/**/include "local.h"` is a directive), but not
# inside a string literal or character constant (so a `/*` in one cannot
# hide the directive after it), nor after a digit separator.
for d in '#/**/include "local.h"' '%:/* c */include "local.h"' '#/* a\n b */include "local.h"' \
         '# // c\ninclude "local.h"' 'const char *s = "/*";\n#/**/include "local.h"\n// */' \
         "char c = '\"'; const char *s = \"/*\";\n#/**/include \"local.h\"\n// */" \
         "int n = 1'000; const char *s = \"'/*\";\n#/**/include \"local.h\"\n// */" \
         '#inc/**/lude "local.h"\n#include/**/"local.h"'; do
  printf '// spike-verdict: none\n%b\nint main(void) { return 0; }\n' "$d" > "$t/inc/p94_local.c"
  helper "$t/defined" 5 "$st/EXPECTED" /nonexistent off "$t/inc/p94_local.c"; rc=$?
  expect "probe with ${d//\\n/ }: not self-contained, setup error" 2 $rc 'p94_local.c .*not self-contained: line [234] has .*include'
done
printf '// spike-verdict: none\n#/**/include /* c */ <stdint.h>\nint main(void) { return 0; }\n' > "$t/inc/p94_local.c"
helper "$t/defined" 5 "$st/EXPECTED" /nonexistent off "$t/inc/p94_local.c"; rc=$?
expect "probe including a system header through comments: run (NEW)" 1 $rc '^p94_local +none +none +agree +NEW '
printf '// spike-verdict: none\n#include <stdint.h>\nint main(void) { return 0; }\n' > "$t/inc/p94_local.c"
helper "$t/defined" 5 "$st/EXPECTED" /nonexistent off "$t/inc/p94_local.c"; rc=$?
expect "probe including only a system header: run (NEW)" 1 $rc '^p94_local +none +none +agree +NEW '
rm -rf "$t/inc"

# The Lean check, on a probe Cerberus (faked) finds defined. The check
# file must have the fixed format, list exactly EXPECTED's in-overlap
# verdicts, and be imported by the root module.
cp "$probe" "$t/p91_def.c"
echo 'p91_def  none  none  agree  1 | Specified(0)' > "$t/EXPECTED"
echo 'import VerifiedCC.Spike.WitnessCheck' > "$t/Root.lean"
head='/-
Copyright (c) 2026 Lean FRO, LLC.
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
sha91=$(sha256sum "$t/p91_def.c" | cut -d' ' -f1)
h91="example : p91_source_sha256 = \"$sha91\" := rfl"
ok91='example (fm : FloatModel) : VerdictNone fm p91 0 [] := probe_p91_none fm'
lean "$h91" "$ok91"
lh auto "$t/Root.lean"; rc=$?
expect "lean check: the line with the recorded verdict, the probe unchanged" 0 $rc '^p91_def .* ok +1 exec'
# The translation is bound to the probe's C source by its sha256: a
# same-named probe with other contents (here `return 2;`) is refused until
# the translation is re-reviewed, whatever Cerberus says of it.
mkdir "$t/other"; printf '// spike-verdict: none\nint main(void) { return 2; }\n' > "$t/other/p91_def.c"
python3 -I "$root/scripts/cerberus_witness.py" --cerberus "$t/defined" --version fake --bound 5 \
  --expected "$t/EXPECTED" --lean-file "$t/W.lean" --lean-root "$t/Root.lean" --lean-check auto \
  -- "$t/other/p91_def.c" > "$t/out" 2>&1; rc=$?
expect "lean check: a same-named probe with another source is refused (re-review)" 1 $rc \
  '^p91_def .* STALE '
grep -q "lean: p91_def: the C source has sha256 .* re-review the translation" "$t/out" ||
  fail "lean check: the stale probe's message asks for a re-review"
lean "$h91" 'example (fm : FloatModel) : VerdictEvery fm p91 := probe_p91_every fm'
lh auto "$t/Root.lean"; rc=$?
expect "lean check: the line has another verdict" 1 $rc 'found probe_p91_every'
lean "$h91" "$ok91" "${h91//p91/p92}" 'example (fm : FloatModel) : VerdictEvery fm p92 := probe_p92_every fm'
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
$ok91" "$ok91" "$h91" "$h91
$h91" "$h91
$ok91" "${h91/rfl/by decide}" "${h91/$sha91/${sha91^^}}" "${h91//p91/p92}"; do
  lean "$bad" "$h91" "$ok91"
  lh auto "$t/Root.lean"; rc=$?
  expect "lean check refuses: $(head -1 <<<"$bad")" 2 $rc 'fixed format'
done
lean "$h91" "$ok91"; sed -i 's|^# Check$|# Check /- nested|' "$t/W.lean"
lh auto "$t/Root.lean"; rc=$?
expect "lean check refuses: a comment opened inside the docstring" 2 $rc 'comment delimiter'
lean "$h91" "$ok91"; echo 'theorem x : True := trivial' >> "$t/W.lean"
lh auto "$t/Root.lean"; rc=$?
expect "lean check refuses: text after the namespace" 2 $rc 'after the end'
lean "$h91" "$ok91"
echo '-- import VerifiedCC.Spike.WitnessCheck' > "$t/NoRoot.lean"
lh auto "$t/NoRoot.lean"; rc=$?
expect "lean check: check file not imported by the root module" 2 $rc 'does not import'
# The import must be a real one in the root's import header: one inside a
# block comment, a nested block comment (closing the inner one does not
# end it), a doc comment, a line comment, after a module docstring (a
# command, so Lean rejects an import after it) or after the first command
# is refused; real ones are accepted, also after a block comment whose
# `--` does not hide its `-/`, after a block comment containing `/-!`,
# after a line comment containing `/-`, and among other imports. (Each
# case was checked against `lean` on a scratch file.)
imp='import VerifiedCC.Spike.WitnessCheck'
for bad in "/-
$imp
-/" "/- outer /- inner -/
$imp
-/" "/-- doc
$imp -/
def x := 0" "/-! module doc -/
$imp" "--$imp" "import VerifiedCC.Spike.WitnessProbes
def x := 0
$imp" "importVerifiedCC.Spike.WitnessCheck" "import VerifiedCC.Spike.WitnessCheckX"; do
  printf '%s\n' "$bad" > "$t/NoRoot.lean"
  lh auto "$t/NoRoot.lean"; rc=$?
  expect "lean check: import refused: $(tr '\n' ' ' <<<"$bad" | cut -c1-60)" 2 $rc 'does not import'
done
for good in "/- /- -/ -- -/
$imp" "/- /-! -/ -/
$imp" "-- x /-
$imp" "/-
Copyright
-/
import VerifiedCC.Spike.WitnessProbes
$imp" "/- a /- b -/ -/ $imp -- x" "module
public import VerifiedCC.Spike.WitnessProbes
-- c
$imp
def x := 0"; do
  printf '%s\n' "$good" > "$t/Root2.lean"
  lh auto "$t/Root2.lean"; rc=$?
  expect "lean check: import accepted: $(tr '\n' ' ' <<<"$good" | cut -c1-60)" 0 $rc
done
rm -f "$t/Root2.lean"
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
# The same, with p01_roundtrip_exposed.c replaced by a same-named probe of
# other contents: refused, since its translation was not reviewed against it.
mkdir "$t/p01"; printf '// spike-verdict: none\nint main(void) { return 2; }\n' > "$t/p01/p01_roundtrip_exposed.c"
python3 -I "$root/scripts/cerberus_witness.py" --cerberus "$t/defined" --version fake --bound 5 \
  --expected "$root/tests/cerberus/EXPECTED" --lean-file "$root/VerifiedCC/Spike/WitnessCheck.lean" \
  --lean-root "$root/VerifiedCC.lean" --lean-check on -- "$t/p01/p01_roundtrip_exposed.c" \
  > "$t/out" 2>&1; rc=$?
expect "repository WitnessCheck.lean: a same-named replacement of p01 is refused" 1 $rc \
  'lean: p01_roundtrip_exposed: the C source has sha256 .* re-review'

# The probe is read once (twenty-third review): the verdict and the hash
# come from those bytes, and Cerberus and the host cc are given only a
# private snapshot of them, never the original pathname. Each fake below
# first replaces the original probe (as a concurrent writer would, after
# the helper has read it) and records the path it was given; it reports
# a result only if that path is not the original and still holds the
# original bytes, so a helper that ran the original would see the swap.
mkdir "$t/swap"; cp "$probe" "$t/swap/p90_loop.c"; cp "$probe" "$t/swap.orig"
swapfake() { # name record-to-print: replace the original, check the given path
  fake "$1" "for a; do last=\$a; done
printf 'int main(void) { return *(int *)0; }\\n' > '$t/swap/p90_loop.c'
echo \"\$last\" > '$t/swap.arg'
if [ \"\$last\" != '$t/swap/p90_loop.c' ] && cmp -s \"\$last\" '$t/swap.orig'; then $2
else echo '{\"status\":\"Undefined\",\"details\":{\"ub\":\"SWAPPED\"}}'; exit 1; fi"
}
swapfake swapdef "$defrec"
cp "$t/swap.orig" "$t/swap/p90_loop.c"
helper "$t/swapdef" 30 "$st/EXPECTED" /nonexistent off "$t/swap/p90_loop.c"; rc=$?
expect "a probe replaced after it is read: Cerberus runs the snapshot of what was read" 1 $rc \
  '^p90_loop +none +none +agree +CHANGED +off +1 exec: Specified\(0\)$'
grep -q '^/.*/p90_loop.c$' "$t/swap.arg" && [ ! -e "$(cat "$t/swap.arg")" ] \
  && pass "the snapshot is a private copy, removed afterwards" \
  || fail "the snapshot is a private copy, removed afterwards ($(cat "$t/swap.arg"))"
# The host cc check (on a Cerberus Error record) is given the snapshot too:
# a fake cc on PATH replaces the original and accepts only the snapshot.
mkdir "$t/ccbin"
cat > "$t/ccbin/cc" <<SH
#!/bin/sh
for a; do last=\$a; done
printf 'not C\\n' > '$t/swap/p90_loop.c'
echo "\$last" > '$t/swap.ccarg'
[ "\$last" != '$t/swap/p90_loop.c' ] && cmp -s "\$last" '$t/swap.orig'
SH
chmod +x "$t/ccbin/cc"
swapfake swaperr "echo '{\"status\":\"Error\",\"details\":{\"kind\":\"desugar\",\"msg\":\"unsupported\"}}'; exit 1"
cp "$t/swap.orig" "$t/swap/p90_loop.c"
PATH="$t/ccbin:$PATH" helper "$t/swaperr" 30 "$st/EXPECTED" /nonexistent off "$t/swap/p90_loop.c"; rc=$?
expect "a probe replaced after it is read: the host cc checks the snapshot" 1 $rc \
  '^p90_loop +none +unsupported +known-disagreement +CHANGED +off +1 exec: desugar: unsupported$'
grep -q '^/.*/p90_loop.c$' "$t/swap.ccarg" && [ "$(cat "$t/swap.ccarg")" != "$t/swap/p90_loop.c" ] \
  && pass "the host cc is not given the original pathname" \
  || fail "the host cc is not given the original pathname ($(cat "$t/swap.ccarg" 2>/dev/null))"

# The wrapper with --lean-check and no WitnessCheck.lean: a setup error
# (exit 2), found before Lake is invoked (twenty-first review). It runs
# from a copy of the scripts in a scratch root that has no check file, with
# a fake opam whose switch holds a fake cerberus of the pinned version, and
# a fake lake that records any invocation.
fr="$t/fakeroot"; mkdir -p "$fr/scripts" "$fr/tests/cerberus" "$t/fsw/bin" "$t/fbin"
cp "$root/scripts/cerberus-witness.sh" "$root/scripts/cerberus_witness.py" "$fr/scripts/"
cp "$root/tests/cerberus/EXPECTED" "$fr/tests/cerberus/"
pin=$(sed -n 's/^pinned_version=\([^ ]*\).*/\1/p' "$root/scripts/cerberus-witness.sh")
printf '#!/bin/sh\necho %s\n' "$pin" > "$t/fsw/bin/cerberus"
cat > "$t/fbin/opam" <<SH
#!/bin/sh
case "\$1" in
  switch) echo cerberus ;;
  env) echo "OPAM_SWITCH_PREFIX='$t/fsw'; export OPAM_SWITCH_PREFIX; PATH='$t/fsw/bin':\\\$PATH; export PATH" ;;
  var) echo "$t/fsw" ;;
  *) exit 1 ;;
esac
SH
printf '#!/bin/sh\ntouch "%s/lake-ran"\nexit 1\n' "$t" > "$t/fbin/lake"
chmod +x "$t/fsw/bin/cerberus" "$t/fbin/opam" "$t/fbin/lake"
rm -f "$t/lake-ran"
OPAM="$t/fbin/opam" CERB_OPAM_SWITCH=cerberus PATH="$t/fbin:$PATH" \
  "$fr/scripts/cerberus-witness.sh" --lean-check "$probe" > "$t/out" 2>&1; rc=$?
if [ -e "$t/lake-ran" ]; then fail "wrapper --lean-check, no WitnessCheck.lean: lake was invoked"
else expect "wrapper --lean-check, no WitnessCheck.lean: setup error before lake" 2 $rc \
  'lean-check: .*WitnessCheck.lean does not exist'; fi
# The wrapper with a malformed WitnessCheck.lean (one that would not even
# parse) and Lake on PATH: the helper's format check runs first, so this is
# a setup error (exit 2) and Lake is not invoked (twenty-second review),
# with --lean-check and by default.
mkdir -p "$fr/VerifiedCC/Spike"
printf 'this is not Lean (\n' > "$fr/VerifiedCC/Spike/WitnessCheck.lean"
echo 'import VerifiedCC.Spike.WitnessCheck' > "$fr/VerifiedCC.lean"
for mode in --lean-check ""; do
  rm -f "$t/lake-ran"
  OPAM="$t/fbin/opam" CERB_OPAM_SWITCH=cerberus PATH="$t/fbin:$PATH" \
    "$fr/scripts/cerberus-witness.sh" $mode "$probe" > "$t/out" 2>&1; rc=$?
  if [ -e "$t/lake-ran" ]; then fail "wrapper ${mode:-(default)}, malformed WitnessCheck.lean: lake was invoked"
  else expect "wrapper ${mode:-(default)}, malformed WitnessCheck.lean: setup error before lake" 2 $rc \
    'WitnessCheck.lean:1: expected the line .*fixed format'; fi
done
rm -rf "$fr/VerifiedCC" "$fr/VerifiedCC.lean"

# The real binary on a probe that loops forever, on one with an
# unspecified order of calls of which one divides by zero, and on a valid
# C11 program it rejects (no EXPECTED entries, so 1, each row NEW).
opam=${OPAM:-$HOME/.local/bin/opam}
if { [ -x "$opam" ] || opam=$(command -v opam); } &&
   "$opam" switch list --short 2>/dev/null | has -xF "${CERB_OPAM_SWITCH:-cerberus}"; then
  "$root/scripts/cerberus-witness.sh" -t 2 --no-lean-check "$probe" > "$t/out" 2>&1; rc=$?
  expect "real cerberus, infinite loop, 2s bound: exhausted" 1 $rc '^p90_loop +none +exhausted '
  "$root/scripts/cerberus-witness.sh" --no-lean-check "$st/p92_order_some.c" > "$t/out" 2>&1; rc=$?
  expect "real cerberus, unspecified call order, one UB: some" 1 $rc \
    '^p92_order_some +some +some +agree +NEW +off +2 exec: Specified\(1\); UB045a_division_by_zero$'
  "$root/scripts/cerberus-witness.sh" --no-lean-check "$st/p93_complex_unsupported.c" > "$t/out" 2>&1; rc=$?
  expect "real cerberus, _Complex (valid C11): unsupported" 1 $rc \
    '^p93_complex_unsupported +none +unsupported +known-disagreement +NEW +off +1 exec: desugar: .*_Complex'
else
  echo "SKIP real cerberus (switch not installed)"
fi

[ "$fails" -eq 0 ] && echo "selftest: all passed" || echo "selftest: $fails failed"
[ "$fails" -eq 0 ]
