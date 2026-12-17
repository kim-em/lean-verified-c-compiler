#!/usr/bin/env bash
# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
#
# codegen-baseline.sh [--reps N] [--seeds N] [--timeout SECS] [--cc PATH] [--corpus DIR] [--out FILE]:
# code size and compile time of lean-cc on the test corpus
# (docs/BENCHMARKS.md, *Code size and compile time on the test corpus*;
# docs/design/SSA.md, *The baseline*). Build the compiler first with
# `lake build lean-cc`: the script measures whatever binary is there.
#
# The corpus is every C source under DIR/tests (DIR is the repository by
# default; `--corpus` names another checkout: the smoke tests' fixture, or
# the baseline's commit for a same-input comparison) that is not generated output
# (tests/out), not an intake rejection test (tests/intake/reject) and not
# a build-system fixture (tests/build-systems, whose `config.h` the build
# systems generate), plus the difftest generator's programs at seeds 1..N
# (default 50, at most 100000; 0 for none) with the default features and
# with `+loops,+switch,+goto`, by DIR's own generator
# (DIR/tests/difftest/gen_slice.py). Each file is compiled with `lean-cc -c` N
# times (default 3, from 1 to 1000). Code size is the object's `.text`
# size (all sections named `.text`, summed). Compile time is the median over the repetitions (the mean of the
# two middle readings, rounded down, for an even count) of the
# `compileUnit` pass of `--time-report` (the verified pipeline and the
# rendering of its assembly text, which Driver/CUnit.lean's `emitText`
# does inside the timed interval; without the frontend and the
# assembler) and of the whole invocation's wall time on
# a monotonic clock.
#
# Output (TSV, one row per file, sorted by name): file, status, text
# bytes, compileUnit ns (median), wall ns (median). The status is `ok`,
# `rejected` (every repetition exits 1, with the driver's rejection,
# `outside the slice (...)`, `rejected by lean-c-frontend`, a
# deliberate refusal `... outside the verified subset` or a constraint
# violation `violates a constraint (C17 ...)`, as its last diagnostic,
# matched by the message's end, not anywhere in the line, which starts
# with the source path,
# no missing include and no bug or infrastructure diagnostic), or
# `failed` (anything else: a crash, a Lean panic (`PANIC at ...`) or
# uncaught exception (not a diagnostic whose file name begins so), a
# bug or infrastructure diagnostic (an error identified as a
# preprocessor failure `[cpp.failed]`, an internal error
# `[internal....]` and the like, as tests/build-systems/lib.sh counts
# them, a preprocessor resource limit, an unreadable source, or a
# `lean-cc:` line reporting a bug) whatever the exit status
# and even before a rejection, an assembler failure, a missing include,
# a missing object or one that is not an ELF64 relocatable object or
# whose section table or sections extend past its end or that `ld -r`
# refuses, a time report
# without a valid positive integer `compileUnit:` reading, or
# repetitions that disagree on the outcome or on the size).
# A last row `TOTAL` sums the `ok` rows. Rejected files stay in the
# table, so that a later PR that accepts more is visible. If any file
# failed, the script prints its diagnostics and exits 1 after writing the
# table, so a failure cannot pass for a rejection. Without `--out` the
# table goes to the inherited standard output, which is not reopened
# (so `>>` appends).
#
# Scope. The status column is a development aid, untrusted and outside
# every proof: it assumes the lean-cc built from this tree (or a wrapper
# that only adds its own options), run on the checked-in corpus and the
# generator's programs, whose paths and `#line` names do not imitate the
# driver's messages. It does not try to classify correctly a compiler or
# wrapper that misreports its own outcome, a source crafted so that a
# diagnostic's text or file name reads like one of the driver's bug,
# panic or rejection lines, or a malformed object that `ld -r` accepts;
# the cases above that go beyond that assumption are kept, but more are
# not sought. Signal and interrupt robustness covers SIGINT and SIGTERM
# to the script's process group only; other ways of stopping the run are
# out of scope (a SIGTERM or SIGHUP to the script alone is forwarded as
# well). A run started in the background by a non-interactive shell
# inherits SIGINT ignored, which bash cannot trap: stop such a run with
# SIGTERM. Misuse of the script's own arguments is also out of scope:
# an --out or --corpus that aliases the script, a measured source or
# each other; an empty or odd corpus; an unwritable or special output
# path. A hostile or unusual inherited environment is out of scope too:
# ignored or blocked signals, binutils or GCC environment variables
# (GNUTARGET, GCC_EXEC_PREFIX and the like), a launch directory with odd
# characters, a runner that dies at startup. The guards already present
# for some of these are kept, but no more are sought. A finding that could make a correct invocation
# report a wrong number or a wrong classification is in scope.
set -euo pipefail
unset CDPATH   # `cd` would print the directory it found through CDPATH

root=$(cd -P "$(dirname "$0")/.." && pwd -P)   # physically, as the filesystem resolves `link/..`
corpus=$root
cc="$root/.lake/build/bin/lean-cc"
reps=3
seeds=50
timeout=600
out=
usage() { echo "usage: $0 [--reps N] [--seeds N] [--timeout SECS] [--cc PATH] [--corpus DIR] [--out FILE]" >&2; exit 2; }
while [ $# -gt 0 ]; do
  case "$1" in
    --reps|--seeds|--timeout|--cc|--corpus|--out) [ $# -ge 2 ] || usage ;;
  esac
  case "$1" in
    --reps) reps=$2; shift 2 ;;
    --seeds) seeds=$2; shift 2 ;;
    --timeout) timeout=$2; shift 2 ;;
    --cc) cc=$2; shift 2 ;;
    --corpus) corpus=$2; shift 2 ;;
    --out) out=$2; shift 2 ;;
    *) usage ;;
  esac
done
# Digits only, and at most 6 of them, so that Bash's arithmetic can hold them.
case "$reps" in ''|*[!0-9]*|???????*) echo "--reps: not a number from 1 to 1000: $reps" >&2; exit 2 ;; esac
case "$seeds" in ''|*[!0-9]*|???????*) echo "--seeds: not a number from 0 to 100000: $seeds" >&2; exit 2 ;; esac
[ "$((10#$reps))" -ge 1 ] && [ "$((10#$reps))" -le 1000 ] || { echo "--reps: not a number from 1 to 1000: $reps" >&2; exit 2; }
[ "$((10#$seeds))" -le 100000 ] || { echo "--seeds: not a number from 0 to 100000: $seeds" >&2; exit 2; }
case "$timeout" in ''|*[!0-9]*|??????*) echo "--timeout: not a number of seconds from 1 to 86400: $timeout" >&2; exit 2 ;; esac
[ "$((10#$timeout))" -ge 1 ] && [ "$((10#$timeout))" -le 86400 ] || { echo "--timeout: not a number of seconds from 1 to 86400: $timeout" >&2; exit 2; }
reps=$((10#$reps)); seeds=$((10#$seeds)); timeout=$((10#$timeout))
case "$cc" in /*) ;; *) cc="$PWD/$cc" ;; esac
[ -x "$cc" ] || { echo "$cc: not built; run lake build lean-cc" >&2; exit 1; }
command -v ld > /dev/null || { echo "ld: not found (each object is checked with ld -r)" >&2; exit 2; }
# Resolved physically first (`cd -P`), so that the checks below and the
# scan see the same tree: a logical `cd` would collapse `link/..` to the
# directory holding the link, while the file system follows the link.
corpus=$(cd -P "$corpus" 2> /dev/null && pwd -P) || { echo "--corpus: no such directory" >&2; exit 2; }
[ -d "$corpus/tests" ] || { echo "$corpus/tests: no such directory" >&2; exit 2; }
# find does not follow a starting point that is a symbolic link, so a
# linked tests/ would give an empty corpus: refused.
[ ! -L "$corpus/tests" ] || { echo "$corpus/tests: a symbolic link (not followed; give its target as --corpus's tests/)" >&2; exit 2; }
# (absolute: each compilation runs in its source's directory)

work=$(mktemp -d "${TMPDIR:-/var/tmp}/codegen-baseline.XXXXXX")
# stage: the generated program being written (this run's own name,
# with its PID), removed if the run stops while writing it.
stage=
trap 'rm -rf "$work" ${stage:+"$stage"}' EXIT
# Cancellation: the runner (run.py, below) is waited for in the
# background, so that a signal to this script alone runs the trap at
# once rather than after the compilation; the trap forwards it as
# SIGTERM to the runner, which kills the compiler's process group, and
# exits with the signal's status. A signal that arrives while the
# runner is being launched, before its PID is known, is held (`pending`)
# and acted on as soon as `runner` is set.
runner=
launching=
pending=
cancel() {
  if [ -n "$runner" ]; then
    # Signalled only while bash still lists it as a running job: once
    # bash has reaped it (it may exit just as the signal arrives), its
    # PID could be another process's.
    local live
    live=$(jobs -rp)
    case $'\n'"$live"$'\n' in *$'\n'"$runner"$'\n'*) kill -TERM "$runner" 2> /dev/null || true ;; esac
    wait "$runner" 2> /dev/null || true
  elif [ -n "$launching" ]; then pending=$1; return 0
  fi
  exit "$1"
}
trap 'cancel 129' HUP
trap 'cancel 130' INT
trap 'cancel 143' TERM
work=$(cd "$work" && pwd)   # absolute (TMPDIR may be relative): compilations run elsewhere
mkdir -p "$work/tmp"
export TMPDIR="$work/tmp"   # the compiler's, absolute: it runs in its source's directory
# The search paths of the environment (tools, include files, GCC's own
# tool and library directories), relative
# entries anchored at where the script was started: each compilation
# runs in its source's directory. An empty entry is the current
# directory. Prefixed, not normalised: `link/..` is resolved by the
# filesystem, through the link, as it would be without the script.
# An entirely empty CPATH or C_INCLUDE_PATH names no directory (the
# frontend's splitSearchPath), so it is left as it is; for the others an
# empty value, set, is the current directory, as for GCC.
for v in PATH CPATH C_INCLUDE_PATH COMPILER_PATH LIBRARY_PATH; do
  [ -n "${!v+x}" ] || continue
  case "$v:${!v}" in CPATH: | C_INCLUDE_PATH:) continue ;; esac
  # A relative entry cannot be anchored at a directory whose name holds
  # the separator `:`: refused rather than split into two entries.
  val=$(python3 -I -c '
import os, sys
c = os.getcwd()
es = sys.argv[1].split(":")
if ":" in c and any(not e.startswith("/") for e in es):
    sys.exit("codegen-baseline: %s has a relative entry, which cannot be anchored at %s (a \":\" in its name)" % (sys.argv[2], c))
print(":".join(e if e.startswith("/") else os.path.join(c, e) if e else c for e in es))' "${!v}" "$v") || exit 2
  export "$v=$val"
done
# GCC_EXEC_PREFIX is one prefix, not a list: a relative one is anchored
# the same way, its trailing slash kept.
if [ -n "${GCC_EXEC_PREFIX-}" ] && [ "${GCC_EXEC_PREFIX#/}" = "$GCC_EXEC_PREFIX" ]; then
  export GCC_EXEC_PREFIX="$PWD/$GCC_EXEC_PREFIX"
fi

# The corpus.
list="$work/list"
# The excluded trees are pruned at their roots: find never enters them.
# NUL-separated, so that no name is split; a name with a tab, a carriage
# return or a new line, which would corrupt the TSV, is refused.
(cd "$corpus" && find tests \( -path tests/out -o -path tests/intake/reject -o -path tests/build-systems \) -prune \
  -o -type f -name '*.c' -print0) > "$work/list0"   # regular files only, symlinks not followed
python3 -I -c '
import sys
names = open(sys.argv[1], "rb").read().split(b"\0")[:-1]
bad = [n for n in names if any(c in n for c in b"\t\r\n")]
if bad:
    sys.exit("codegen-baseline: a corpus path contains a tab, a carriage return or a new line: %r" % bad[0])
sys.stdout.buffer.write(b"".join(n + b"\n" for n in sorted(names)))
' "$work/list0" > "$list" || exit 2
# The table must not replace a source it measures (directly, through a
# symbolic link or as a hard link): refused before anything is compiled.
if [ -n "$out" ] && [ -e "$out" ]; then
  while IFS= read -r f; do
    if [ "$out" -ef "$corpus/$f" ]; then echo "--out $out: is the corpus source $f" >&2; exit 2; fi
  done < "$list"
fi
# The generator of the corpus measured, not of this checkout: a
# same-input comparison (docs/BENCHMARKS.md) needs the same programs.
gen="$corpus/tests/difftest/gen_slice.py"
if [ "$seeds" -gt 0 ] && [ ! -f "$gen" ]; then echo "$gen: no such file (needed for --seeds $seeds)" >&2; exit 2; fi
if [ "$seeds" -gt 0 ] && [ -n "$out" ] && [ -e "$out" ] && [ "$out" -ef "$gen" ]; then
  echo "--out $out: is the corpus generator $gen" >&2; exit 2
fi
# Written at a stable path in the corpus's build/ (ignored by git,
# outside tests/, so the scan does not see it and tests/run.sh, which
# clears tests/out, does not remove it), not in this run's temporary
# directory: the
# driver hashes a source's canonical path into its symbol names
# (CUnit.tagOf), so the generated programs must have the same paths in
# the two runs of a comparison, or the compilers render different
# assembly for the same C. Each file is written beside its place and
# renamed into it, so a concurrent run reads a whole file.
gendir="$corpus/build/codegen-baseline/gen"
if [ "$seeds" -gt 0 ]; then
  mkdir -p "$gendir" || { echo "$gendir: cannot be created (the generated programs live there)" >&2; exit 2; }
fi
s=1
while [ "$s" -le "$seeds" ]; do
  # A generator failure stops the run: the file left at the stable path
  # by an earlier run must not be measured as this one's.
  for v in "slice:" "ctl:--features +loops,+switch,+goto"; do
    name=${v%%:*}
    stage="$gendir/.$name-$s.c.$$"
    # Waited for in the background, as the compiler's runner is, so that
    # a signal to this script alone is acted on at once (`cancel` stops
    # the generator) rather than after the generator exits.
    grc=0
    launching=1
    # shellcheck disable=SC2086
    python3 -I "$gen" --seed "$s" ${v#*:} > "$stage" &
    runner=$!
    launching=
    if [ -n "$pending" ]; then cancel "$pending"; fi
    wait "$runner" || grc=$?
    runner=
    if [ "$grc" -ne 0 ] || ! mv -f "$stage" "$gendir/$name-$s.c"; then
      echo "codegen-baseline: the generator failed for $name-$s.c" >&2; exit 2
    fi
    stage=
  done
  printf 'gen/slice-%s.c\ngen/ctl-%s.c\n' "$s" "$s" >> "$list"
  s=$((s + 1))
done
# An empty corpus (a wrong --corpus, say) is not a measurement.
[ -s "$list" ] || { echo "codegen-baseline: no sources to measure in $corpus/tests (and --seeds 0)" >&2; exit 2; }

# run.py DIR ERR MARK SECS CMD...: runs CMD in DIR with stdin empty (not
# the corpus list the loop reads), stdout discarded and stderr to ERR,
# prints its wall time in ns on a monotonic clock (a blocking wait, so the
# time has no polling delay), exits with its status (128 + the signal if
# killed). CMD runs in a process group of its own; after SECS seconds a
# timer kills that group (CMD and the assembler or preprocessor it
# started), creates the file MARK and exits 124. Interrupted (SIGINT,
# SIGTERM, SIGHUP: Ctrl-C reaches this script's group, not CMD's), it
# kills CMD's group too before dying of the signal, so nothing is left
# running. Its descendants in sessions of their own (the frontend's host
# gcc -E, cpp := .external, and its cc1) are killed too: run.py is their
# subreaper, so an orphan becomes its child, and every live child is
# killed until none is left.
cat > "$work/run.py" <<'PY'
import ctypes, os, signal, subprocess, sys, threading, time
# PR_SET_CHILD_SUBREAPER (Linux): the orphans of CMD's tree are this
# process's children, never init's, and so stay findable (and their IDs
# unreusable until reaped here).
if ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0) != 0:
    sys.exit("run.py: cannot become a subreaper (prctl PR_SET_CHILD_SUBREAPER)")
# The children are found by the tasks' `children` files (`children`),
# which a kernel without CONFIG_PROC_CHILDREN lacks: then an empty list
# would prove nothing, so the run is refused before CMD starts.
try:
    open(f"/proc/self/task/{os.getpid()}/children", "rb").close()
except OSError as x:
    sys.exit(f"run.py: cannot list this process's children (/proc/self/task/*/children: {x.strerror}; a kernel with CONFIG_PROC_CHILDREN is needed)")
# An ignored SIGCHLD, inherited, would make the kernel reap the compiler
# before waitid sees it: reset to the default.
signal.signal(signal.SIGCHLD, signal.SIG_DFL)
d, err, mark, secs, cmd = sys.argv[1], sys.argv[2], sys.argv[3], int(sys.argv[4]), sys.argv[5:]
procs = []
cancelled = []
# The group is signalled only while its leader is unreaped (running or a
# zombie), so its ID cannot have been reused by an unrelated group:
# after the reap `procs` is emptied, and killgrp does nothing.
def killgrp():
    for p in procs:
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    killrest()
def children():  # this process's children, live and zombie
    # Its tasks' `children` files (Linux), read in microseconds: a scan
    # of all of /proc can take longer than a short-lived child lives, and
    # see only zombies while a new child runs.
    me, live, dead, ks = os.getpid(), [], [], set()
    for t in os.listdir("/proc/self/task"):
        try:
            ks.update(int(x) for x in open(f"/proc/self/task/{t}/children", "rb").read().split())
        except FileNotFoundError:
            pass  # a thread that has just exited
    for q in ks:
        try:
            # Bytes: a process name (comm, truncated at a byte) need not
            # be UTF-8; the fields after it are ASCII.
            st = open(f"/proc/{q}/stat", "rb").read()
        except OSError:
            continue
        f = st[st.rindex(b")") + 2:].split()
        if int(f[1]) == me:
            (dead if f[0] == b"Z" else live).append(q)
    return live, dead
# Every live child is killed and every zombie but CMD's reaped (CMD's is
# reaped below), round after round, until a scan finds neither, taken
# after CMD's exit was observed: a child that dies leaves its children to
# this subreaper (at its exit, before it is a zombie), so a scan that
# still sees a child, live or zombie, is followed by another, and an
# empty one begun after CMD (and every other child) had exited has left
# no descendant. A scan begun earlier can miss a child CMD's exit hands
# over. A zombie is reaped without waiting: a thread-group leader shows Z
# while its other threads still run, and is then killed instead (SIGKILL
# ends the whole group). A child's ID cannot be reused while it is
# unreaped, so only this tree is signalled; and one pass at a time runs
# (`cleaning`: the watchdog's and the main thread's; a signal handler
# runs none), so no other pass reaps a child between this one finding it
# and signalling it.
cleaning = threading.Lock()
def killrest():
    with cleaning:
        lead = procs[0] if procs else None
        for _ in range(ROUNDS):
            done = lead is None or exited(lead)
            live, dead = children()
            dead = [q for q in dead if lead is None or q != lead.pid]
            if not live and not dead:
                if done:
                    break
                time.sleep(0.01)
                continue
            for q in dead:
                try:
                    if os.waitpid(q, os.WNOHANG) == (0, 0):
                        live.append(q)
                except ChildProcessError:
                    pass
            for q in live:
                try:
                    os.kill(q, signal.SIGKILL)
                except ProcessLookupError:
                    pass
            if live:
                time.sleep(0.01)
        else:
            # A descendant that outlives every round (stuck in the kernel,
            # say) would overlap the next file: the run stops (`stuck`).
            stuck.append(True)
stuck = []
# The cleanup's rounds; fewer only for tests/bench-smoke.sh, which
# exhausts them to check that the run then stops.
ROUNDS = int(os.environ.get("CODEGEN_BASELINE_CLEANUP_ROUNDS", "10000"))
def exited(p):  # without reaping it
    return os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT) is not None
def die(n):
    signal.signal(n, signal.SIG_DFL)
    os.kill(os.getpid(), n)
# A signal is recorded; while the compiler runs (before the final
# cleanup) it also interrupts the main thread's wait (`Cancel`), whose
# cleanup then runs and the process dies of the signal. The handler
# itself cleans nothing, so it never waits on a pass it interrupted.
class Cancel(Exception):
    pass
armed, final = [], []
def on_signal(n, _):
    cancelled.append(n)
    # Only inside the guarded wait below (`armed`, not yet `final`): before
    # it the launch finishes and the check of `cancelled` raises; after it
    # the main flow dies of the signal.
    if armed and not final:
        raise Cancel()
for n in (signal.SIGINT, signal.SIGTERM, signal.SIGHUP):
    signal.signal(n, on_signal)
timed = threading.Event()
def expire():
    # Only a compiler still running is timed out; one that has just
    # exited keeps its own status.
    if procs and not exited(procs[0]):
        timed.set()
        killgrp()
with open(err, "w") as e:
    t = time.perf_counter_ns()
    procs.append(subprocess.Popen(cmd, cwd=d, stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=e,
                                  start_new_session=True))
    # Whatever happens after the launch (the timer failing to start, say),
    # the compiler's group is killed on the way out; and the driver's
    # group may outlive it (a host gcc or assembler still running after a
    # crash), so it is killed after a normal exit too: no work overlaps
    # the next file.
    stop = threading.Event()
    cleaned = []
    try:
        try:
            armed.append(True)
            if cancelled:  # interrupted during the launch, before the wait was guarded
                raise Cancel()
            # A watchdog that is stopped and joined before the reap, so it is
            # never inspecting or signalling the group as the leader is reaped.
            timer = threading.Thread(target=lambda: stop.wait(secs) or expire(), daemon=True)
            timer.start()
            # Its exit observed but not reaped: the group is killed while the
            # leader's ID still holds it, then the leader is reaped.
            os.waitid(os.P_PID, procs[0].pid, os.WEXITED | os.WNOWAIT)
            ns = time.perf_counter_ns() - t
            stop.set()
            timer.join()
        finally:
            final.append(True)
            stop.set()
            killgrp()
            cleaned.append(True)
    except Cancel:
        # Taken as the finally clause began, before `final`: clean here.
        if not cleaned:
            final.append(True)
            stop.set()
            killgrp()
    if cancelled:
        die(cancelled[0])
    if stuck:
        # MARK.stuck: the outer loop stops measuring (a survivor would
        # overlap the next file).
        open(mark + ".stuck", "w").close()
        sys.exit("run.py: a descendant of the compiler survived every cleanup round (SIGKILL did not end it); the measurement stops")
    p = procs.pop()
    r = p.wait()
print(ns)
# A timeout is the watchdog's kill: a compiler that exited by itself just
# before the deadline keeps its status.
if timed.is_set() and r == -signal.SIGKILL:
    open(mark, "w").close()
    sys.exit(124)
sys.exit(r if r >= 0 else 128 - r)
PY
# elf.py OBJ: OBJ is one ELF64 relocatable object (not an archive, not an
# executable) whose section table and sections lie inside the file;
# prints the sizes of its sections named `.text` (an object may have
# several, COMDAT ones), summed.
cat > "$work/elf.py" <<'PY'
import sys
b = open(sys.argv[1], "rb").read()
if len(b) < 64 or b[:4] != b"\x7fELF":
    sys.exit("the object is not an ELF file")
if b[4] != 2 or b[5] not in (1, 2):
    sys.exit("the object is not ELF64")
if b[6] != 1:
    sys.exit("the object's ELF identification version is not EV_CURRENT")
o = "little" if b[5] == 1 else "big"
u = lambda at, n: int.from_bytes(b[at:at + n], o)
if u(52, 2) != 64:
    sys.exit("the object's ELF header size (e_ehsize) is not 64")
if u(16, 2) != 1:
    sys.exit("the object is not ELF relocatable (ET_REL)")
if u(20, 4) != 1:
    sys.exit("the object's ELF version is not EV_CURRENT")
shoff, shentsize, shnum, shstrndx = u(40, 8), u(58, 2), u(60, 2), u(62, 2)
if shentsize != 64 or shnum == 0 or shstrndx >= shnum or shoff + shnum * 64 > len(b):
    sys.exit("the object's section table is missing or extends past its end")
secs = []
for k in range(shnum):
    h = shoff + 64 * k
    name, typ, off, size = u(h, 4), u(h + 4, 4), u(h + 24, 8), u(h + 32, 8)
    if typ != 8 and off + size > len(b):  # SHT_NOBITS has no file data
        sys.exit("section %d extends past the end of the object" % k)
    secs.append((name, typ, off, size))
_, strtype, stroff, strsize = secs[shstrndx]
if strtype != 3:  # SHT_STRTAB
    sys.exit("the object's section-name table is not a string table (SHT_STRTAB)")
def name(n):
    if n >= strsize:
        sys.exit("a section name is outside the section-name table")
    e = b.find(b"\0", stroff + n, stroff + strsize)
    if e < 0:
        sys.exit("a section name is not terminated")
    return b[stroff + n:e]
texts = [(typ, size) for (n, typ, _, size) in secs if name(n) == b".text"]
if any(typ == 8 for (typ, _) in texts):
    sys.exit("a .text section has no file data (SHT_NOBITS)")
print(sum(size for (_, size) in texts))
PY
# report.py REPORT: the sum of the `compileUnit:` passes' ns.
cat > "$work/report.py" <<'PY'
import json, sys
try:
    # Records are separated by "\n" only: str.splitlines would also split
    # at U+2028 and the like, which a path in a record may contain.
    d = json.loads([l for l in open(sys.argv[1], encoding="utf-8", newline="").read().split("\n") if l.strip()][-1])
    ns = [p["ns"] for p in d["passes"] if p["pass"].startswith("compileUnit:")]
except (ValueError, KeyError, TypeError, IndexError, AttributeError) as e:
    sys.exit("malformed time report: %r" % e)
if not ns or not all(type(n) is int and n > 0 for n in ns):
    sys.exit("no positive integer compileUnit: reading in the time report")
print(sum(ns))
PY

# `%.0f`, not `%d`: mawk's `%d` saturates at 2^31 - 1 (doubles are exact far beyond any total here).
median() { sort -n | awk '{a[NR]=$1} END {if (NR % 2) printf "%.0f\n", a[(NR+1)/2]; else printf "%.0f\n", int((a[NR/2] + a[NR/2+1]) / 2)}'; }

rows="$work/rows"
: > "$rows"
: > "$work/failures"
# A bug of lean-cc or a failure of its infrastructure, anywhere in its
# diagnostics: never a rejection, whatever follows. Only the driver's
# own formats count, since warning text is the source's to choose (a
# `#pragma GCC warning "this is a bug"` is not one): an error whose
# identifier, the line's last bracket, is one of tests/build-systems/lib.sh's
# bug identifiers or one of the preprocessor's resource limits
# (`cpp.expansion-limit`, `cpp.expansion-depth`, `cpp.include-depth`,
# `cpp.if-depth`, the host gcc -E's include-depth error relayed as `cpp.error`
# ("#include nested depth N exceeds maximum of N", the driver's
# cpp := .external), and the parser's `parse.too-deeply-nested`, the elaborator's `init.too-deep`, and the
# frontend's size limits `unsupported.init-size`, `unsupported.json-depth`,
# `decl.array-too-large`, `decl.type-too-large`, the backend's
# `bounds.size` (VerifiedCCSpec/Frontend/Bounds.lean) and the slice's
# member-offset bound (a `slice.member` error with Slice.checkMember's
# offset message; the other `slice.member` refusals stay rejections), but not
# `decl.array-size-overflow`, a bound whose constant expression
# overflows, C17 6.6p4: the source's error, a rejection. These are
# implementation limits, which C17 5.2.4.1 allows: it sets only minimums
# a hosted implementation must reach (for an object, 65 535 bytes; others
# for nesting and macros). A source that reaches one is not the slice
# refusing the program but the compiler unable to take it, a failure to look at,
# not a row 'rejected'), or `cpp.file-not-found` (the frontend could not
# read a source the corpus lists: an unreadable file, not a rejection); a `lean-cc:` line ending in one of the driver's bug
# reports (Driver/: `(a bug in lean-cc: ...)`, `this is a bug in ...`)
# or reporting a failed preprocessor probe or host gcc query, matched at
# the line's end so that a source path cannot match. (A Lean panic and
# Lean's uncaught exception: below.) And a crash of the host preprocessor
# (cpp := .external), which the frontend relays without a place as
# 'lean-cfront: error: gcc: Killed signal terminated program cc1
# [cpp.error]' (GCC's "%s signal terminated program %s", "program %s got
# fatal signal %d", or an internal compiler error): the host failed, not
# the source.
bug=': error: .*\[(cpp\.(failed|probe|target|compiler|dialect|external-unavailable|file-not-found|diagnostic-limit|output-limit|expansion-limit|expansion-depth|include-depth|if-depth)|parse\.too-deeply-nested|init\.too-deep|unsupported\.(init-size|json-depth)|decl\.(array-too-large|type-too-large)|bounds\.size|internal\.[a-z0-9.-]+)\]$|^lean-cc: .*(\(a bug in lean-cc: [^)]*\)|; this is a bug in lean-c-frontend|; this is a bug in lean-cc.s intake)$|^lean-cc: .*: the frontend.s preprocessor probe failed: .*\[[a-z0-9.-]+\]$|^lean-cc: the host gcc failed to answer .* \(exit status -?[0-9]+\)$|: error: a member at an offset of 2\^62 bytes or more is outside the slice \[slice\.member\]$|: error: #include nested depth [0-9]+ exceeds maximum of [0-9]+ .*\[cpp\.error\]$|^lean-cfront: error: [^ :]+: ([A-Za-z0-9 ]+ signal terminated program [^ ]+|program [^ ]+ got fatal signal [0-9]+|internal compiler error: .*) \[cpp\.error\]$'
# A rendered diagnostic (`file:line:col: severity: text [id]`, or a note,
# `file:line:col: note: text`, which has no identifier), which a
# `#line` directive can give a file name that begins `PANIC at ` or
# `uncaught exception`: such a line is the source's diagnostic, not a
# panic or an exception.
diagline=':[0-9]+:[0-9]+: ((warning|error|fatal error): .*[[][^]]+[]]|note: .*)$'
# The driver's rejections (Driver/Frontend.lean), matched by how each
# message ends: the source path comes first and is the source's to
# choose, so a path containing rejection wording cannot make another
# failure a rejection.
rejected='^lean-cc: .*(: outside the slice \([0-9]+ reasons? above\)|: rejected by lean-c-frontend|: violates a constraint \(C17 6\.8\.5p3\) that the elaborated program no longer shows|; the frontend folded it, so it is outside the verified subset( \(checked in system headers too\))?|\); outside the verified subset|\(as of sizeof\), which is discarded|no typedef name of _Bool\))$'
fail() { status=failed; echo "== $f: $1" >> "$work/failures"; }
abort=
while IFS= read -r f; do
  case "$f" in
    gen/*) src="$gendir/${f#gen/}" ;;
    *) src="$corpus/$f" ;;
  esac
  obj="$work/o.o"
  rep="$work/t.json"
  status=
  text=
  : > "$work/cu"; : > "$work/wall"
  r=0
  while [ "$r" -lt "$reps" ] && [ "$status" != failed ]; do
    r=$((r + 1))
    rm -f "$obj" "$rep"
    rc=0
    rm -f "$work/timedout" "$work/timedout.stuck"
    # Fresh for each attempt: a runner that fails before opening it must
    # not leave the previous file's diagnostics, or none, to be scanned.
    : > "$work/err"
    launching=1
    python3 -I "$work/run.py" "$(dirname "$src")" "$work/err" "$work/timedout" "$timeout" "$cc" -c "$src" -o "$obj" --time-report="$rep" \
      > "$work/ns" &
    runner=$!
    launching=
    if [ -n "$pending" ]; then cancel "$pending"; fi
    wait "$runner" || rc=$?
    runner=
    if [ -e "$work/timedout.stuck" ]; then
      # A descendant survived run.py's cleanup: it could overlap and skew
      # every later measurement, so the run stops here.
      fail "a descendant of lean-cc survived the runner's cleanup; the measurement stops"; tail -n 20 "$work/err" >> "$work/failures"; abort=1; break
    fi
    D="$diagline" awk '/^((INTERNAL )?PANIC at |uncaught exception)/ && $0 !~ ENVIRON["D"] && n < 5 { print; n++ }' \
      "$work/err" > "$work/panics"
    if [ -s "$work/panics" ]; then
      # A Lean panic need not change the exit status.
      fail "lean-cc panicked or threw an uncaught exception (exit $rc)"; cat "$work/panics" >> "$work/failures"; break
    fi
    if grep -Eq "$bug" "$work/err"; then
      # A bug or an infrastructure failure, even when the driver then
      # reports a rejection.
      fail "lean-cc reported a bug or an infrastructure failure (exit $rc)"; grep -E -m 5 "$bug" "$work/err" >> "$work/failures"; break
    fi
    if [ -e "$work/timedout" ]; then
      fail "lean-cc timed out (--timeout $timeout)"; tail -n 20 "$work/err" >> "$work/failures"; break
    fi
    # The runner's completion record (its wall time): without it the exit
    # status is the runner's, not the compiler's, whatever the compiler
    # printed, so no rejection is read from it.
    if ! grep -Eqx '[0-9]+' "$work/ns"; then
      fail "the runner did not complete (exit $rc)"; tail -n 20 "$work/err" >> "$work/failures"; break
    fi
    # The driver's own line, naming the report path this script chose.
    if grep -Fq "lean-cc: $rep: the time report is not written: " "$work/err"; then
      fail "lean-cc could not write the time report (exit $rc)"; grep -F -m 3 "lean-cc: $rep: the time report is not written: " "$work/err" >> "$work/failures"; break
    fi
    # A missing or unreadable include or source: the built-in
    # preprocessor's error [cpp.include-not-found], or the host gcc -E's
    # file error relayed as [cpp.error] (the driver's cpp := .external),
    # "NAME: STRERROR" for a header (NAME may contain spaces or begin
    # with #) and "cc1: NAME: STRERROR" for the source itself. A source's
    # own #error relayed so, whose message is "#error ...", stays a
    # rejection (so does a header literally named "#error ...", which
    # reads the same there; the built-in preprocessor's
    # [cpp.include-not-found] is a failure whatever the name).
    # A source's '#pragma GCC error' whose text ends in a file error also
    # counts as a failure: lean-c-frontend relays GCC's 'error' and
    # 'fatal error' alike as [cpp.error], so the two cannot be told apart
    # here, and a false failure is the safe side (it is seen; a false
    # rejection would hide a missing dependency).
    noinc=': error: (.*\[cpp\.include-not-found\]|.*: (No such file or directory|Permission denied|Is a directory|Not a directory|Input/output error|File name too long|Too many levels of symbolic links|Too many open files|No such device or address|Value too large for defined data type) \[cpp\.error\])$'
    # (Read whole, not with grep -q: under pipefail an early exit would
    # fail the first grep.)
    noinchits=$(grep -E "$noinc" "$work/err" | grep -Ev ': error: #error .*\[cpp\.error\]$' || true)
    if [ -n "$noinchits" ]; then
      # A missing include is an error identified as such (the line's last
      # bracket), not a warning's text that mentions it; a failure even
      # if the compiler then exits 0.
      fail "a missing or unreadable include or source (exit $rc)"; head -n 5 <<< "$noinchits" >> "$work/failures"; break
    fi
    if [ "$rc" -ne 0 ]; then
      last=$(tail -n 1 "$work/err")
      if [ "$rc" -eq 1 ] && grep -Eq "$rejected" <<< "$last"; then
        this=rejected
      else
        fail "lean-cc exited $rc"; tail -n 20 "$work/err" >> "$work/failures"; break
      fi
    else
      this=ok
      if ! t=$(python3 -I "$work/elf.py" "$obj" 2> "$work/perr"); then
        fail "$(cat "$work/perr")"; break
      fi
      # The checks above are of what the size needs; ld checks the rest
      # (symbol and relocation tables, ...), so a malformed object fails.
      # x86-64 explicitly: ld would otherwise follow LDEMULATION.
      # The input format too (-b): it would otherwise follow GNUTARGET.
      if ! ld -m elf_x86_64 -b elf64-x86-64 -r -o "$work/r.o" "$obj" 2> "$work/perr"; then
        fail "ld -r refuses the object: $(head -n 3 "$work/perr")"; break
      fi
      if [ -n "$text" ] && [ "${t:-0}" != "$text" ]; then
        fail "the repetitions disagree on the .text size ($text, then ${t:-0})"; break
      fi
      text=${t:-0}
      if ! python3 -I "$work/report.py" "$rep" >> "$work/cu" 2> "$work/perr"; then
        # The driver says why when it could not write the report.
        fail "$(cat "$work/perr")"; tail -n 20 "$work/err" >> "$work/failures"; break
      fi
      cat "$work/ns" >> "$work/wall"
    fi
    if [ -n "$status" ] && [ "$status" != "$this" ]; then
      fail "the repetitions disagree on the outcome ($status, then $this)"; break
    fi
    status=$this
  done
  if [ "$status" = ok ]; then
    # Each median is checked before the row is written: a failed `sort`
    # or `awk` inside the command substitution would otherwise be masked
    # by the `printf`.
    if ! cu=$(median < "$work/cu") || ! wall=$(median < "$work/wall") \
       || ! [[ $cu =~ ^[1-9][0-9]*$ ]] || ! [[ $wall =~ ^[1-9][0-9]*$ ]]; then
      fail "the timing medians could not be computed (compileUnit '${cu-}', wall '${wall-}')"
    fi
  fi
  case "$status" in
    ok) printf '%s\tok\t%s\t%s\t%s\n' "$f" "$text" "$cu" "$wall" >> "$rows" ;;
    *) printf '%s\t%s\t-\t-\t-\n' "$f" "$status" >> "$rows" ;;
  esac
  [ -z "$abort" ] || break
done < "$list"

# Rendered in full first: a failure here leaves an existing --out as it was.
{
  printf 'file\tstatus\ttext_bytes\tcompileUnit_ns\twall_ns\n'
  sort "$rows"
  awk -F'\t' '$2 == "ok" {n++; t += $3; c += $4; w += $5} END {printf "TOTAL(%d ok)\t-\t%.0f\t%.0f\t%.0f\n", n, t, c, w}' "$rows"
} > "$work/table"
if [ -n "$out" ]; then cat "$work/table" > "$out"; else cat "$work/table"; fi
if [ -s "$work/failures" ]; then
  echo "codegen-baseline: $(grep -c '^== ' "$work/failures") file(s) failed:" >&2
  cat "$work/failures" >&2
  exit 1
fi
