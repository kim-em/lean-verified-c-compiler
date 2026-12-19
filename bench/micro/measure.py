# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""The micro suite's measurement (docs/design/OPT.md, sections 4.1 and 7).

bench/micro/measure.sh [--cc LEAN-CC] [--base-cc LEAN-CC] [--levels L,...]
                       [--reps N] [--timeout SECS] [--build-timeout SECS]
                       [--out FILE] [PROGRAM...]

Builds each program of bench/micro (default: all six; a program named
twice is refused) with `lean-cc` at each level of `--levels` (default
`O0,O1`; any of O0, O1, O2, O3, Os, Og), labelled `lean-cc-<L>`, with
`gcc -O0` and `gcc -O1`, and, with `--base-cc`, with a second lean-cc at
the same levels, labelled `base-<L>`. Each compile has a deadline of
`--build-timeout` seconds (default 600). A row's level is the one
requested (`-<L>` is passed): `--cc` and `--base-cc` must compile at the
level they are given (a wrapper must not add or override an `-O`
option), which the script does not check, so a verdict for `L` is a
comparison at `L` only for such compilers.

The reference output of a program is what its `gcc -O0` build prints. If
that build cannot be built or run (exit 0 within `--timeout`, at most
1 MiB of output), each of the program's rows is `reference-failed` and
the others are measured.

Every execution of every build (the output check, the profiled run, the
warm-up and each timed repetition) must exit with status 0 within
`--timeout` seconds (default 300) and print exactly the reference
output; output longer than the reference is cut off there, as a
mismatch, so a runaway workload cannot exhaust memory. Each execution
runs in its own process group, which is killed on a timeout or an
interruption (SIGINT or SIGTERM; one arriving while a child is being
started is held until its cleanup is in place; the first signal the
script records (its handler runs first) decides the exit status and
later ones are ignored, and
of SIGINT and SIGTERM pending together SIGINT is handled first, as
Python handles pending signals in signal-number order), and its direct
child reaped (its descendants, such as `waitstatus` and the workload
under `perf`, are killed with the group). An interruption before the
publication point (every run done, every comparison prepared) stops the
script with no report and no comparison (exit 128 + the signal); from
that point SIGINT and SIGTERM are blocked, and the report, every
comparison and the exit status are published whole. The
profiled run is under `waitstatus` (bench/micro/waitstatus.c, built
with gcc, without the C library: it adds about 130 instructions), which
records the workload's own wait status, since `perf stat` exits 0 for a
workload killed by a signal. A row's status is the first failure:
* `build-failed` (the compile fails, cannot be launched or prints more
  than 16 MiB on its standard output; of its standard error only the
  last 4 KiB are kept, for the diagnostic), `build-timeout`;
* `launch-failed` (the executable cannot be started), `timeout`,
  `mismatch` (another exit status or output);
* `no-counters` (`perf` gives no positive whole-run count of both
  events, `instructions:uD,cycles:uD`: perf refuses the events, cannot
  be started, or reports a count not of the whole run; the events are
  pinned, so a count is of the whole run or not given, never
  multiplexed, perf is asked for raw counts (`--no-scale`), and the
  100 % running figure is read back as a safeguard; the suite does not
  measure on a hybrid host: there perf names the events by their PMU,
  `cpu_core/instructions:uD/` say, and an event a core type cannot
  schedule leaves a gap that a rounded 100.00 % does not show, so any
  PMU-qualified row is `no-counters`, with a diagnostic saying so; the
  suite assumes no other pinned perf-event users on the host: their
  system-wide pinned events could take the counters the workload's
  inherited events need, which would then count nothing unseen, so a
  count below an instruction floor, 10^6, which every workload's
  run exceeds, is
  `no-counters` too);
* `no-size` (`size` cannot be run, fails, does not finish within
  `--timeout`, or gives no report with a `.text` row).
A profiled run cut off by the deadline or the output bound is
`timeout` or `mismatch` at once. Of one that finishes, the counters
are judged first (so that a failure of `perf` itself is reported with
its diagnostic, not as the workload's), then the workload's wait status
(a signal is `mismatch`; an executable the wrapper could not start, or
a workload process it could not create, is `launch-failed`; no status
recorded is `mismatch`), then perf's exit and the output, and last the
instruction floor. A deadline runs from
before the launch and covers the output and the exit together: output
or an exit observed after it, or bytes read after it, are a timeout.
An empty `--cc`, `--base-cc` or `--out` operand is refused, and so is an
`--out` naming the file standard error writes to (itself or a hard link:
the comparisons would overwrite the report). If the report cannot be
written, no comparison is printed (exit 1).
`gcc`, `perf` and `size` must be on PATH, gcc must build
waitstatus.c, and Python and the kernel must provide pidfds
(`os.pidfd_open`: Python 3.9 or later on Linux 5.3 or later; the
script waits for a child's exit without reaping it): otherwise the
script stops before measuring (exit 1, no report).
A row that is not `ok` has no measurements, enters no comparison, and
makes the script exit 1, so a partial report is never a successful one.

Per build that passes, the row reports user-space instructions and
cycles (`perf stat`, one run), the median wall time of N runs (default
5, at most 100) after a warm-up run, and the `.text` size (`size -A`).

The comparisons, on standard error:
* per build other than `gcc-O1` (each lean-cc build, `gcc-O0`, and
  each `--base-cc` build), the geometric mean over the programs of its
  instructions against `gcc -O1`;
* with `--base-cc`, per level, the geometric mean over the programs of
  the candidate's instructions against the base's at the same level:
  the deciding comparison of an enablement whose declared metric is the
  instruction count (section 7; one declared on code size, say, is
  decided on that metric, not by this verdict), measured at the
  level the optimisation is enabled at (pass it in `--levels`). The
  verdict is `fewer` when that mean is below 0.999, `more` above
  1.001, and `tie` otherwise (decided exactly, on the integer counts:
  the product of the candidate's counts against the product of the
  base's, times the cutoff to the number of programs); a tie is not a
  positive result. A comparison lacking any selected program, or in a
  report that is incomplete, is `inconclusive`. A verdict is given only
  over all six programs (named or, by default, not), in a complete
  report; over a subset, in a complete report, the line gives the mean
with `no verdict` (an incomplete subset is `inconclusive`, and one with
no program measured by both has no mean). The
  line names its scope (docs/OPTIMISATIONS.md: an enablement is decided
  on the whole suite, in a complete report). The geometric mean over the programs of the
  per-program median wall-time ratios is printed beside it, labelled
  indicative: wall time never decides, since on the shared development
  host it moves with the host's load.

Instruction counts are the primary local metric: they barely depend on
the host's load. The suite is not part of the benchmark protocol
(docs/BENCHMARKS.md).

The cost of a measurement (docs/design/OPT.md, section 3.3: the
measurement script's runtime checks). Each (program, build) runs one
build, one output check, one profiled run, one warm-up and `--reps`
timed runs (N + 3 executions of the program), then `size`; each
program's gcc -O0 reference runs once. Every run's validation is linear
in the bytes it drains: its standard output is read in chunks of at
most 64 KiB and kept up to the reference's length (a build's up to
16 MiB), of its standard error a rolling 4 KiB tail, so a run's
accumulator holds at most its cap plus one chunk and the tail, and on
return its output is copied once more (`bytes`), briefly doubling that.
A timed run's interval (`time.monotonic_ns`, from before its launch
until `run_checked` returns) includes the process's creation, the
draining of its output, its exit and reaping, the descriptors' cleanup,
and the copy and comparison of its output with the reference, as well
as the workload; doubling `--reps`
doubles the timed runs. The median of an even number of timed runs is
the mean of the middle two, rounded down to a whole nanosecond.

Output: TSV with a header, one row per (program, build): program, build,
status, instructions, cycles, wall_ns_median_indicative, text_bytes.
"""

import argparse
import math
import os
import re
import select
import selectors
import shutil
import signal
import stat
import statistics
import subprocess
import sys
import tempfile
import time
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))
PROGRAMS = ["fib", "sieve", "matmul", "collatz", "interp", "isort"]
LEVELS = ["O0", "O1", "O2", "O3", "Os", "Og"]
EVENTS = ["instructions:uD", "cycles:uD"]
# No workload of the suite runs fewer instructions (the least, matmul at
# gcc -O1, runs about 58 million); `waitstatus` alone runs about 130. A
# count below the floor is a count of the waiter without its workload's
# (`no-counters`). MICRO_TEST_INSTR_FLOOR lowers it for the stub perf of
# tests/bench-smoke.sh only.
INSTR_FLOOR = int(os.environ.get("MICRO_TEST_INSTR_FLOOR", 10 ** 6))
LOW, HIGH = Fraction(999, 1000), Fraction(1001, 1000)
TOOLS = {}


class Failed(Exception):
    """A build or execution that failed; `status` is the row's."""

    def __init__(self, status, detail=""):
        super().__init__(status)
        self.status = status
        self.detail = detail


class Interrupted(BaseException):
    """SIGINT or SIGTERM: the script stops (exit 128 + the signal)."""

    def __init__(self, signum):
        super().__init__(signum)
        self.signum = signum


# SIGINT and SIGTERM. While a child runs (`_active`, its process group)
# or is being started (`_starting`), the handler only records the
# signal (`_held`) and kills the group, so it never unwinds through the
# cleanup; `run_group` raises it once the child is reaped. With no child,
# it raises at once.
_active = [None]
_starting = [False]
_held = []
# Once a stop is under way (an `Interrupted` raised), later signals are
# ignored: the first one recorded decides the exit status (a second
# signal arriving before the first handler records its own can be the
# one recorded).
_stopping = [False]


def _on_signal(signum, frame):
    if _stopping[0]:
        return
    _held.append(signum)
    pid = _active[0]
    if pid is not None:
        try:
            os.killpg(pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
    elif not _starting[0]:
        _stopping[0] = True
        raise Interrupted(_held.pop(0))


def _raise_held():
    if _held:
        _stopping[0] = True
        raise Interrupted(_held.pop(0))


def _spawn(argv, env):
    hook = os.environ.get("MICRO_TEST_LAUNCH_DELAY", "").rpartition(":")
    if hook[0] and argv[0].endswith(hook[0]):
        # Test only (tests/bench-smoke.sh): a launch of an executable
        # named …SUFFIX descheduled for SECONDS before it starts.
        time.sleep(float(hook[2]))
    p = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                         start_new_session=True, env=env)
    hook = os.environ.get("MICRO_TEST_SIGNAL_AFTER_SPAWN")
    if hook and argv[0].endswith(hook):
        # Test only (tests/bench-smoke.sh): a SIGTERM once the child
        # exists, before `run_group` has it (`_active`), which must still
        # kill its group.
        print(f"measure: test hook: SIGTERM after starting PID {p.pid}", file=sys.stderr, flush=True)
        os.kill(os.getpid(), signal.SIGTERM)
    return p


def run_group(argv, timeout, timeout_status="timeout", launch_status="launch-failed",
              cap=1 << 20, overflow_status="mismatch", env=None):
    """Run argv in its own process group, within one deadline (`timeout`
    seconds from before its launch) for its output and its exit
    together. Its standard output is kept up to `cap` bytes (more is
    `overflow_status`); of its standard error only a rolling 4 KiB tail
    is kept, for the diagnostic, with no bound. However it ends (a
    timeout, an overflow, a signal, SIGINT or SIGTERM, or a success),
    kill what is left of the whole group (whether or not its leader has
    exited: a descendant may hold the output, or have closed it and stayed
    behind) and reap the direct child (its descendants, such as `waitstatus` and the workload
    under perf, are killed with the group and reaped by their parents or
    whichever process inherits them)."""
    deadline = time.monotonic() + timeout
    _starting[0] = True
    try:
        p = _spawn(argv, env)
    except OSError as e:
        _starting[0] = False
        _raise_held()
        if time.monotonic() > deadline:  # a failure observed after the deadline is late
            raise Failed(timeout_status, f"no result in {timeout} s")
        raise Failed(launch_status, f"cannot run {argv[0]}: {e}")
    _active[0] = p.pid
    _starting[0] = False
    out, err = bytearray(), bytearray()
    failure = None
    late = Failed(timeout_status, f"no result in {timeout} s")
    # Everything fallible after the launch is inside the cleanup region
    # (the selector's creation included), so the group is killed and the
    # leader reaped however the setup fails.
    sel = None
    try:
        if _held:  # a signal while it was being started
            os.killpg(p.pid, signal.SIGKILL)
        # Test only (tests/bench-smoke.sh): MICRO_TEST_READ_DELAY=SUFFIX:SECONDS
        # delays each read of a run of an executable named …SUFFIX, a reader
        # descheduled between readiness and its read.
        hook = os.environ.get("MICRO_TEST_READ_DELAY", "").rpartition(":")
        delay = float(hook[2]) if hook[0] and argv[0].endswith(hook[0]) else 0.0
        sel = selectors.DefaultSelector()
        sel.register(p.stdout, selectors.EVENT_READ, out)
        sel.register(p.stderr, selectors.EVENT_READ, err)
        while sel.get_map() and failure is None:
            left = deadline - time.monotonic()
            if left <= 0:
                failure = late
                break
            ready = sel.select(left)
            if time.monotonic() > deadline:  # what is read now is late
                failure = late
                break
            for key, _ in ready:
                if delay:
                    time.sleep(delay)
                data = os.read(key.fd, 65536)
                if time.monotonic() > deadline:  # bytes read after the deadline are late
                    failure = late
                    break
                if not data:
                    sel.unregister(key.fileobj)
                    continue
                key.data.extend(data)
                if key.data is out and len(out) > cap:
                    failure = Failed(overflow_status, f"more than {cap} bytes of output")
                    break
                if key.data is err:
                    del err[:-4096]
        if failure is None:
            # The exit, waited for without reaping it (a pidfd): the
            # leader stays a zombie until the final reap below, so its PID,
            # the group's ID, cannot be reused while a signal handler may
            # still kill the group.
            fd = os.pidfd_open(p.pid)
            try:
                pl = select.poll()  # not select(): the descriptor may be 1024 or more
                pl.register(fd, select.POLLIN)
                if not pl.poll(max(0, math.ceil((deadline - time.monotonic()) * 1000))):
                    failure = late
            finally:
                os.close(fd)
            # An exit observed after the deadline is not in time.
            if failure is None and time.monotonic() > deadline:
                failure = late
    finally:
        # With SIGINT and SIGTERM blocked: whatever is left of the group
        # is killed (a helper of a run that succeeded too, and whatever a
        # signal arriving now would have killed), while the unreaped leader
        # still reserves the group's ID; then the leader is reaped and
        # forgotten (`_active`), so no handler signals the group of a reaped
        # leader (whose ID could by then be another group's). A signal
        # arriving meanwhile is handled once they are unblocked, and a
        # held SIGINT or SIGTERM is delivered after the cleanup, in place
        # of any error the setup or the wait raised.
        mask = signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
        try:
            try:
                os.killpg(p.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            p.wait()
            _active[0] = None
            if sel is not None:
                sel.close()
            p.stdout.close()
            p.stderr.close()
        finally:
            signal.pthread_sigmask(signal.SIG_SETMASK, mask)
        _raise_held()
    if failure is not None:
        raise failure
    return p.returncode, bytes(out), bytes(err)


def _same_file(st, fd):
    """Is `st` (a regular file's status) the file open on descriptor `fd`?"""
    try:
        other = os.fstat(fd)
    except OSError:
        return False
    return stat.S_ISREG(st.st_mode) and (st.st_dev, st.st_ino) == (other.st_dev, other.st_ino)


def tail(err):
    lines = err.decode(errors="replace").strip().splitlines()
    return lines[-1] if lines else ""


def build(cmd, out, timeout):
    rc, _, err = run_group(cmd + ["-o", out], timeout, "build-timeout", "build-failed",
                           cap=16 << 20, overflow_status="build-failed")
    if rc != 0:
        raise Failed("build-failed", tail(err) or f"exit {rc}")


def run_checked(argv, ref, timeout):
    """Run argv; it must exit 0 within timeout and print ref (output
    longer than ref is cut off as a mismatch)."""
    rc, out, _ = run_group(argv, timeout, cap=len(ref))
    if rc != 0 or out != ref:
        raise Failed("mismatch", f"exit {rc}" if rc != 0 else "other output")


def perf(exe, ref, timeout, d, waiter):
    """User-space instructions and cycles of one checked run, under
    `waiter` (waitstatus.c), which records the workload's wait status:
    perf stat exits 0 for a workload killed by a signal."""
    csv = os.path.join(d, "perf.csv")
    st = os.path.join(d, "status")
    for f in (csv, st):
        if os.path.exists(f):
            os.remove(f)
    env = dict(os.environ, LC_ALL="C")  # perf's number format
    # Raw counts (`--no-scale`): a count is never extrapolated.
    rc, out, err = run_group([TOOLS["perf"], "stat", "--no-scale", "-x,", "-o", csv, "-e", ",".join(EVENTS), waiter, st, exe],
                             timeout, launch_status="no-counters", cap=len(ref), env=env)
    # The whole-run counts of the events by their bare names. A row
    # naming an event by its PMU (`cpu_core/instructions:uD/`: a hybrid
    # host) refuses the run: an event one core type cannot schedule
    # leaves a gap in the count that a rounded 100.00 % does not show.
    vals = {}
    pmus = set()
    if os.path.exists(csv):
        with open(csv) as f:
            for line in f:
                # value,unit,event,running time,running percentage,...
                # The events are pinned (`:D`), so a count is of the whole
                # run; the percentage is read back as a safeguard.
                fs = line.strip().split(",")
                if len(fs) < 3:
                    continue
                m = re.fullmatch(r"([A-Za-z0-9_]+)/(.+)/", fs[2])
                if m and m.group(2) in EVENTS:
                    pmus.add(m.group(1))
                elif len(fs) > 4 and fs[0].isdigit() and fs[4] == "100.00" and fs[2] in EVENTS:
                    vals[fs[2]] = int(fs[0])
    if pmus:
        raise Failed("no-counters", f"perf exit {rc}; the events are counted per PMU ({', '.join(sorted(pmus))}): "
                     "a hybrid host, on which the suite does not measure")
    i, c = vals.get(EVENTS[0]), vals.get(EVENTS[1])
    if i is None or c is None or i <= 0 or c <= 0:
        # perf itself failed (the events refused, say) or gave no full
        # count: its exit and diagnostic, not the workload's.
        raise Failed("no-counters", f"perf exit {rc}" + (f": {tail(err)}" if tail(err) else "")
                     + "; no full-run positive count for both events")
    # The workload's own wait status, then perf's exit (the wrapper's,
    # passed through) and the output.
    # Only a whole record counts: one word and its newline (a short write
    # of the wrapper's, which it exits 125 after, is no status).
    try:
        with open(st) as f:
            raw = f.read()
    except OSError:
        raw = ""
    word = raw[:-1] if raw.endswith("\n") and "\n" not in raw[:-1] else ""
    if word == "exec-failed":
        raise Failed("launch-failed", "profiled run: the executable could not be started")
    if word == "spawn-failed":
        raise Failed("launch-failed", "profiled run: the wrapper could not create the workload's process")
    try:
        ws = int(word)
    except ValueError:
        raise Failed("mismatch", f"profiled run: no wait status recorded (perf exit {rc})")
    if os.WIFSIGNALED(ws):
        raise Failed("mismatch", f"profiled run: killed by signal {os.WTERMSIG(ws)}")
    if not os.WIFEXITED(ws) or os.WEXITSTATUS(ws) != 0:
        raise Failed("mismatch", f"profiled run: exit {os.WEXITSTATUS(ws) if os.WIFEXITED(ws) else ws}")
    if rc != 0:
        raise Failed("mismatch", f"profiled run: the workload exited 0, perf exit {rc}")
    if out != ref:
        raise Failed("mismatch", "profiled run: other output")
    # Last, of a run that passed every check above: a count below the
    # floor is the waiter's without its workload's.
    if i < INSTR_FLOOR:
        raise Failed("no-counters", f"{i} instructions, below the floor of {INSTR_FLOOR}: "
                     "the workload's own counts are missing (only the waiter's)")
    return i, c


def wall(exe, ref, reps, timeout):
    run_checked([exe], ref, timeout)  # warm-up
    ts = []
    for _ in range(reps):
        t = time.monotonic_ns()
        run_checked([exe], ref, timeout)
        ts.append(time.monotonic_ns() - t)
    return int(statistics.median(ts))


def text_bytes(exe, timeout):
    rc, out, err = run_group([TOOLS["size"], "-A", exe], timeout, "no-size", "no-size", overflow_status="no-size")
    if rc != 0:
        raise Failed("no-size", tail(err) or f"exit {rc}")
    rows = [l.split() for l in out.decode(errors="replace").splitlines()]
    text = [l for l in rows if l[:1] == [".text"]]
    # A report: its header and at least one `.text` row.
    if not any(l[:3] == ["section", "size", "addr"] for l in rows) or not text:
        raise Failed("no-size", "no .text row in size's report")
    try:
        return sum(int(l[1]) for l in text)
    except (IndexError, ValueError):
        raise Failed("no-size", "unreadable .text size")


def geomean(xs):
    return math.exp(sum(math.log(x) for x in xs) / len(xs))


def verdict(pairs):
    """Exactly: prod(num) / prod(den) against the cutoffs to the n-th power."""
    n = len(pairs)
    num = math.prod(p[0] for p in pairs)
    den = math.prod(p[1] for p in pairs)
    r = Fraction(num, den)
    if r < LOW ** n:
        return "fewer"
    if r > HIGH ** n:
        return "more"
    return "tie"


def main():
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--cc", default=os.path.join(HERE, "..", "..", ".lake", "build", "bin", "lean-cc"))
    ap.add_argument("--base-cc")
    ap.add_argument("--levels", default="O0,O1")
    ap.add_argument("--reps", type=int, default=5)
    ap.add_argument("--timeout", type=int, default=300)
    ap.add_argument("--build-timeout", type=int, default=600)
    ap.add_argument("--out")
    ap.add_argument("programs", nargs="*")
    a = ap.parse_args()

    try:
        # The handlers are installed inside the `try`, with both signals
        # blocked until both are installed: a signal between the two
        # waits for both handlers (and of the two pending, SIGINT is
        # handled first).
        stops = {signal.SIGINT, signal.SIGTERM}
        signal.pthread_sigmask(signal.SIG_BLOCK, stops)
        try:
            signal.signal(signal.SIGINT, _on_signal)
            if os.environ.get("MICRO_TEST_SIGNAL_AT_START"):
                # Test only (tests/bench-smoke.sh): SIGINT and SIGTERM
                # between the two installations.
                os.kill(os.getpid(), signal.SIGINT)
                os.kill(os.getpid(), signal.SIGTERM)
            signal.signal(signal.SIGTERM, _on_signal)
        finally:
            signal.pthread_sigmask(signal.SIG_UNBLOCK, stops)
        # Wait statuses need SIGCHLD's default action: an inherited SIG_IGN
        # makes the kernel reap children unasked, and their statuses read as
        # 0. It is inherited by the children too (perf waits for its own).
        signal.signal(signal.SIGCHLD, signal.SIG_DFL)
        run(a, ap)
    except Interrupted as e:
        if os.environ.get("MICRO_TEST_SIGNAL_WHILE_STOPPING"):
            # Test only (tests/bench-smoke.sh): the other signal while the
            # first is reported, which must not change the exit status.
            os.kill(os.getpid(), signal.SIGTERM if e.signum == signal.SIGINT else signal.SIGINT)
        print(f"measure: stopped by signal {e.signum}", file=sys.stderr)
        sys.exit(128 + e.signum)


def run(a, ap):
    for name, v in (("--cc", a.cc), ("--base-cc", a.base_cc), ("--out", a.out)):
        if v == "":
            ap.error(f"{name} is given an empty operand")
    if a.out:
        try:
            out_st = os.stat(a.out)
        except OSError:
            out_st = None
        if out_st is not None and _same_file(out_st, 2):
            ap.error(f"--out names the file standard error writes to ({a.out})")
    if not 1 <= a.reps <= 100:
        ap.error("--reps is from 1 to 100")
    for name, v in (("--timeout", a.timeout), ("--build-timeout", a.build_timeout)):
        if not 1 <= v <= 86400:
            ap.error(f"{name} is a number of seconds from 1 to 86400")
    levels = a.levels.split(",")
    if any(l not in LEVELS for l in levels) or len(set(levels)) != len(levels):
        ap.error(f"--levels is a list of distinct levels among {','.join(LEVELS)}")
    progs = a.programs or PROGRAMS
    for p in progs:
        if p not in PROGRAMS:
            ap.error(f"no program '{p}' (the programs: {' '.join(PROGRAMS)})")
    if len(set(progs)) != len(progs):
        ap.error("a program is named twice")
    # Each tool by the path PATH gives it now (`shutil.which`), so that
    # one that cannot be started fails as such, and is not passed over
    # for another of the same name later on PATH.
    # The exit waits use pidfds (`run_group`): probed here, before any
    # work, on this process (Python 3.9+, Linux 5.3+).
    try:
        os.close(os.pidfd_open(os.getpid()))
    except (AttributeError, OSError) as e:
        sys.exit(f"measure: this Python or kernel has no pidfds (os.pidfd_open: {e}); Python 3.9+ on Linux 5.3+ is needed")
    for tool in ("gcc", "perf", "size"):
        found = shutil.which(tool)
        if found is None:
            sys.exit(f"measure: '{tool}' is not on PATH")
        # Absolute (an empty PATH entry gives a bare name, which Popen
        # would look up on PATH again), with its components as found: no
        # lexical `..` collapse, which after a symlink names another file.
        TOOLS[tool] = found if os.path.isabs(found) else os.path.join(os.getcwd(), found)
    gcc = TOOLS["gcc"]
    builds = [(f"lean-cc-{l}", [a.cc, f"-{l}"]) for l in levels]
    builds += [("gcc-O0", [gcc, "-O0", "-w"]), ("gcc-O1", [gcc, "-O1", "-w"])]
    if a.base_cc:
        builds += [(f"base-{l}", [a.base_cc, f"-{l}"]) for l in levels]
    rows = []
    meas = {}
    with tempfile.TemporaryDirectory(prefix="vcc-micro-") as d:
        waiter = os.path.join(d, "waitstatus")
        try:
            build([gcc, "-O1", "-static", "-nostdlib", "-fno-stack-protector", "-fno-pie", "-no-pie", "-w",
                   os.path.join(HERE, "waitstatus.c")], waiter, a.build_timeout)
        except Failed as e:
            sys.exit(f"measure: gcc cannot build bench/micro/waitstatus.c ({e.status}: {e.detail})")
        for p in progs:
            src = os.path.join(HERE, p + ".c")
            ref_exe = os.path.join(d, p + "-ref")
            try:
                build([gcc, "-O0", "-w", src], ref_exe, a.build_timeout)
                rc, ref, _ = run_group([ref_exe], a.timeout, overflow_status="reference-failed")
                if rc != 0:
                    raise Failed("reference-failed", f"exit {rc}")
            except Failed as e:
                print(f"measure: {p}: the gcc -O0 reference fails ({e.status}: {e.detail}); its rows are not measured",
                      file=sys.stderr)
                rows += [[p, name, "reference-failed", "", "", "", ""] for name, _ in builds]
                continue
            for name, cmd in builds:
                exe = os.path.join(d, f"{p}-{name}")
                try:
                    build(cmd + [src], exe, a.build_timeout)
                    run_checked([exe], ref, a.timeout)
                    i, c = perf(exe, ref, a.timeout, d, waiter)
                    w = wall(exe, ref, a.reps, a.timeout)
                    t = text_bytes(exe, a.timeout)
                except Failed as e:
                    rows.append([p, name, e.status, "", "", "", ""])
                    print(f"measure: {p} {name}: {e.status}" + (f" ({e.detail})" if e.detail else ""), file=sys.stderr)
                    continue
                meas[(p, name)] = (i, w)
                rows.append([p, name, "ok", str(i), str(c), str(w), str(t)])
    hdr = ["program", "build", "status", "instructions", "cycles", "wall_ns_median_indicative", "text_bytes"]
    text = "\n".join("\t".join(r) for r in [hdr] + rows) + "\n"
    complete = all(r[2] == "ok" for r in rows)

    def pairs(num, den, k):
        return [(meas[(p, num)][k], meas[(p, den)][k]) for p in progs if (p, num) in meas and (p, den) in meas]

    def part(ps):
        return "" if len(ps) == len(progs) else f" (PARTIAL: {len(ps)} of {len(progs)} programs)"

    # Every comparison is prepared before anything is published.
    msgs = []
    for name, _ in builds:
        if name == "gcc-O1":
            continue
        ps = pairs(name, "gcc-O1", 0)
        msgs.append(f"measure: {name} instructions / gcc-O1, geometric mean: " +
                    (f"{geomean([x / y for x, y in ps]):.3f}{part(ps)}" if ps else "no programs measured by both"))
    if a.base_cc:
        whole = sorted(progs) == sorted(PROGRAMS)
        scope = (f"the suite's {len(PROGRAMS)} programs" if whole else
                 f"{len(progs)} of the suite's {len(PROGRAMS)} programs, not an enablement result")
        for l in levels:
            ps = pairs(f"lean-cc-{l}", f"base-{l}", 0)
            if not ps:
                msgs.append(f"measure: {l}: candidate / base instructions: inconclusive (no programs measured by both); "
                            f"over {scope}")
                continue
            g = geomean([x / y for x, y in ps])
            # A verdict only over every selected program of a complete
            # report: a partial comparison is diagnostic data, not a
            # decision. A subset of the suite is named so: an enablement
            # is decided on the whole suite (docs/OPTIMISATIONS.md).
            v = ("inconclusive" if part(ps) else
                 "inconclusive (the report is incomplete)" if not complete else
                 verdict(ps) if whole else "no verdict (a subset of the suite)")
            ws = pairs(f"lean-cc-{l}", f"base-{l}", 1)
            msgs.append(f"measure: {l}: candidate / base instructions, geometric mean {g:.4f}{part(ps)}: {v}; over {scope}; "
                        f"wall time, geometric mean of the per-program median ratios, "
                        f"{geomean([x / y for x, y in ws]):.3f} (indicative only, never deciding)")
    msgs.append("measure: wall times are indicative only (not protocol-grade)")
    if not complete:
        msgs.append("measure: some builds were not measured; the report is incomplete")
    # The publication point. A signal before it stops the script with no
    # report and no comparison (exit 128 + the signal). From here SIGINT
    # and SIGTERM are blocked, so the publication is never cut short: the
    # report, then every comparison, then the exit status (a signal
    # arriving meanwhile is ignored). The report reaches its destination
    # before any comparison is printed: if it cannot be written, there is
    # no verdict.
    signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGINT, signal.SIGTERM})
    if os.environ.get("MICRO_TEST_SIGNAL_AT_PUBLISH"):
        # Test only (tests/bench-smoke.sh): a SIGTERM at the publication point.
        os.kill(os.getpid(), signal.SIGTERM)
    try:
        if a.out:
            # Opened without truncating, so that a destination that is
            # standard error's own file (`--out F 2>F`, or a hard link to
            # it) is refused before its contents are touched: the
            # comparisons, written at standard error's own offset, would
            # overwrite the report.
            fd = os.open(a.out, os.O_WRONLY | os.O_CREAT | os.O_CLOEXEC, 0o666)
            with os.fdopen(fd, "w") as f:
                st = os.fstat(fd)
                if _same_file(st, 2):
                    print(f"measure: --out names the file standard error writes to ({a.out}); no report and no comparison is given",
                          file=sys.stderr)
                    sys.exit(1)
                if stat.S_ISREG(st.st_mode):  # a FIFO or /dev/null has nothing to truncate
                    os.ftruncate(fd, 0)
                f.write(text)
        else:
            sys.stdout.write(text)
            sys.stdout.flush()
    except OSError as e:
        if not a.out:  # stdout is broken: no further writes to it
            os.dup2(os.open(os.devnull, os.O_WRONLY), sys.stdout.fileno())
        print(f"measure: the report could not be written ({e}); no comparison is given", file=sys.stderr)
        sys.exit(1)
    for m in msgs:
        print(m, file=sys.stderr)
    sys.stderr.flush()
    sys.exit(0 if complete else 1)

if __name__ == "__main__":
    main()
