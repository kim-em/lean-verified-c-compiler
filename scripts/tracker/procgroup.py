# SPDX-License-Identifier: Apache-2.0
# Copyright (c) 2026 Lean FRO, LLC.
"""scripts/tracker/procgroup.py: run a command in a process group of its
own, bounded, and leave nothing of it behind (docs/TRACKER.md), save a
member still not reaped REAP_BOUND (60 s) after the leader.

run_group is subprocess.run for the tracker: on a timeout, an
interrupt or the command's own exit, its whole process group (a
compiler driver's cc1, as and ld too) is killed and reaped (the leader,
then the rest for up to 60 s) before the result or the exception, which
is unchanged. collect.py runs a row's
generation step with it (Program.generate), and tests/tracker_test.py
its compiler and demo checks (run_bounded). Linux only (prctl, waitid,
sigtimedwait). The caller must be single-threaded while it runs: the
signals it blocks stay deliverable to any other thread, and Popen's
preexec_fn may deadlock in a threaded fork.
"""
import ctypes
import locale
import os
import signal
import subprocess
import sys
import tempfile
import time

# The interrupts run_group takes by default, if the caller has not
# blocked them: Ctrl-C, and SIGALRM (a timer whose handler raises).
INTERRUPTS = frozenset({signal.SIGINT, signal.SIGALRM})
NO_INPUT = object()
# The signals whose default action leaves a process running (ignore, or
# continue): taken at SIG_DFL, they let the wait go on.
HARMLESS = frozenset({signal.SIGCHLD, signal.SIGWINCH, signal.SIGURG, signal.SIGCONT})
# The signals that cannot be blocked, and the terminal stops (at SIG_DFL
# they would stop this process, or be discarded in an orphaned group):
# refused in TAKEN.
UNBLOCKABLE = frozenset({signal.SIGKILL, signal.SIGSTOP})
STOPS = frozenset({signal.SIGTSTP, signal.SIGTTIN, signal.SIGTTOU})


# How long the reap of a group's members waits for one that SIGKILL
# has not ended yet, after the leader.
REAP_BOUND = 60


def prctl(op, arg):
    """prctl(OP, ARG, 0, 0, 0), OP an int and the rest unsigned longs;
    OSError on failure."""
    libc = ctypes.CDLL(None, use_errno=True)
    ulong = ctypes.c_ulong
    if libc.prctl(ctypes.c_int(op), ulong(arg), ulong(0), ulong(0), ulong(0)) != 0:
        e = ctypes.get_errno()
        raise OSError(e, os.strerror(e))


def subreaper():
    """This process's PR_GET_CHILD_SUBREAPER flag."""
    flag = ctypes.c_int(0)
    prctl(37, ctypes.addressof(flag))  # PR_GET_CHILD_SUBREAPER
    return flag.value


def take(info):
    """Run the handler of the taken signal INFO here, with the current
    frame: whether it ended the wait (a signal with no Python handler, at
    a default that ends a process, to be raised again once the group is
    killed). A handler may raise; one that returns, an ignored signal, or
    one whose default leaves a process running (HARMLESS) lets the wait go
    on."""
    h = signal.getsignal(info.si_signo)
    if callable(h):
        h(info.si_signo, sys._getframe(1))
        return False
    return h != signal.SIG_IGN and not (h == signal.SIG_DFL and info.si_signo in HARMLESS)


def wait_leader(pid, deadline, taken):
    """Wait for leader PID to exit, without reaping it, until DEADLINE
    (monotonic; None for none), with the signals TAKEN blocked and taken
    here: sigtimedwait in slices of at most 10 ms, each capped by the time
    left when it was measured. Returns (timed out, a signal to raise again
    once the group is killed, or None).

    The leader has timed out only if it is seen still running at or after
    the deadline; an exit first seen after it, the leader last seen running
    before it, counts as in time. Before it returns, whether the leader
    exited or timed out, the wait takes the signals of TAKEN already
    pending, once each (so a repeating one cannot hold the cleanup off),
    until one ends the wait or its handler raises: so one that arrived
    while the leader ran is handled with the leader still waitable (take),
    not after it is reaped. Any left pending then, or arriving later, is
    delivered when the caller's mask is restored (run_group)."""
    def drain():
        left_ = set(taken)
        while left_:
            info = signal.sigtimedwait(left_, 0)
            if info is None:
                return None
            left_.discard(info.si_signo)
            if take(info):
                return info.si_signo
        return None
    while True:
        if os.waitid(os.P_PID, pid, os.WEXITED | os.WNOHANG | os.WNOWAIT) is not None:
            return False, drain()
        step = 0.01
        if deadline is not None:
            left = deadline - time.monotonic()
            if left <= 0:
                late = os.waitid(os.P_PID, pid, os.WEXITED | os.WNOHANG | os.WNOWAIT) is None
                return late, drain()
            step = min(step, left)
        if not taken:
            time.sleep(step)
            continue
        info = signal.sigtimedwait(taken, step)
        if info is not None and take(info):
            return False, info.si_signo


def read_back(f, keep=None):
    """F's bytes, or its last KEEP bytes, read by position (a descendant
    may still share its offset), in chunks up to the size it has now."""
    size = os.fstat(f.fileno()).st_size
    at = 0 if keep is None else max(0, size - keep)
    parts = []
    while at < size:
        b = os.pread(f.fileno(), min(size - at, 1 << 30), at)
        if not b:
            break
        parts.append(b)
        at += len(b)
    return b"".join(parts)


def run_group(cmd, timeout, *, cwd=None, env=None, input=NO_INPUT, text=False, keep=None,
              taken=INTERRUPTS, tmpdir=None):
    """subprocess.run(CMD, cwd=CWD, env=ENV, input=INPUT,
    capture_output=True, text=TEXT, timeout=TIMEOUT,
    start_new_session=True), save:

    - Its whole process group (a compiler driver's cc1, as and ld too) is
      killed once the leader is done, timed out or interrupted, and the
      leader and every member left are reaped (the leader, then the rest
      within the limit below) before the result or the exception, which
      is unchanged. This
      process is a child subreaper meanwhile, so the members the leader
      leaves are its children, reaped here, not zombies under a PID 1
      that never reaps.
    - Input and output are files, not pipes: an INPUT of None gives an
      empty stdin, subprocess.DEVNULL gives /dev/null (only an omitted
      INPUT inherits this process's stdin),
      and the wait is for the leader alone, so a child left holding the
      output open cannot hold it up. KEEP, if given, keeps only the last
      KEEP bytes of each stream (a verbose log is not read whole); it is
      refused with TEXT, as a suffix may start inside a character. The
      files are made in TMPDIR (tempfile's default if None).
    - TIMEOUT is None, or an int (not a bool) or a float that is a finite,
      nonnegative float; anything else is refused before anything is run.
      The clock starts just before the launch, and the leader has timed
      out only if it is seen still running at or after the deadline
      (wait_leader), where subprocess.run may also time out a leader
      already done. TimeoutExpired, with CMD, TIMEOUT and the raw bytes
      captured on each stream (None for none), is made after the cleanup.
    - Once the leader is reaped (a wait without a bound), the reap of the
      group's other members gives up after REAP_BOUND, 60 s (a member stuck in
      uninterruptible I/O): one left then stays this process's child, a
      zombie once it dies.

    The leader is waited for without being reaped (waitid WNOWAIT), so its
    pid, the group's id, cannot be reused before the group is signalled;
    only then is it reaped. That needs the leader's status to be this
    call's alone: a caller must not reap children of its own meanwhile (no
    SIGCHLD handler that calls waitpid(-1)). The signals of TAKEN
    (INTERRUPTS by default; collect.py's are SIGTERM, SIGHUP and SIGINT),
    less those the caller has blocked (which stay blocked), are blocked
    from the launch on and taken in the wait (wait_leader), the leader
    still running or waitable: a handler that raises does so there, so
    the group is still killed. Refused in TAKEN: SIGCHLD (a handler of the
    caller's, run for any child's exit, could end the wait), SIGKILL and
    SIGSTOP (they cannot be blocked), and SIGTSTP, SIGTTIN and SIGTTOU at
    SIG_DFL (a stop, not an end).
    They stay blocked while the group is killed and reaped, and one that
    arrives then goes to its handler when the caller's mask is restored,
    its exception going on with the one already going on as its context,
    as from any finally. The child gets the caller's mask (preexec_fn, the
    caught handlers of TAKEN reset first), and an ignored SIGCHLD stays
    ignored in it. Only an ignored SIGCHLD is replaced here, by SIG_DFL
    meanwhile, so the leader stays waitable (a child of the caller's own
    that exits then is left waitable, not reaped by the kernel), and it is
    restored after; a SIGCHLD handler of the caller's stays, and must
    return."""
    domain = "None, or a non-bool int or a float that is a finite, nonnegative float"
    if isinstance(timeout, bool) or not isinstance(timeout, (int, float, type(None))):
        raise ValueError(f"run_group: timeout {timeout!r} is not {domain}")
    try:
        bound = None if timeout is None else float(timeout)
    except OverflowError as e:
        raise ValueError(f"run_group: timeout {timeout!r} is not {domain}") from e
    if bound is not None and not 0 <= bound < float("inf"):
        raise ValueError(f"run_group: timeout {timeout!r} is not {domain}")
    if keep is not None and (isinstance(keep, bool) or not isinstance(keep, int) or keep < 0):
        raise ValueError(f"run_group: keep {keep!r} is not None or a nonnegative int")
    if keep is not None and text:
        raise ValueError("run_group: keep is for bytes, not text: a suffix may start inside a character")
    # The locale's encoding is asked for in text mode alone.
    enc = locale.getpreferredencoding(False) if text else None
    old_mask = signal.pthread_sigmask(signal.SIG_BLOCK, [])
    wanted = frozenset(taken)
    if signal.SIGCHLD in wanted:
        raise ValueError("run_group: SIGCHLD cannot be taken: a handler run at any child's exit could end the wait")
    if wanted & UNBLOCKABLE:
        raise ValueError(f"run_group: {sorted(wanted & UNBLOCKABLE)} cannot be blocked, so cannot be taken")
    stops = {s_ for s_ in wanted & STOPS if signal.getsignal(s_) == signal.SIG_DFL}
    if stops:
        raise ValueError(f"run_group: {sorted(stops)} at SIG_DFL stop, not end, so cannot be taken")
    taken = set(wanted) - old_mask
    ign_chld = signal.getsignal(signal.SIGCHLD) == signal.SIG_IGN
    was_subreaper = subreaper()

    def child_setup():
        for sig in wanted:
            if callable(signal.getsignal(sig)):
                signal.signal(sig, signal.SIG_DFL)
        signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
        if ign_chld:
            signal.signal(signal.SIGCHLD, signal.SIG_IGN)
    with tempfile.TemporaryFile(dir=tmpdir) as fi, tempfile.TemporaryFile(dir=tmpdir) as fo, \
            tempfile.TemporaryFile(dir=tmpdir) as fe:
        devnull = isinstance(input, int) and not isinstance(input, bool) and input == subprocess.DEVNULL
        if input is not NO_INPUT and input is not None and not devnull:
            fi.write(input.encode(enc) if text else input)
            fi.seek(0)
        stdin = None if input is NO_INPUT else subprocess.DEVNULL if devnull else fi
        pr, again = None, None
        try:
            signal.pthread_sigmask(signal.SIG_BLOCK, taken)
            if ign_chld:
                signal.signal(signal.SIGCHLD, signal.SIG_DFL)
            prctl(36, 1)  # PR_SET_CHILD_SUBREAPER
            deadline = None if bound is None else time.monotonic() + bound
            pr = subprocess.Popen(cmd, cwd=cwd, env=env, stdin=stdin,
                                  stdout=fo, stderr=fe, start_new_session=True, preexec_fn=child_setup)
            timed_out, again = wait_leader(pr.pid, deadline, taken)
        finally:
            try:
                if pr is not None:
                    # A group it may not signal is an error, not a kill
                    # done (ProcessLookupError: none is left).
                    try:
                        os.killpg(pr.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    pr.wait()
                    # REAP_BOUND: the loop ends as soon as the group is
                    # empty; the bound is for a member that SIGKILL does
                    # not end (uninterruptible I/O), slow to die on a
                    # loaded host (#650).
                    reap_by = time.monotonic() + REAP_BOUND
                    while True:
                        try:
                            if os.waitpid(-pr.pid, os.WNOHANG)[0] != 0:
                                continue
                        except ChildProcessError:
                            break
                        if time.monotonic() > reap_by:
                            break
                        time.sleep(0.01)
            finally:
                try:
                    prctl(36, was_subreaper)
                finally:
                    if ign_chld:
                        signal.signal(signal.SIGCHLD, signal.SIG_IGN)
                    if again is not None:
                        signal.raise_signal(again)
                    signal.pthread_sigmask(signal.SIG_SETMASK, old_mask)
        out, err = read_back(fo, keep), read_back(fe, keep)
        if timed_out:
            raise subprocess.TimeoutExpired(cmd, timeout, out or None, err or None)
        if text:
            out, err = (b.decode(enc).replace("\r\n", "\n").replace("\r", "\n") for b in (out, err))
        return subprocess.CompletedProcess(cmd, pr.returncode, out, err)
