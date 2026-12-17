# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""reap.py FD CMD...: run CMD as a child subreaper's child, so that its
whole tree, descendants in sessions of their own included (lean-cc's host
gcc -E, cpp := .external, #252), stays this process's to find. When CMD
exits, every descendant left is killed and reaped, so none outlives the
run or holds its output pipes open; then this process exits as CMD did
(dying of CMD's signal if CMD died of one). Interrupted (SIGINT, SIGTERM,
SIGHUP), it kills the whole tree the same way and dies of the signal.
For `harness.run` it writes to FD (which CMD does not inherit) one line
each: `ns N`, CMD's wall time; `error: MSG`, a launch failure; `stuck:
MSG`, a descendant that survived every cleanup round."""
import ctypes
import os
import resource
import signal
import subprocess
import sys
import time


def children():
    """This process's children, live and zombie, by its tasks' `children`
    files (fast: a scan of all of /proc can take longer than a child
    lives)."""
    me, live, dead, ks = os.getpid(), [], [], set()
    for t in os.listdir("/proc/self/task"):
        try:
            with open(f"/proc/self/task/{t}/children", "rb") as f:
                ks.update(int(x) for x in f.read().split())
        except FileNotFoundError:
            pass  # a thread that has just exited
    for q in ks:
        try:
            with open(f"/proc/{q}/stat", "rb") as f:
                st = f.read()
        except OSError:
            continue
        g = st[st.rindex(b")") + 2:].split()
        if int(g[1]) == me:
            (dead if g[0] == b"Z" else live).append(q)
    return live, dead


def killrest():
    """Kill every live child and reap every zombie, round after round, until
    a scan finds neither (a child that dies hands its children to this
    subreaper first). A zombie that cannot be reaped yet (a thread-group
    leader whose other threads run) is killed. False if a descendant
    survives every round."""
    for _ in range(10000):
        live, dead = children()
        if not live and not dead:
            return True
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
    return False


class Cancel(Exception):
    pass


cancelled = []


def on_signal(n, _):
    cancelled.append(n)
    raise Cancel()


def die(n):
    """Die of signal N, as CMD did or as this process was asked to, without
    a core. SIGKILL's disposition cannot be set (nor need be)."""
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
    if n != signal.SIGKILL:
        signal.signal(n, signal.SIG_DFL)
    signal.pthread_sigmask(signal.SIG_UNBLOCK, [n])
    os.kill(os.getpid(), n)


SIGNALS = (signal.SIGINT, signal.SIGTERM, signal.SIGHUP)


def main():
    fd, cmd = int(sys.argv[1]), sys.argv[2:]
    def report(msg):
        os.write(fd, msg.encode())
    if ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0) != 0:  # PR_SET_CHILD_SUBREAPER
        report("error: reap.py: cannot become a subreaper (prctl PR_SET_CHILD_SUBREAPER)\n")
        return 127
    try:
        open(f"/proc/self/task/{os.getpid()}/children", "rb").close()
    except OSError as x:
        report(f"error: reap.py: cannot list this process's children (a kernel with CONFIG_PROC_CHILDREN is needed: {x.strerror})\n")
        return 127
    # Interrupted (the harness's group cancelled, or `harness.run`'s
    # timeout, which signals this process alone), the whole tree is killed
    # here, where every descendant is still a child to find, and then
    # this process dies of the signal.
    for n in SIGNALS:
        signal.signal(n, on_signal)
    r = None
    try:
        t = time.perf_counter_ns()
        try:
            p = subprocess.Popen(cmd)
        except OSError as x:
            signal.pthread_sigmask(signal.SIG_BLOCK, SIGNALS)
            report(f"error: {x}\n")
            return 127
        r = p.wait()
        report(f"ns {time.perf_counter_ns() - t}\n")
    except Cancel:
        pass
    # No handler runs during the cleanup: a signal now waits, pending,
    # until it is done.
    signal.pthread_sigmask(signal.SIG_BLOCK, SIGNALS)
    if not killrest():
        report("stuck: reap.py: a descendant of the command survived every cleanup round\n")
        return 127
    os.close(fd)
    if cancelled or signal.sigpending() & set(SIGNALS):
        die(cancelled[0] if cancelled else min(signal.sigpending() & set(SIGNALS)))
    if r is not None and r < 0:
        die(-r)
    return r if r is not None else 127


if __name__ == "__main__":
    sys.exit(main())
