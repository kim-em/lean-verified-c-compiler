# Copyright (c) 2026 Lean FRO, LLC.
# Released under the Apache License 2.0; see LICENSE and NOTICE.
"""reap.py FD CMD...: run CMD as a child subreaper's child, so that its
whole tree, descendants in sessions of their own included (lean-cc's host
gcc -E, cpp := .external, #252), stays this process's to find. When CMD
exits, every descendant left is killed and reaped, so none outlives the
run or holds its output pipes open; then this process exits as CMD did
(dying of CMD's signal if CMD died of one). A launch failure, or a
descendant that survives every cleanup round, is written to FD (which is
then closed), for `harness.run`; CMD does not inherit FD."""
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


def main():
    fd, cmd = int(sys.argv[1]), sys.argv[2:]
    def report(msg):
        os.write(fd, msg.encode())
        os.close(fd)
    if ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0) != 0:  # PR_SET_CHILD_SUBREAPER
        report("reap.py: cannot become a subreaper (prctl PR_SET_CHILD_SUBREAPER)")
        return 127
    try:
        open(f"/proc/self/task/{os.getpid()}/children", "rb").close()
    except OSError as x:
        report(f"reap.py: cannot list this process's children (a kernel with CONFIG_PROC_CHILDREN is needed: {x.strerror})")
        return 127
    try:
        p = subprocess.Popen(cmd)
    except OSError as x:
        report(str(x))
        return 127
    r = p.wait()
    if not killrest():
        report("reap.py: a descendant of the command survived every cleanup round")
        return 127
    os.close(fd)
    if r < 0:
        # As CMD did: of its signal, without a core of this process.
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
        signal.signal(-r, signal.SIG_DFL)
        os.kill(os.getpid(), -r)
    return r


if __name__ == "__main__":
    sys.exit(main())
