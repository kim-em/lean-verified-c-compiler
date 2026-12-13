"""Run Cerberus on the probes, classify each run and compare the results
with tests/cerberus/EXPECTED.

Helper of scripts/cerberus-witness.sh, which sets up and checks the pinned
Cerberus (opam switch, binary, version) and then hands over to this
script. This script runs the binary, as a black box, on each probe with
the pinned flags (FLAGS), bounded by its own wall-clock watchdog: the run
is started in a fresh process group, and if it has not finished after
BOUND seconds this script kills the group with SIGKILL. Only a run that
was still running at the bound and whose status is then death by SIGKILL
is `exhausted`; a run that exits, or is killed by any other signal (the
kernel's OOM killer, an external `kill`), before or after the bound, is
classified by its own status or is a runner error. Known limit: a SIGKILL
from outside that lands after the bound, between our check that the run
is still running and our own SIGKILL, leaves the same status as ours, so
such a run is reported `exhausted` (the self-test reproduces it). The
categories and the black-box evidence for how each is recognised are in
docs/design/CERBERUS-WITNESS.md, *Classification*.

With the Lean check on (the default when the Lean file exists), the Lean
file is VerifiedCC/Spike/WitnessCheck.lean: one line per probe in the
overlap, `example (fm : FloatModel) : VerdictX fm pNN ... :=
probe_pNN_x fm`, each preceded by `example : pNN_source_sha256 = "HEX"
:= rfl`, in a fixed format (anything else is refused). Its (probe id,
verdict) pairs must be exactly those of the in-overlap entries of
EXPECTED (id: the `pNN` prefix of the name, verdict: the `ours` column),
and the root module (--lean-root) must import it, so that `lake build`
elaborates every line: each verdict line type-checks only if the probe's
theorem proves the predicate of that verdict about that program, and each
hash line only if HEX is the hash recorded beside the translation in
WitnessProbes.lean. Each in-overlap probe run must have the SHA-256 HEX:
a probe whose C source is not the one its Lean translation was reviewed
against is refused (exit 1) until the translation is re-reviewed.

Usage: python3 -I cerberus_witness.py --cerberus PATH --version V
         --bound SECONDS --expected EXPECTED --lean-file FILE
         --lean-root FILE [--lean-check auto|on|off] [--full] PROBE.c...
       python3 -I cerberus_witness.py ... --format-only
--format-only checks only EXPECTED, the Lean file's fixed format and its
import (exit 0 or 2), running no probe: the wrapper calls it before Lake,
so a malformed Lean file is a setup error (2) even when it would also
fail to elaborate (1).
--full means every probe was run (then EXPECTED must list exactly the
probes given). Exit status: 0 every result matches EXPECTED and the Lean
check passes (or is off); 1 some result differs from EXPECTED, the Lean
file's list of verdicts differs from EXPECTED's, or a probe's source hash
is not that of its reviewed translation; 2 a setup error
(including a Lean file not in the fixed format, or not imported), a
runner error, or a malformed or unknown result.
"""
import argparse
import hashlib
import json
import os
import re
import shutil
import signal
import subprocess
import sys
import tempfile
import time

# The pinned configuration (docs/design/CERBERUS-WITNESS.md, Invocation).
FLAGS = ['--exec', '--json-batch', '--mode=exhaustive', '--std=c11',
         '--impl=gcc_4.9.0_x86_64-apple-darwin10.8.0', '--switches=PNVI_ae_udi']

CATS = {'none', 'some', 'every', 'unsupported', 'exhausted'}
RELS = {'agree', 'known-disagreement', 'outside-overlap'}


class RunnerError(Exception):
    pass


def read(path):
    with open(path) as f:
        return f.read()


def probe_verdict(src):
    """(ours, outside): the spike verdict, or the C11 expectation of a
    probe outside the overlap, written `c11:CAT`."""
    sv = re.findall(r'^// spike-verdict: *(\S+) *$', src, re.M)
    ce = re.findall(r'^// c11-expectation: *(\S+) *$', src, re.M)
    ov = re.findall(r'^// overlap: *outside\b', src, re.M)
    if ov:
        if sv or len(ce) != 1 or ce[0] not in CATS:
            raise RunnerError('outside-overlap probe needs exactly one c11-expectation and no spike-verdict')
        return 'c11:' + ce[0], True
    if len(sv) != 1 or sv[0] not in CATS - {'unsupported', 'exhausted'}:
        raise RunnerError('probe needs exactly one spike-verdict in none/some/every')
    return sv[0], False


def host_accepts(probe, bound):
    """Whether the host C compiler accepts the probe as C11. A Cerberus
    frontend error on a probe the host accepts is `unsupported`; on one it
    rejects, the probe itself is broken (a runner error). The host `cc`
    runs under the same watchdog as Cerberus (run_cerberus: its own
    process group and session, killed with SIGKILL at BOUND seconds, the
    group and any orphans killed and reaped afterwards), so a stalled `cc`
    cannot hang the witness: still running at the bound, or killed by a
    signal, is a runner error, never `unsupported`."""
    r = run_cerberus(['cc', '-std=c11', '-pedantic-errors', '-fsyntax-only', probe], bound)
    if r.kill_sent:
        raise RunnerError('host cc -fsyntax-only still running at the %ss bound (killed); '
                          'cannot tell whether the probe is valid C11' % bound)
    if r.rc < 0:
        raise RunnerError('host cc -fsyntax-only killed by signal %d' % -r.rc)
    return r.rc == 0


class Run:
    """One Cerberus run: exit status (negative: killed by that signal),
    whether our watchdog's kill ended it, whether the watchdog sent its
    kill at all, stdout, stderr, elapsed seconds."""

    def __init__(self, rc, watchdog, kill_sent, out, err, sec):
        self.rc, self.watchdog, self.kill_sent = rc, watchdog, kill_sent
        self.out, self.err, self.sec = out, err, sec


# Test-only hook (tests/cerberus/selftest.sh): `POINT` or `POINT:SIG`,
# where POINT is a point of the watchdog, `before-poll` or `before-kill`,
# at which the helper makes the run die of signal SIG (TERM by default;
# KILL to reproduce the known limit), left unreaped, reproducing
# deterministically a run that a signal from outside ends between the
# timeout and our kill; or a point at which the helper sends SIG to
# itself: `after-spawn`, right after the run is started (an interruption
# in the startup window), or `after-timeout`, right after the wait has
# timed out and before the cleanup (an interruption in the window between
# the timeout and the cleanup). At those two points the helper first
# waits (up to 10 s) for the file named by CERB_WITNESS_SELFTEST_WAIT, if
# set, so that the run has started what it starts. Point `reap-early`
# (after the timeout) instead reaps the run's leader before the cleanup,
# the ordering the cleanup must never see: kill_group then refuses to
# signal the group (a runner error), which the self-test checks.
RACE_POINT, _, RACE_SIG = os.environ.get('CERB_WITNESS_SELFTEST_RACE', '').partition(':')
SELF_POINTS = {'after-spawn', 'after-timeout'}


def race_hook(p, point):
    if RACE_POINT != point:
        return
    if point == 'reap-early':
        os.kill(p.pid, signal.SIGKILL)
        p.wait()
        return
    sig = getattr(signal, 'SIG' + (RACE_SIG or 'TERM'))
    if point in SELF_POINTS:
        wait = os.environ.get('CERB_WITNESS_SELFTEST_WAIT')
        for _ in range(100):
            if not wait or os.path.exists(wait):
                break
            time.sleep(0.1)
        os.kill(os.getpid(), sig)
        return
    os.kill(p.pid, sig)
    os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOWAIT)


class Interrupted(Exception):
    """This script was sent SIGINT, SIGTERM or SIGHUP: raised by
    run_cerberus after its cleanup, for a signal it received while it
    waited, or by the handler that top installs (SIGINT:
    KeyboardInterrupt), for one that arrives when no run is going on."""


# The signals that interrupt this script.
INTERRUPTS = {signal.SIGINT, signal.SIGTERM, signal.SIGHUP}
# The signals run_cerberus keeps blocked, and waits for synchronously.
WAITED = INTERRUPTS | {signal.SIGCHLD}


def wait_run(p, bound):
    """Wait, with WAITED blocked, until P exits, BOUND seconds pass, or one
    of INTERRUPTS arrives: ('exited', None), ('timeout', None) or
    ('interrupted', signum). The signals are taken synchronously with
    sigtimedwait, so none of them runs a handler or raises anywhere; P's
    exit is detected with waitid(WNOWAIT), which does not reap P, so P's
    pid still names its process group for the cleanup. SIGCHLD only wakes
    the wait (it is blocked, so it stays pending until taken, rather than
    being discarded as its default disposition would)."""
    deadline = time.monotonic() + bound
    while True:
        if os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT) is not None:
            return 'exited', None
        left = deadline - time.monotonic()
        if left <= 0:
            return 'timeout', None
        info = signal.sigtimedwait(WAITED, left)
        if info is not None and info.si_signo in INTERRUPTS:
            return 'interrupted', info.si_signo


def unreaped(p):
    """Whether P's leader is not yet reaped (running, or a zombie), so that
    its pid, which no other process can then have, still names its group.
    Non-reaping: waitid(WNOWAIT)."""
    if p.returncode is not None:
        return False
    try:
        os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT)
    except ChildProcessError:
        return False
    return True


def own_children():
    """The pids of this process's children, from /proc (each stays ours,
    and its pid cannot be reused, until we reap it). Each record is read as
    bytes: a process name (the field in parentheses, which any process may
    set, e.g. by prctl(PR_SET_NAME)) need not be UTF-8 and may contain
    spaces and parentheses, so the parent pid is taken from the fields
    after the last `)`. An entry that vanishes or cannot be read or parsed
    is not a child of ours that we could reap, and is skipped."""
    me, out = os.getpid(), []
    for d in os.listdir('/proc'):
        if not d.isdigit():
            continue
        try:
            with open('/proc/%s/stat' % d, 'rb') as f:
                st = f.read()
            ppid = int(st[st.rindex(b')') + 2:].split()[1])
        except (OSError, ValueError, IndexError):
            continue
        if ppid == me:
            out.append(int(d))
    return out


def sweep_orphans():
    """Kill and reap every child of this process until none is left. The
    helper is a child subreaper (SUBREAPER), so every descendant of a run
    whose parent has exited is reparented to it: once the run's leader is
    reaped, whatever the run left behind (including processes that left
    its process group, and the group's remaining members if the leader was
    reaped too early) is a child of ours, signalled by its own pid, which
    no other process can have while it is unreaped. A killed child's own
    children are reparented to us before it can be reaped, so the loop
    ends only when the whole tree is gone. The helper has no other
    children at this point (host_accepts runs the host cc only after the
    Cerberus run is cleaned up, through run_cerberus too)."""
    while True:
        kids = own_children()
        if not kids:
            return
        for k in kids:
            try:
                os.kill(k, signal.SIGKILL)
            except ProcessLookupError:
                pass
        for k in kids:
            try:
                os.waitpid(k, 0)
            except ChildProcessError:
                pass


def kill_group(p):
    """SIGKILL P's process group, then reap P (called with WAITED blocked,
    so no interruption can cut it short), then kill and reap what is left
    (sweep_orphans, if the helper is a subreaper). This is the only place
    P is reaped: everything before it checks P with waitid(WNOWAIT). If P
    has been reaped all the same (a bug), its pid, and so the group id,
    may have been reused, so the group is not signalled: the orphans are
    swept (if the helper is a subreaper), and it is a runner error."""
    if not unreaped(p):
        if SUBREAPER:
            sweep_orphans()
        raise RunnerError('bug: the run (pid %d) was reaped before its process group was '
                          'killed; not signalling the group, whose id may have been reused%s'
                          % (p.pid, '; its orphans were killed' if SUBREAPER else ''))
    try:
        os.killpg(p.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    p.wait()
    if SUBREAPER:
        sweep_orphans()


def run_cerberus(cmd, bound):
    """Run CMD with stdin from /dev/null, in its own process group, under
    a watchdog of BOUND seconds that kills the whole group with SIGKILL.
    `kill_sent`: CMD had not exited after BOUND seconds (a non-reaping
    waitid(WNOWAIT) check found it running), and we then sent SIGKILL. `watchdog`: kill_sent, and CMD's
    status is death by SIGKILL. If CMD exits in between (it is found exited
    after the timeout, before we signal), the run is classified by its
    real status, and if it dies of another signal after our check, kill_sent
    without watchdog makes it a runner error. What `watchdog` does not
    establish: that our SIGKILL, rather than one from outside landing
    between that check and killpg(), ended CMD. The kernel delivers one SIGKILL
    and records no sender in the exit status, so the two are
    indistinguishable here; such a run is reported `exhausted` (a known
    limit, docs/design/CERBERUS-WITNESS.md, *Classification*). The window
    is the few instructions between the two calls, at the bound.
    Output goes to files, not pipes, so the wait is for CMD's own exit (not
    for EOF, which a leftover child holding the pipe would delay).
    CMD runs in its own session, so a Ctrl-C at the terminal does not reach
    it. Interruptions: WAITED (SIGINT, SIGTERM, SIGHUP, SIGCHLD) are
    blocked from before CMD is started until after the cleanup (killing
    CMD's whole group and reaping CMD) has run, and are never unblocked in
    between: the wait takes them synchronously (wait_run). So no signal
    handler runs, and no exception is raised by a signal, anywhere between
    the start of CMD and the end of its cleanup; an interruption, whenever
    it arrives in that span, either ends the wait (then cleanup, then
    Interrupted) or stays pending until the mask is restored after the
    cleanup (then the handler raises). CMD itself starts with this
    script's original signal mask (restored in the child before the
    exec), not with those signals blocked."""
    t0 = time.monotonic()
    with tempfile.TemporaryFile() as fo, tempfile.TemporaryFile() as fe:
        mask = signal.pthread_sigmask(signal.SIG_BLOCK, WAITED)
        try:
            p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=fo, stderr=fe,
                                 start_new_session=True,
                                 preexec_fn=lambda: signal.pthread_sigmask(signal.SIG_SETMASK, mask))
            kill_sent = False
            try:
                race_hook(p, 'after-spawn')
                how, sig = wait_run(p, bound)
                if how == 'timeout':
                    race_hook(p, 'after-timeout')
                    race_hook(p, 'reap-early')
                    race_hook(p, 'before-poll')
                    # Only kill CMD if it is still running; if it has exited
                    # meanwhile, its real status stands. The check does not
                    # reap CMD (WNOWAIT; poll() would), so that its pid
                    # still names its group for kill_group, which reaps it
                    # only after killing the group.
                    if os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOHANG | os.WNOWAIT) is None:
                        race_hook(p, 'before-kill')
                        kill_sent = True
            finally:
                # Kill the group: CMD itself if it is still running (at the
                # bound, or because the wait was interrupted), and in any case
                # anything it left behind. CMD is not reaped yet if it is
                # still running or exited during the wait (waitid WNOWAIT),
                # so its pid still names the group.
                kill_group(p)
        finally:
            # Popen failed, or the cleanup has run: the original mask. A
            # pending interruption is taken here, by top's handler.
            signal.pthread_sigmask(signal.SIG_SETMASK, mask)
        if how == 'interrupted':
            raise Interrupted('interrupted by signal %d' % sig)
        sec = time.monotonic() - t0
        fo.seek(0)
        fe.seek(0)
        dec = lambda b: b.decode('utf-8', errors='replace')
        watchdog = kill_sent and p.returncode == -signal.SIGKILL
        return Run(p.returncode, watchdog, kill_sent, dec(fo.read()), dec(fe.read()), sec)


def classify(run, probe, bound):
    rc, out, err = run.rc, run.out, run.err
    if run.watchdog:
        # Still running at the bound, and then dead of SIGKILL (ours, or,
        # the known limit, one from outside at the same moment).
        return 'exhausted', 0, ['bound %ss' % bound]
    if run.kill_sent:
        # We sent SIGKILL at the bound, but CMD ended some other way.
        raise RunnerError('cerberus still running at the %ss bound, but its status after the '
                          "watchdog's SIGKILL is %d, not death by that SIGKILL: %s"
                          % (bound, rc, err.strip()[:160]))
    if rc < 0:
        # Killed by a signal we did not send (OOM killer, external kill).
        raise RunnerError('cerberus killed by signal %d after %.1fs, not by the %ss watchdog: %s'
                          % (-rc, run.sec, bound, err.strip()[:160]))
    if rc not in (0, 1):
        raise RunnerError('cerberus exit status %d: %s' % (rc, err.strip()[:200]))
    if err.strip():
        raise RunnerError('unexpected stderr: %s' % err.strip()[:200])
    recs = []
    for line in out.splitlines():
        if not line.strip():
            continue
        try:
            r = json.loads(line)
        except (ValueError, RecursionError):
            raise RunnerError('non-JSON output line: %s' % line[:120])
        if not isinstance(r, dict) or not isinstance(r.get('details'), dict):
            raise RunnerError('malformed record: %s' % line[:120])
        recs.append(r)
    if not recs:
        raise RunnerError('no result records (exit status %d)' % rc)
    # Several records carry indices 0..n-1 (ints, not booleans or floats);
    # a lone record (the single-result format) may omit its index, but if
    # it has one it must be 0.
    idx = [r.get('execution', 0 if len(recs) == 1 else None) for r in recs]
    if any(type(x) is not int for x in idx) or idx != list(range(len(recs))):
        raise RunnerError('execution indices are not 0..%d' % (len(recs) - 1)
                          if len(recs) > 1 else 'the lone record has execution index %r, not 0'
                          % recs[0].get('execution'))
    outs = set()
    for r in recs:
        st, d = r.get('status'), r['details']
        if st == 'Defined':
            if not isinstance(d.get('value'), str) or d.get('blocked') is not False:
                raise RunnerError('malformed or blocked Defined record: %s' % json.dumps(r)[:160])
            outs.add(d['value'])
        elif st == 'Undefined':
            if not isinstance(d.get('ub'), str):
                raise RunnerError('malformed Undefined record: %s' % json.dumps(r)[:160])
            outs.add(d['ub'])
        elif st == 'Error':
            # The diagnostic is part of the result: an Error record whose
            # msg is missing, not a string, or blank is malformed.
            if len(recs) != 1 or rc != 1 or not isinstance(d.get('msg'), str) \
                    or not d['msg'].strip() or not isinstance(d.get('kind', ''), str):
                raise RunnerError('malformed Error record: %s' % json.dumps(r)[:160])
            if not host_accepts(probe, bound):
                raise RunnerError('probe is not valid C11 for the host cc; Cerberus: %s' % d['msg'][:120])
            first = next(x for x in d['msg'].splitlines() if x.strip()).strip()
            return 'unsupported', 1, ['%s: %s' % (d.get('kind', '?'), first)]
        else:
            raise RunnerError('unknown status %r' % st)
    n_ub = sum(r['status'] == 'Undefined' for r in recs)
    if n_ub == 0 and rc != 0:
        raise RunnerError('every execution Defined but exit status %d' % rc)
    cat = 'none' if n_ub == 0 else ('every' if n_ub == len(recs) else 'some')
    return cat, len(recs), sorted(outs)


def load_expected(path):
    exp = {}
    for ln, line in enumerate(open(path), 1):
        line = line.rstrip('\n')
        if not line.strip() or line.lstrip().startswith('#'):
            continue
        head, sep, outs = line.partition('|')
        f = head.split()
        if not sep or len(f) != 5:
            raise RunnerError('%s:%d: expected "probe ours cerberus relation execs | outcomes"' % (path, ln))
        probe, ours, cerb, rel, execs = f
        if cerb not in CATS or rel not in RELS or not execs.isdigit() or probe in exp:
            raise RunnerError('%s:%d: bad entry' % (path, ln))
        outs = sorted(o.strip() for o in outs.split(';') if o.strip())
        exp[probe] = (ours, cerb, rel, int(execs), outs)
    return exp


def relation(ours, outside, cat):
    if outside:
        return 'outside-overlap'
    return 'agree' if ours == cat else 'known-disagreement'


CHECK_MODULE = 'VerifiedCC.Spike.WitnessCheck'
CHECK_HEAD = [r'/-',
              r'Copyright \(c\) [0-9]{4} Lean FRO, LLC\.',
              r'Released under the Apache License 2\.0; see LICENSE and NOTICE\.',
              r'-/',
              r'import VerifiedCC\.Spike\.WitnessProbes']
CHECK_NS = 'VerifiedCC.Spike.WitnessProbes'
N = r'[0-9]+'
CHECK_LINE = {
    'none': r'VerdictNone fm (p[0-9]+) %s \[(?:%s(?:, %s)*)?\]' % (N, N, N),
    'some': r'VerdictSome fm (p[0-9]+) %s' % N,
    'every': r'VerdictEvery fm (p[0-9]+)',
}
CHECK_LINE = {v: re.compile(r'example \(fm : FloatModel\) : %s := probe_(p[0-9]+)_%s fm' % (t, v))
              for v, t in CHECK_LINE.items()}
CHECK_HASH = re.compile(r'example : (p[0-9]+)_source_sha256 = "([0-9a-f]{64})" := rfl')


def lean_verdicts(path):
    """({probe id: verdict}, {probe id: source sha256}) from the check file
    PATH, which must be in the fixed format: the copyright header, the
    import, an optional module docstring `/-!` ... `-/` with no `/-` or
    `-/` inside, the namespace, then only blank lines and, for each probe,
    the line `example : pNN_source_sha256 = "HEX" := rfl` immediately
    followed by the line `example (fm : FloatModel) : VerdictX fm pNN ...
    := probe_pNN_x fm`, and the `end` of the namespace. Nothing else (no
    other command, comment or attribute) may appear, so every listed line
    is a declaration that `lake build` elaborates."""
    lines = read(path).split('\n')
    if lines and lines[-1] == '':
        lines.pop()
    bad = lambda n, why: RunnerError('%s:%d: %s (the file has a fixed format; '
                                     'docs/design/CERBERUS-WITNESS.md, Lean check)' % (path, n, why))
    for n, pat in enumerate(CHECK_HEAD):
        if n >= len(lines) or not re.fullmatch(pat, lines[n]):
            raise bad(n + 1, 'expected the line %r' % pat)
    k = len(CHECK_HEAD)
    skip = lambda k: next((m for m in range(k, len(lines)) if lines[m] != ''), len(lines))
    k = skip(k)
    if k < len(lines) and lines[k] == '/-!':
        k += 1
        while k < len(lines) and lines[k] != '-/':
            if '/-' in lines[k] or '-/' in lines[k]:
                raise bad(k + 1, 'comment delimiter inside the module docstring')
            k += 1
        if k == len(lines):
            raise bad(k, 'unterminated module docstring')
        k = skip(k + 1)
    if k >= len(lines) or lines[k] != 'namespace ' + CHECK_NS:
        raise bad(k + 1, 'expected "namespace %s"' % CHECK_NS)
    out, hashes, pending = {}, {}, None
    for n in range(k + 1, len(lines)):
        line = lines[n]
        h = CHECK_HASH.fullmatch(line)
        if pending is not None and (h or line == '' or line.startswith('end ')):
            raise bad(n + 1, 'the hash line of %s is not followed by its verdict line' % pending)
        if h:
            if h.group(1) in hashes:
                raise bad(n + 1, 'a second hash line for %s' % h.group(1))
            hashes[h.group(1)] = h.group(2)
            pending = h.group(1)
            continue
        if line == '':
            continue
        if line == 'end ' + CHECK_NS:
            if any(x != '' for x in lines[n + 1:]):
                raise bad(n + 2, 'text after the end of the namespace')
            return out, hashes
        for v, pat in CHECK_LINE.items():
            m = pat.fullmatch(line)
            if m:
                break
        else:
            raise bad(n + 1, 'not a verdict line: %s' % line[:100])
        if m.group(1) != m.group(2):
            raise bad(n + 1, 'program %s used with the theorem of %s' % (m.group(1), m.group(2)))
        if m.group(1) in out:
            raise bad(n + 1, 'a second line for %s' % m.group(1))
        if pending != m.group(1):
            raise bad(n + 1, 'the verdict line of %s is not preceded by its hash line '
                      '"example : %s_source_sha256 = \"<sha256 of the probe>\" := rfl"'
                      % (m.group(1), m.group(1)))
        pending = None
        out[m.group(1)] = v
    raise bad(len(lines), 'no "end %s"' % CHECK_NS)


def lean_strip_comments(text):
    """The start of TEXT with every Lean comment replaced by a space: a
    line comment `--` to the end of its line, and a block comment `/-`
    ... `-/`, which nests (inside it `--` and `/-!` start nothing). A doc
    comment `/--` or `/-!` outside any comment is not a comment but the
    start of a command (Lean rejects an import after one), so the result
    stops there with the token `/-!`. An unterminated block comment runs
    to the end of TEXT. String literals are not recognised: the only use
    is the import header, which has none (lean_header_imports stops at
    the first token that is not part of the header)."""
    out, i, depth, n = [], 0, 0, len(text)
    while i < n:
        two = text[i:i + 2]
        if depth:
            if two == '/-':
                depth, i = depth + 1, i + 2
            elif two == '-/':
                depth, i = depth - 1, i + 2
                if not depth:
                    out.append(' ')
            else:
                i += 1
        elif text[i:i + 3] in ('/--', '/-!'):
            out.append(' /-! ')
            break
        elif two == '/-':
            depth, i = 1, i + 2
        elif two == '--':
            j = text.find('\n', i)
            i = n if j < 0 else j
            out.append(' ')
        else:
            out.append(text[i])
            i += 1
    return ''.join(out)


def lean_header_imports(text):
    """The modules imported by the import header of the Lean module TEXT:
    after removing comments (up to the first doc comment, which ends
    it), an optional `module` and an optional `prelude`, then the
    `import` commands (each optionally after `public`,
    `private` or `meta`, and with an optional `all`), up to the first
    token that is not part of one. An import after that is not in the
    header (Lean rejects it), so it is not returned."""
    toks = lean_strip_comments(text).split()
    i, out = 0, []
    for kw in ('module', 'prelude'):
        if i < len(toks) and toks[i] == kw:
            i += 1
    while i < len(toks):
        j = i
        while j < len(toks) and toks[j] in ('public', 'private', 'meta'):
            j += 1
        if j >= len(toks) or toks[j] != 'import':
            break
        j += 1
        if j < len(toks) and toks[j] == 'all':
            j += 1
        if j >= len(toks):
            break
        out.append(toks[j])
        i = j + 1
    return out


def lean_imported(root):
    """Whether the root module file ROOT imports the check module in its
    import header, outside any comment (so that `lake build` of the
    default targets elaborates it). CI also builds the check module
    explicitly (.github/workflows/ci.yml), independently of this."""
    return CHECK_MODULE in lean_header_imports(read(root))


def probe_id(name):
    m = re.match(r'(p[0-9]+)_', name)
    return m.group(1) if m else None


def lean_list_diff(verdicts, exp):
    """Problems where the check file's (probe id, verdict) pairs differ from
    those of EXPECTED's in-overlap entries."""
    want, problems = {}, []
    for n, (ours, _, rel, _, _) in sorted(exp.items()):
        if rel == 'outside-overlap':
            continue
        pid = probe_id(n)
        if pid is None or pid in want:
            problems.append('EXPECTED entry %s: no pNN_ prefix, or a second entry with it' % n)
            continue
        want[pid] = ours
    for pid in sorted(set(want) | set(verdicts)):
        w, g = want.get(pid), verdicts.get(pid)
        if w != g:
            problems.append('%s: EXPECTED has verdict %s, the Lean file %s' % (
                pid, w or '(no in-overlap entry)', g or '(no line)'))
    return problems


def snapshot(path, scratch, i):
    """Read the probe PATH once and write those bytes to a private file in
    the private scratch directory SCRATCH (mode 0700, from mkdtemp), under
    the probe's own basename in a subdirectory of its own (argument I), so
    that two probes with one basename do not collide. Returns (bytes,
    snapshot path). The verdict and the hash are taken from these bytes,
    and Cerberus and the host cc are given only the snapshot, so a probe
    replaced after it is read cannot be the one that is run (twenty-third
    review: the helper read the verdict, then hashed the file, then gave
    Cerberus the original pathname)."""
    with open(path, 'rb') as f:
        data = f.read()
    d = os.path.join(scratch, str(i))
    os.mkdir(d, 0o700)
    snap = os.path.join(d, os.path.basename(path))
    fd = os.open(snap, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o400)
    with os.fdopen(fd, 'wb') as f:
        f.write(data)
    return data, snap


# A preprocessing directive that reads another file (`#include`,
# `#include_next`, `#import`, `#embed`), with `#` also spelled `%:` or
# `??=`, after backslash-newlines are removed. Matched anywhere in the
# source, comments and strings included (refusing too much is harmless),
# both in the text as written and with every comment replaced by a space
# (strip_comments).
READS_FILE = re.compile(r'(?:#|%:|\?\?=)\s*(include_next|include|import|embed)(?![A-Za-z0-9_])\s*(.?)')

# The tokens strip_comments copies whole: an identifier (so that a digit in
# it starts no number, and a prefix such as L or u8 is followed by its
# literal), a preprocessing number (with C23 digit separators, so that
# 1'000 starts no character constant), and a string literal or character
# constant (ending at its closing quote or, unterminated, before the end
# of the line), so that `/*` or `//` inside one starts no comment.
_LEX_TOKEN = re.compile(r"[A-Za-z_][A-Za-z0-9_]*"
                        r"|\.?[0-9](?:[eEpP][+-]|'[0-9A-Za-z_]|[0-9A-Za-z_.])*"
                        r"|\"(?:\\[^\n]|[^\"\\\n])*\"?"
                        r"|'(?:\\[^\n]|[^'\\\n])*'?")


def strip_comments(text):
    """TEXT (backslash-newlines already removed) with each comment replaced
    by one space, as C translation phase 3 does: a `/* */` comment (to the
    end of TEXT if unterminated) and a `//` comment (up to the newline),
    neither recognised inside a string literal or character constant
    (twenty-fifth review: `#/**/include "local.h"` is a directive that the
    text as written does not show)."""
    out, i, n = [], 0, len(text)
    while i < n:
        if text.startswith('/*', i):
            j = text.find('*/', i + 2)
            i = n if j < 0 else j + 2
            out.append(' ')
        elif text.startswith('//', i):
            j = text.find('\n', i)
            i = n if j < 0 else j
            out.append(' ')
        else:
            m = _LEX_TOKEN.match(text, i)
            j = m.end() if m else i + 1
            out.append(text[i:j])
            i = j
    return ''.join(out)


def check_self_contained(data):
    """Raise RunnerError unless the probe source DATA is self-contained:
    every directive that reads another file names a system header
    (`<...>`). Only the probe file is snapshotted (snapshot), so a quoted
    `#include "local.h"` (or a macro, which may expand to one) would name
    a file beside the probe that the snapshot lacks; the probes must not
    use one (twenty-fourth review). The directives are looked for both in
    the text as written and with its comments replaced by spaces
    (strip_comments, which keeps every newline outside a block comment;
    the line reported is that of the text searched)."""
    raw = data.decode('utf-8').replace('\\\n', '')
    for text in (raw, strip_comments(raw)):
        check_reads_file(text)


def check_reads_file(text):
    for m in READS_FILE.finditer(text):
        if m.group(2) != '<':
            line = text.count('\n', 0, m.start()) + 1
            raise RunnerError('probe is not self-contained: line %d has %r; only the probe file '
                              'is given to Cerberus and the host cc, so a probe may include only '
                              'system headers (<...>), not a file beside it'
                              % (line, text[m.start():m.end() + 20].split('\n')[0]))


def lean_status(verdicts, hashes, name, ours, outside, sha):
    """('ok' or '-', None) or (status, problem). SHA: the sha256 of the
    probe's C source, which must be the one recorded for its translation."""
    if outside:
        return '-', None
    pid = probe_id(name)
    if not pid:
        return 'NO-ID', 'probe name has no pNN_ prefix, so no Lean theorem can be named for it'
    got = verdicts.get(pid)
    if got is None:
        return 'MISSING', 'no line for probe_%s_%s' % (pid, ours)
    if got != ours:
        return 'WRONG', 'expected verdict %s (probe_%s_%s), found probe_%s_%s' % (ours, pid, ours, pid, got)
    if hashes.get(pid) != sha:
        return 'STALE', ('the C source has sha256 %s, but the Lean translation %s was reviewed '
                         'against the source with sha256 %s, so the theorem is not about this '
                         'program; re-review the translation in VerifiedCC/Spike/WitnessProbes.lean '
                         'against this source, then update %s_source_sha256 there and its line'
                         % (sha, pid, hashes.get(pid), pid))
    return 'ok', None


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cerberus', required=True)
    ap.add_argument('--version', required=True)
    ap.add_argument('--bound', type=int, required=True)
    ap.add_argument('--expected', required=True)
    ap.add_argument('--lean-file', required=True)
    ap.add_argument('--lean-root', required=True)
    ap.add_argument('--lean-check', choices=('auto', 'on', 'off'), default='auto')
    ap.add_argument('--full', action='store_true')
    ap.add_argument('--format-only', action='store_true')
    ap.add_argument('probes', nargs='*')
    a = ap.parse_args()
    if not a.probes and not a.format_only:
        ap.error('no probes given')
    bound, probes = a.bound, a.probes
    if bound <= 0:
        print('error: the bound must be positive', file=sys.stderr)
        return 2
    lean_on = a.lean_check == 'on' or (a.lean_check == 'auto' and os.path.isfile(a.lean_file))
    try:
        exp = load_expected(a.expected)
        if lean_on and not os.path.isfile(a.lean_file):
            raise RunnerError('--lean-check: no Lean file %s' % a.lean_file)
        thms, hashes = lean_verdicts(a.lean_file) if lean_on else ({}, {})
        if lean_on and not lean_imported(a.lean_root):
            raise RunnerError('%s does not import %s, so lake build would not check it'
                              % (a.lean_root, CHECK_MODULE))
    except (RunnerError, OSError, ValueError) as e:
        print('error: %s' % e, file=sys.stderr)
        return 2
    if a.format_only:
        return 0
    print('cerberus %s (%s); flags: %s; watchdog %ss per run; Lean check: %s' % (
        a.version, a.cerberus, ' '.join(FLAGS), bound,
        ('on (%s)' % a.lean_file) if lean_on else 'off (no %s)' % a.lean_file
        if a.lean_check == 'auto' else 'off'))
    rows, errors, changes, lean_fail = [], [], [], []
    if lean_on:
        lean_fail += ['list: %s' % c for c in lean_list_diff(thms, exp)]
    names = []
    scratch = tempfile.mkdtemp(prefix='cerberus-witness-')
    try:
        return probe_rows(a, probes, bound, scratch, exp, thms, hashes, lean_on,
                          rows, errors, changes, lean_fail, names)
    finally:
        shutil.rmtree(scratch, ignore_errors=True)


def probe_rows(a, probes, bound, scratch, exp, thms, hashes, lean_on,
               rows, errors, changes, lean_fail, names):
    for i, f in enumerate(probes):
        n = os.path.basename(f)[:-2] if f.endswith('.c') else os.path.basename(f)
        names.append(n)
        try:
            data, snap = snapshot(f, scratch, i)
            check_self_contained(data)
            ours, outside = probe_verdict(data.decode('utf-8'))
            sha = hashlib.sha256(data).hexdigest()
            run = run_cerberus([a.cerberus] + FLAGS + [snap], bound)
            cat, execs, outs = classify(run, snap, bound)
        except (RunnerError, OSError, ValueError, RecursionError) as e:
            errors.append('%s (argument %d): %s' % (f, i + 1, e))
            rows.append((n, '?', 'ERROR', 'ERROR', '', '', str(e)[:80]))
            continue
        lean = 'off'
        if lean_on:
            lean, problem = lean_status(thms, hashes, n, ours, outside, sha)
            if problem:
                lean_fail.append('%s: %s in %s' % (n, problem, a.lean_file))
        rel = relation(ours, outside, cat)
        got = (ours, cat, rel, execs, outs)
        status = 'ok'
        if n not in exp:
            changes.append('%s: no entry in tests/cerberus/EXPECTED' % n)
            status = 'NEW'
        elif exp[n] != got:
            e = exp[n]
            diffs = [k for k, x, y in zip(('ours', 'cerberus', 'relation', 'execs', 'outcomes'), e, got) if x != y]
            changes.append('%s: %s changed: expected %s, got %s' % (
                n, ', '.join(diffs), fmt_entry(n, *e), fmt_entry(n, *got)))
            status = 'CHANGED'
        rows.append((n, ours, cat, rel, status, lean, '%d exec: %s' % (execs, '; '.join(outs))))
    if a.full:
        for n in sorted(set(exp) - set(names)):
            changes.append('%s: in tests/cerberus/EXPECTED but no such probe was run' % n)
    hdr = ('probe', 'ours', 'cerberus', 'relation', 'check', 'lean', 'cerberus outcomes')
    w = [max(len(r[k]) for r in rows + [hdr]) for k in range(6)]
    fmt = '  '.join('%%-%ds' % x for x in w) + '  %s'
    print(fmt % hdr)
    for r in rows:
        print(fmt % r)
    ok_rows = [r for r in rows if r[2] != 'ERROR']
    count = lambda rel: sum(r[3] == rel for r in ok_rows)
    print('summary: %d probes; in the overlap: %d agree, %d known disagreements; '
          '%d outside the overlap; %d runner errors' % (
              len(rows), count('agree'), count('known-disagreement'), count('outside-overlap'), len(errors)))
    for e in errors:
        print('error: %s' % e, file=sys.stderr)
    for c in changes:
        print('changed: %s' % c, file=sys.stderr)
    for c in lean_fail:
        print('lean: %s' % c, file=sys.stderr)
    if errors:
        return 2
    if changes or lean_fail:
        return 1
    print('all results match tests/cerberus/EXPECTED' +
          ('; the Lean verdict list is that of EXPECTED' if lean_on else ''))
    return 0


def fmt_entry(n, ours, cat, rel, execs, outs):
    return '"%s %s %s %s %d | %s"' % (n, ours, cat, rel, execs, '; '.join(outs))


def on_signal(signum, _frame):
    raise Interrupted('interrupted by signal %d' % signum)


# Whether this process is a child subreaper (set up by top).
SUBREAPER = False


def setup_children():
    """SIGCHLD back to its default disposition, and the helper a child
    subreaper. A launcher may start the helper with SIGCHLD ignored
    (SIG_IGN is inherited across exec); then Linux reaps exited children
    at once, even with SIGCHLD blocked, so the run's leader could vanish
    before its group is killed (kill_group would then refuse to signal the
    group, leaving the leader's children running), and waits would fail.
    The run inherits SIG_DFL too (it is not the launcher's SIG_IGN given
    back): the pinned Cerberus run does not depend on how the helper was
    launched. PR_SET_CHILD_SUBREAPER (Linux 3.4+; if prctl fails, there is
    no sweep) makes the run's orphans our children, so that sweep_orphans
    can kill them by pid."""
    global SUBREAPER
    signal.signal(signal.SIGCHLD, signal.SIG_DFL)
    try:
        import ctypes
        SUBREAPER = ctypes.CDLL(None, use_errno=True).prctl(36, 1, 0, 0, 0) == 0
    except (OSError, AttributeError):
        SUBREAPER = False


def top():
    """main, with every way out other than its own status mapped to exit 2
    (a runner error), never 1 (which means a result differs): an
    interruption (SIGINT, SIGTERM, SIGHUP), after run_cerberus has killed
    the run's process group, and any unexpected exception (a bug, or
    malformed input this script fails to diagnose)."""
    setup_children()
    signal.signal(signal.SIGTERM, on_signal)
    signal.signal(signal.SIGHUP, on_signal)
    try:
        return main()
    except SystemExit:
        raise
    except (KeyboardInterrupt, Interrupted) as e:
        print('error: %s; runner error' % (str(e) or 'interrupted'), file=sys.stderr)
        return 2
    except BaseException:
        import traceback
        traceback.print_exc()
        print('error: unexpected exception (a bug in the helper); runner error', file=sys.stderr)
        return 2


if __name__ == '__main__':
    sys.exit(top())
