"""Run Cerberus on the probes, classify each run and compare the results
with tests/cerberus/EXPECTED.

Helper of scripts/cerberus-witness.sh, which sets up and checks the pinned
Cerberus (opam switch, binary, version) and then hands over to this
script. This script runs the binary, as a black box, on each probe with
the pinned flags (FLAGS), bounded by its own wall-clock watchdog: the run
is started in a fresh process group, and if it has not finished after
BOUND seconds this script kills the group with SIGKILL. Only a run that
was still running at the bound and whose status is then death by SIGKILL
is `exhausted`; a run killed by any other signal (the kernel's OOM killer,
an external `kill`, even one landing between the timeout and our kill) is
a runner error. The categories and the black-box evidence for how each is
recognised are in docs/design/CERBERUS-WITNESS.md, *Classification*.

With the Lean check on (the default when the Lean file exists), every
probe in the overlap must have a theorem `probe_<id>_<verdict>` in that
file, where <id> is the `pNN` prefix of the probe's file name and
<verdict> its recorded `// spike-verdict:`; no theorem `probe_<id>_X` with
another X may exist. The check is by name only; `lake build` checks the
theorems themselves.

Usage: python3 -I cerberus_witness.py --cerberus PATH --version V
         --bound SECONDS --expected EXPECTED --lean-file FILE
         [--lean-check auto|on|off] [--full] PROBE.c...
--full means every probe was run (then EXPECTED must list exactly the
probes given). Exit status: 0 every result matches EXPECTED and the Lean
check passes (or is off); 1 some result differs from EXPECTED, or a Lean
theorem is missing or disagrees; 2 a setup error, a runner error, or a
malformed or unknown result.
"""
import argparse
import json
import os
import re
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


def host_accepts(probe):
    """Whether the host C compiler accepts the probe as C11. A Cerberus
    frontend error on a probe the host accepts is `unsupported`; on one it
    rejects, the probe itself is broken (a runner error)."""
    r = subprocess.run(['cc', '-std=c11', '-pedantic-errors', '-fsyntax-only', probe],
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return r.returncode == 0


class Run:
    """One Cerberus run: exit status (negative: killed by that signal),
    whether our watchdog's kill ended it, whether the watchdog sent its
    kill at all, stdout, stderr, elapsed seconds."""

    def __init__(self, rc, watchdog, kill_sent, out, err, sec):
        self.rc, self.watchdog, self.kill_sent = rc, watchdog, kill_sent
        self.out, self.err, self.sec = out, err, sec


# Test-only hook (tests/cerberus/selftest.sh): name a point of the
# watchdog, `before-poll` or `before-kill`, at which the helper makes the
# run die of SIGTERM (left unreaped), reproducing deterministically a run
# that exits from another signal between the timeout and our kill.
RACE_HOOK = os.environ.get('CERB_WITNESS_SELFTEST_RACE', '')


def race_hook(p, point):
    if RACE_HOOK == point:
        os.kill(p.pid, signal.SIGTERM)
        os.waitid(os.P_PID, p.pid, os.WEXITED | os.WNOWAIT)


def run_cerberus(cmd, bound):
    """Run CMD with stdin from /dev/null, in its own process group, under
    a watchdog of BOUND seconds that kills the whole group with SIGKILL.
    `watchdog` is True exactly when the watchdog fired and its kill is what
    ended CMD: CMD had not exited after BOUND seconds, we then sent SIGKILL,
    and CMD's status is death by SIGKILL. `kill_sent` records that we sent
    it at the bound. If CMD exits in between (it is found exited after the
    timeout, before we signal), the run is classified by its real status.
    Output goes to files, not pipes, so the wait is for CMD's own exit (not
    for EOF, which a leftover child holding the pipe would delay)."""
    t0 = time.monotonic()
    with tempfile.TemporaryFile() as fo, tempfile.TemporaryFile() as fe:
        p = subprocess.Popen(cmd, stdin=subprocess.DEVNULL, stdout=fo, stderr=fe,
                             start_new_session=True)
        kill_sent = False
        try:
            p.wait(timeout=bound)
        except subprocess.TimeoutExpired:
            race_hook(p, 'before-poll')
            # Only kill CMD if it is still running: poll() reaps it if it
            # has exited meanwhile, and then its real status stands.
            if p.poll() is None:
                race_hook(p, 'before-kill')
                kill_sent = True
        # Kill the group: CMD itself if it is still running at the bound,
        # and in any case anything it left behind. CMD is not reaped yet if
        # kill_sent, so its pid still names the group.
        try:
            os.killpg(p.pid, signal.SIGKILL)
        except ProcessLookupError:
            pass
        p.wait()
        sec = time.monotonic() - t0
        fo.seek(0)
        fe.seek(0)
        dec = lambda b: b.decode('utf-8', errors='replace')
        watchdog = kill_sent and p.returncode == -signal.SIGKILL
        return Run(p.returncode, watchdog, kill_sent, dec(fo.read()), dec(fe.read()), sec)


def classify(run, probe, bound):
    rc, out, err = run.rc, run.out, run.err
    if run.watchdog:
        # Our own watchdog killed it: the run did not finish within the bound.
        return 'exhausted', 0, ['bound %ss' % bound]
    if run.kill_sent:
        # We sent SIGKILL at the bound, but CMD ended some other way first.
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
        except ValueError:
            raise RunnerError('non-JSON output line: %s' % line[:120])
        if not isinstance(r, dict) or not isinstance(r.get('details'), dict):
            raise RunnerError('malformed record: %s' % line[:120])
        recs.append(r)
    if not recs:
        raise RunnerError('no result records (exit status %d)' % rc)
    if len(recs) > 1 and [r.get('execution') for r in recs] != list(range(len(recs))):
        raise RunnerError('execution indices are not 0..%d' % (len(recs) - 1))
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
            if len(recs) != 1 or rc != 1 or not isinstance(d.get('msg'), str):
                raise RunnerError('malformed Error record: %s' % json.dumps(r)[:160])
            if not host_accepts(probe):
                raise RunnerError('probe is not valid C11 for the host cc; Cerberus: %s' % d['msg'][:120])
            return 'unsupported', 1, ['%s: %s' % (d.get('kind', '?'), d['msg'].splitlines()[0])]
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


THEOREM_RE = re.compile(r'^[ \t]*(?:@\[[^\]\n]*\][ \t]*)?(?:(?:private|protected)[ \t]+)?'
                        r'theorem[ \t]+probe_(p[0-9]+)_([A-Za-z0-9_]+)\b', re.M)


def lean_theorems(path):
    """{probe id: [verdict suffixes]} of the `theorem probe_pNN_X`
    declarations in PATH, ignoring comments."""
    src = read(path)
    src = re.sub(r'/-.*?-/', '', src, flags=re.S)
    src = re.sub(r'--[^\n]*', '', src)
    thms = {}
    for pid, v in THEOREM_RE.findall(src):
        thms.setdefault(pid, []).append(v)
    return thms


def lean_status(thms, name, ours, outside):
    """('ok' or '-', None) or (status, problem)."""
    if outside:
        return '-', None
    m = re.match(r'(p[0-9]+)_', name)
    if not m:
        return 'NO-ID', 'probe name has no pNN_ prefix, so no Lean theorem can be named for it'
    pid = m.group(1)
    want = 'probe_%s_%s' % (pid, ours)
    got = thms.get(pid, [])
    if got == [ours]:
        return 'ok', None
    if not got:
        return 'MISSING', 'no theorem %s' % want
    return 'WRONG', 'expected exactly theorem %s, found %s' % (
        want, ', '.join('probe_%s_%s' % (pid, v) for v in got))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--cerberus', required=True)
    ap.add_argument('--version', required=True)
    ap.add_argument('--bound', type=int, required=True)
    ap.add_argument('--expected', required=True)
    ap.add_argument('--lean-file', required=True)
    ap.add_argument('--lean-check', choices=('auto', 'on', 'off'), default='auto')
    ap.add_argument('--full', action='store_true')
    ap.add_argument('probes', nargs='+')
    a = ap.parse_args()
    bound, probes = a.bound, a.probes
    if bound <= 0:
        print('error: the bound must be positive', file=sys.stderr)
        return 2
    lean_on = a.lean_check == 'on' or (a.lean_check == 'auto' and os.path.isfile(a.lean_file))
    try:
        exp = load_expected(a.expected)
        if lean_on and not os.path.isfile(a.lean_file):
            raise RunnerError('--lean-check: no Lean file %s' % a.lean_file)
        thms = lean_theorems(a.lean_file) if lean_on else {}
    except (RunnerError, OSError) as e:
        print('error: %s' % e, file=sys.stderr)
        return 2
    print('cerberus %s (%s); flags: %s; watchdog %ss per run; Lean check: %s' % (
        a.version, a.cerberus, ' '.join(FLAGS), bound,
        ('on (%s)' % a.lean_file) if lean_on else 'off (no %s)' % a.lean_file
        if a.lean_check == 'auto' else 'off'))
    rows, errors, changes, lean_fail = [], [], [], []
    names = []
    for i, f in enumerate(probes):
        n = os.path.basename(f)[:-2] if f.endswith('.c') else os.path.basename(f)
        names.append(n)
        try:
            ours, outside = probe_verdict(read(f))
            run = run_cerberus([a.cerberus] + FLAGS + [f], bound)
            cat, execs, outs = classify(run, f, bound)
        except (RunnerError, OSError, ValueError) as e:
            errors.append('%s (argument %d): %s' % (f, i + 1, e))
            rows.append((n, '?', 'ERROR', 'ERROR', '', '', str(e)[:80]))
            continue
        lean = 'off'
        if lean_on:
            lean, problem = lean_status(thms, n, ours, outside)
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
          ('; every probe in the overlap has its Lean theorem' if lean_on else ''))
    return 0


def fmt_entry(n, ours, cat, rel, execs, outs):
    return '"%s %s %s %s %d | %s"' % (n, ours, cat, rel, execs, '; '.join(outs))


if __name__ == '__main__':
    sys.exit(main())
