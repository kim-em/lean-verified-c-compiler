"""Classify Cerberus runs and compare them with tests/cerberus/EXPECTED.

Helper of scripts/cerberus-witness.sh, which runs Cerberus (as a black
box) on each probe and leaves, for argument index i, the files
  i.out  Cerberus's stdout (JSON records, one per explored execution)
  i.err  Cerberus's stderr
  i.rc   Cerberus's exit status, or 137 if the wall-clock bound killed it
  i.sec  elapsed wall-clock seconds
in a temporary directory. The categories and the black-box evidence for
how each is recognised are in docs/design/CERBERUS-WITNESS.md,
*Classification*.

Usage: python3 -I cerberus_witness.py TMPDIR BOUND EXPECTED FULL PROBE.c...
FULL is 1 when every probe was run (then EXPECTED must list exactly the
probes given). Exit status: 0 every result matches EXPECTED; 1 some result
differs from EXPECTED; 2 a runner error or a malformed or unknown result.
"""
import json
import os
import re
import subprocess
import sys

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


def classify(tmp, i, probe, bound):
    rc = int(read(os.path.join(tmp, '%d.rc' % i)))
    sec = float(read(os.path.join(tmp, '%d.sec' % i)))
    out = read(os.path.join(tmp, '%d.out' % i))
    err = read(os.path.join(tmp, '%d.err' % i))
    if rc == 137:
        # Killed by SIGKILL. Only `exhausted` if it was our bound that did it.
        if sec < bound * 0.95:
            raise RunnerError('killed after %.1fs, before the %ss bound' % (sec, bound))
        return 'exhausted', 0, ['bound %ss' % bound]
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


def main():
    tmp, bound, exp_path, full = sys.argv[1], float(sys.argv[2]), sys.argv[3], sys.argv[4] == '1'
    probes = sys.argv[5:]
    try:
        exp = load_expected(exp_path)
    except (RunnerError, OSError) as e:
        print('error: %s' % e, file=sys.stderr)
        return 2
    rows, errors, changes = [], [], []
    names = []
    for i, f in enumerate(probes):
        n = os.path.basename(f)[:-2] if f.endswith('.c') else os.path.basename(f)
        names.append(n)
        try:
            ours, outside = probe_verdict(read(f))
            cat, execs, outs = classify(tmp, i, f, bound)
        except (RunnerError, OSError, ValueError) as e:
            errors.append('%s (argument %d): %s' % (f, i + 1, e))
            rows.append((n, '?', 'ERROR', 'ERROR', '', str(e)[:80]))
            continue
        rel = relation(ours, outside, cat)
        got = (ours, cat, rel, execs, outs)
        status = 'ok'
        if n not in exp:
            changes.append('%s: no entry in tests/cerberus/EXPECTED' % n)
            status = 'NEW'
        elif exp[n] != got:
            e = exp[n]
            diffs = [k for k, a, b in zip(('ours', 'cerberus', 'relation', 'execs', 'outcomes'), e, got) if a != b]
            changes.append('%s: %s changed: expected %s, got %s' % (
                n, ', '.join(diffs), fmt_entry(n, *e), fmt_entry(n, *got)))
            status = 'CHANGED'
        rows.append((n, ours, cat, rel, status, '%d exec: %s' % (execs, '; '.join(outs))))
    if full:
        for n in sorted(set(exp) - set(names)):
            changes.append('%s: in tests/cerberus/EXPECTED but no such probe was run' % n)
    hdr = ('probe', 'ours', 'cerberus', 'relation', 'check', 'cerberus outcomes')
    w = [max(len(r[k]) for r in rows + [hdr]) for k in range(5)]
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
    if errors:
        return 2
    if changes:
        return 1
    print('all results match tests/cerberus/EXPECTED')
    return 0


def fmt_entry(n, ours, cat, rel, execs, outs):
    return '"%s %s %s %s %d | %s"' % (n, ours, cat, rel, execs, '; '.join(outs))


if __name__ == '__main__':
    sys.exit(main())
