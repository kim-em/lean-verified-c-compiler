#!/usr/bin/env bash
# Cerberus as a differential witness (PLAN.md, *Validation*, "An
# independent witness"). Runs the Cerberus binary, as a black box, on the
# probes in tests/cerberus/ and prints, for each, the spike semantics'
# verdict (from the probe's `// spike-verdict:` line) next to Cerberus's,
# in the four categories of PLAN.md. Not part of tests/run.sh. See
# docs/design/CERBERUS-WITNESS.md for the pinned version, the licence, the
# installation and the investigation of every disagreement.
#
# Usage: scripts/cerberus-witness.sh [-t SECONDS] [PROBE.c ...]
#   -t SECONDS  wall-clock bound per Cerberus run (default 60); a run that
#               hits it is reported as "exhausted"
# Environment: CERB_OPAM_SWITCH (default "cerberus"), OPAM (default
# ~/.local/bin/opam, else opam on PATH).
#
# Categories (Cerberus column):
#   none        every explored execution is defined (no UB found)
#   some        some, but not every, explored execution reaches UB
#   every       every explored execution reaches UB
#   unsupported Cerberus rejects the input (frontend error)
#   exhausted   the search hit the wall-clock bound without finishing
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd)
bound=60
if [ "${1:-}" = "-t" ]; then bound=$2; shift 2; fi
opam=${OPAM:-$HOME/.local/bin/opam}
[ -x "$opam" ] || opam=$(command -v opam) || { echo "opam not found" >&2; exit 2; }
sw=${CERB_OPAM_SWITCH:-cerberus}
eval "$("$opam" env --switch="$sw" --set-switch)" || { echo "opam switch $sw missing" >&2; exit 2; }
command -v cerberus >/dev/null || { echo "cerberus not installed in switch $sw" >&2; exit 2; }

# The pinned configuration (docs/design/CERBERUS-WITNESS.md, Invocation).
flags=(--exec --json-batch --mode=exhaustive --std=c11
       --impl=gcc_4.9.0_x86_64-apple-darwin10.8.0 --switches=PNVI_ae_udi)

if [ $# -eq 0 ]; then set -- "$root"/tests/cerberus/p*.c; fi
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
echo "cerberus $(cerberus --version); flags: ${flags[*]}; bound ${bound}s per run"
for f in "$@"; do
  n=$(basename "$f" .c)
  timeout "$bound" cerberus "${flags[@]}" "$f" > "$tmp/$n.json" 2> "$tmp/$n.err"
  echo $? > "$tmp/$n.rc"
done
python3 -I - "$tmp" "$@" <<'EOF'
import json, os, re, sys
tmp, probes = sys.argv[1], sys.argv[2:]
rows = []
for f in probes:
    n = os.path.basename(f)[:-2]
    src = open(f).read()
    m = re.search(r'^// spike-verdict: *(\S+)', src, re.M)
    ours = m.group(1) if m else '?'
    rc = int(open(os.path.join(tmp, n + '.rc')).read())
    recs = []
    for line in open(os.path.join(tmp, n + '.json')):
        line = line.strip()
        if line.startswith('{'):
            try:
                recs.append(json.loads(line))
            except ValueError:
                pass
    detail = ''
    if rc == 124:
        cat = 'exhausted'
    elif any(r.get('status') == 'Error' for r in recs) or not recs:
        cat = 'unsupported'
        e = [r for r in recs if r.get('status') == 'Error']
        detail = e[0]['details'].get('msg', '') if e else open(os.path.join(tmp, n + '.err')).read().strip()[:60]
    else:
        ub = [r for r in recs if r.get('status') == 'Undefined']
        ok = [r for r in recs if r.get('status') == 'Defined']
        cat = 'none' if not ub else ('every' if len(ub) == len(recs) else 'some')
        outs = sorted({r['details'].get('ub', '?') for r in ub} |
                      {r['details'].get('value', '?') for r in ok})
        detail = '%d exec: %s' % (len(recs), ', '.join(outs))
    rows.append((n, ours, cat, 'agree' if ours == cat else 'DIFFER', detail))
w = [max(len(r[i]) for r in rows + [('probe', 'spike', 'cerberus', 'result', '')]) for i in range(4)]
fmt = '%-{}s  %-{}s  %-{}s  %-{}s  %s'.format(*w)
print(fmt % ('probe', 'spike', 'cerberus', 'result', 'cerberus outcomes'))
for r in rows:
    print(fmt % r)
EOF
