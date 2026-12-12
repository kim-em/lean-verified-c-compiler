#!/usr/bin/env bash
# Audit for forbidden constructs: `sorry`, `axiom`, `@[extern]`,
# `@[implemented_by]` (PLAN.md, *Proofs*). Two checks:
#  1. textual, over every .lean file in the repository (outside .lake);
#  2. semantic, over the elaborated environment (scripts/Audit.lean).
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
status=0
# Strip line comments and block comments, then look for the forbidden words.
files=$(git ls-files '*.lean' | grep -v '^scripts/Audit.lean$')
for f in $files; do
  python3 -I - "$f" <<'PY' || status=1
import re, sys
p = sys.argv[1]
s = open(p, encoding="utf-8").read()
# Remove block comments (nesting-aware), then line comments and strings.
out, depth, i = [], 0, 0
while i < len(s):
    if s.startswith("/-", i): depth += 1; i += 2; continue
    if depth and s.startswith("-/", i): depth -= 1; i += 2; continue
    if not depth: out.append(s[i])
    i += 1
code = "".join(out)
code = re.sub(r'"(\\.|[^"\\])*"', '""', code)
code = re.sub(r"--[^\n]*", "", code)
bad = []
for pat, what in [(r"\bsorry\b", "sorry"), (r"\badmit\b", "admit"), (r"(?<![\w.])axiom\s", "axiom"),
                  (r"@\[\s*extern\b", "@[extern]"), (r"@\[\s*implemented_by\b", "@[implemented_by]"),
                  (r"\bimplemented_by\b", "implemented_by"), (r"\bextern\b", "extern")]:
    for m in re.finditer(pat, code):
        line = code.count("\n", 0, m.start()) + 1
        bad.append(f"{p}:{line}: {what}")
for b in sorted(set(bad)): print("audit:", b, file=sys.stderr)
sys.exit(1 if bad else 0)
PY
done
lake env lean --run scripts/Audit.lean || status=1
[ $status -eq 0 ] && echo "audit: textual check clean"
exit $status
