#!/usr/bin/env bash
# Audit for forbidden constructs: `sorry`, `axiom`, `@[extern]`,
# `@[implemented_by]` (PLAN.md, *Proofs*). Two checks:
#  1. textual, over every tracked .lean file (scripts/audit_source.py);
#  2. semantic, over the elaborated environment of every tracked module
#     (scripts/Audit.lean): no axioms declared, transitive axioms only the
#     standard three, no extern or implemented_by;
# that the specification imports nothing from the compiler
# (scripts/spec-imports.sh); that the proof tools VerifiedCCLogic import
# only the specification and nothing trusted imports them
# (scripts/logic-imports.sh); that the executable lean-cc imports no
# test module and not the umbrella VerifiedCC (scripts/exe-imports.sh);
# and that Driver/Pins.lean names the toolchain and the manifest's
# revisions (scripts/check-pins.sh).
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
mapfile -t files < <(git ls-files '*.lean') || { echo "audit: cannot list files" >&2; exit 2; }
[ "${#files[@]}" -gt 0 ] || { echo "audit: no Lean files found" >&2; exit 2; }
status=0
python3 -I scripts/audit_source.py "${files[@]}" || status=1
# Module names of every tracked library module (not the audit scripts,
# nor the scripts tests/driver/*.sh run with `lean --run`, which are not
# modules of any library; the textual check above covers both).
# The roots of the other executables (lakefile.toml's lean_exe entries
# besides lean-cc's Driver.Main) each define their own top-level `main`,
# which one environment cannot hold twice, so each is audited in an
# environment of its own.
mapfile -t exes < <(awk '/^\[\[/ { e = ($0 == "[[lean_exe]]") } e && $1 == "root" { gsub(/"/, "", $3); print $3 }' lakefile.toml) \
  || { echo "audit: cannot read the executables of lakefile.toml" >&2; exit 2; }
mods=(); solo=()
for f in "${files[@]}"; do
  case "$f" in
    scripts/* | tests/driver/*) continue ;;
    tests/lean/*) m=${f#tests/lean/}; m=${m%.lean}; m=${m//\//.} ;;
    *) m=${f%.lean}; m=${m//\//.} ;;
  esac
  own=0
  for x in "${exes[@]}"; do [ "$x" = "$m" ] && [ "$m" != Driver.Main ] && own=1; done
  if [ $own = 1 ]; then solo+=("$m"); else mods+=("$m"); fi
done
# A tracked module whose imports reach a generated program module
# (TrackerTheorems/Generated/, git-ignored, written by
# scripts/tracker/theorem-ast.py --replay where its fetched inputs are) that
# is absent here cannot be built here: it is left out of the semantic audit
# (the textual check above still covers it) and audited on the replay host,
# where the theorems area of tests/run.sh audits the replayed rows.
mapfile -t needgen < <(python3 -I - "${mods[@]}" <<'PY'
import os, re, sys
imports = {}
def deps(m):
    if m not in imports:
        p = m.replace(".", "/") + ".lean"
        try:
            with open(p, encoding="utf-8") as f:
                imports[m] = re.findall(r"^import\s+(\S+)", f.read(), re.M)
        except OSError:
            imports[m] = []
    return imports[m]
memo = {}
def needs(m, seen=()):
    if m in memo:
        return memo[m]
    if m.startswith("TrackerTheorems.Generated.") and not os.path.isfile(m.replace(".", "/") + ".lean"):
        memo[m] = True
        return True
    memo[m] = False
    memo[m] = any(needs(d) for d in deps(m) if d.split(".")[0] in ("TrackerTheorems", "TrackerTheoremsGen"))
    return memo[m]
for m in sys.argv[1:]:
    if needs(m):
        print(m)
PY
) || { echo "audit: cannot read the modules' imports" >&2; exit 2; }
if [ "${#needgen[@]}" -gt 0 ]; then
  echo "audit: not built here, their generated program modules absent (audited on the replay host): ${needgen[*]}"
  keep=(); for m in "${mods[@]}"; do skip=0; for g in "${needgen[@]}"; do [ "$m" = "$g" ] && skip=1; done
    [ $skip = 0 ] && keep+=("$m"); done; mods=("${keep[@]}")
fi
LAKE_RESTORE_ARTIFACTS=true lake build "${mods[@]}" "${solo[@]}" >/dev/null 2>&1 || { echo "audit: not every module builds" >&2; exit 2; }
lake env lean --run scripts/Audit.lean "${mods[@]}" || status=1
for m in "${solo[@]}"; do lake env lean --run scripts/Audit.lean "$m" || status=1; done
# The specification imports nothing from the compiler (with its self-test).
scripts/spec-imports.sh || status=1
# The proof tools are imported by nothing trusted (with its self-test).
scripts/logic-imports.sh || status=1
# lean-cc links no test module (with its self-test).
scripts/exe-imports.sh || status=1
# The pins the AST records carry are the manifest's (Driver/Pins.lean).
scripts/check-pins.sh || status=1
[ $status -eq 0 ] && echo "audit: textual check clean"
exit $status
