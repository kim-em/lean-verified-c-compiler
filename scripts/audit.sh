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
# that Driver/Pins.lean names the toolchain and the manifest's
# revisions (scripts/check-pins.sh); and that no tracked .lean file
# outside an allowlist of whole files (those that define, establish, keep
# and bridge the lowering's no-volatile-byte invariant) names that
# invariant, by a textual token check (scripts/check-novol-sites.sh: no
# NoVolMem*, noVolMem_*, novol_init_of or .novol token but
# SettingAt.novol, in code). The file list is read NUL-delimited, and each
# producer's exit status (git ls-files, awk) is checked.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd) && cd "$root" || { echo "audit: cannot enter the repository" >&2; exit 2; }
lists=$(mktemp -d) && [ -n "$lists" ] && [ -d "$lists" ] || { echo "audit: cannot make a scratch directory" >&2; exit 2; }
trap 'rm -rf "$lists"' EXIT
git ls-files -z -- '*.lean' > "$lists/files" || { echo "audit: cannot list files" >&2; exit 2; }
mapfile -d '' -t files < "$lists/files" || { echo "audit: cannot read the file list" >&2; exit 2; }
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
awk '/^\[\[/ { e = ($0 == "[[lean_exe]]") } e && $1 == "root" { gsub(/"/, "", $3); print $3 }' lakefile.toml > "$lists/exes" \
  || { echo "audit: cannot read the executables of lakefile.toml" >&2; exit 2; }
mapfile -t exes < "$lists/exes" || { echo "audit: cannot read the executables' list" >&2; exit 2; }
[ "${#exes[@]}" -gt 0 ] || { echo "audit: lakefile.toml has no lean_exe root" >&2; exit 2; }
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
# Outside its allowlist of files, no token names the no-volatile-byte
# invariant (with its self-test, run first).
scripts/check-novol-sites.sh || status=1
[ $status -eq 0 ] && echo "audit: textual check clean"
exit $status
