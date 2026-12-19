#!/usr/bin/env bash
# The proof tools `VerifiedCCLogic` (#241) are not trusted: they import
# only the specification (and the declared dependencies), and nothing
# trusted imports them (docs/TRUST.md). Two checks, on the compiled
# modules' import closures:
#  1. ownership (scripts/SpecImports.lean, as scripts/spec-imports.sh
#     uses it): every module of the import closure of the library's
#     modules is the library's or the specification's (roots
#     VerifiedCCLogic and VerifiedCCSpec, in this repository's build) or
#     a declared dependency's, and the root VerifiedCCLogic.lean imports
#     every module of VerifiedCCLogic/;
#  2. (scripts/LogicImports.lean) the import closure of every module of
#     the libraries VerifiedCCSpec, VerifiedCC, Main and Driver (the
#     executable lean-cc's root among them) contains no module of root
#     VerifiedCCLogic, read from the .olean headers, so that roots whose
#     declarations clash (two executables' `main`) are checked together.
# Then self-test, in a private scratch directory (nothing is written to
# the checkout), that check 1 refuses an import of a compiler module and
# check 2 an import of the library, direct or transitive, and that both
# accept a clean closure (check 2 also two roots defining `main`).
# Run by scripts/audit.sh and tests/run.sh.
set -uo pipefail
root=$(CDPATH='' cd -- "$(dirname -- "$0")/.." && pwd) || { echo "logic-imports: cannot find the checkout" >&2; exit 2; }
cd "$root" || { echo "logic-imports: cannot enter $root" >&2; exit 2; }

# The module of every .lean file under the directory $1 (tracked or not,
# so a new file is checked before it is added), and its root module.
# The probes other checks write into VerifiedCC/ for a moment, and
# remove (statement-deps.sh, audit-selftest.sh, kernel-check.sh), are not
# listed.
probes=(VerifiedCC/StatementDepsProbe.lean VerifiedCC/AuditProbe.lean VerifiedCC/AuditProbeDep.lean
  VerifiedCC/KernelProbe.lean)
mods_of() {
  echo "$1"
  find "$1" -name '*.lean' -type f | LC_ALL=C sort | { grep -vxF "${probes[@]/#/-e}"; [ $? -le 1 ]; } \
    | sed -e 's/\.lean$//' -e 's|/|.|g'
}

dep_args=()
pkgs=$(python3 -I -c 'import json
for p in json.load(open("lake-manifest.json"))["packages"]: print(p["name"].strip("«»"))') \
  || { echo "logic-imports: cannot read lake-manifest.json" >&2; exit 2; }
while read -r pkg; do
  [ -n "$pkg" ] || continue
  [ -d ".lake/packages/$pkg" ] || { echo "logic-imports: the package $pkg of lake-manifest.json is not in .lake/packages" >&2; exit 2; }
  dep_args+=("--dep=.lake/packages/$pkg")
done <<<"$pkgs"
[ "${#dep_args[@]}" -gt 0 ] || { echo "logic-imports: lake-manifest.json lists no package" >&2; exit 2; }
own_arg="--own=.lake/build/lib/lean:VerifiedCCLogic,VerifiedCCSpec"
label=(--name=logic-imports "--what=the proof tools VerifiedCCLogic")
status=0

# Each list is read into a variable first, so that a failing `find` stops
# the check (a process substitution would lose its status).
list=$(mods_of VerifiedCCLogic) || { echo "logic-imports: cannot list VerifiedCCLogic/" >&2; exit 2; }
mapfile -t logic <<<"$list"
[ "${#logic[@]}" -gt 1 ] || { echo "logic-imports: no file under VerifiedCCLogic/" >&2; exit 2; }
trusted=()
for d in VerifiedCCSpec VerifiedCC Main Driver; do
  [ -f "$d.lean" ] || { echo "logic-imports: no root module $d.lean" >&2; exit 2; }
  list=$(mods_of "$d") || { echo "logic-imports: cannot list $d/" >&2; exit 2; }
  mapfile -t ms <<<"$list"; trusted+=("${ms[@]}")
done
LAKE_RESTORE_ARTIFACTS=true lake build "${logic[@]}" "${trusted[@]}" >/dev/null 2>&1 \
  || { echo "logic-imports: the modules do not build" >&2; exit 2; }
lake env lean --run scripts/SpecImports.lean "${dep_args[@]}" "$own_arg" "${label[@]}" --root=VerifiedCCLogic "${logic[@]}" || status=1
lake env lean --run scripts/LogicImports.lean "${trusted[@]}" || status=1

# Self-test: probe modules of root LogicProbe, compiled in the scratch
# directory with `lean -o`.
scratch=$(mktemp -d) && [ -n "$scratch" ] && [ -d "$scratch" ] || { echo "FAIL logic-imports selftest: cannot make a scratch directory"; exit 1; }
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/src/LogicProbe" "$scratch/lib/LogicProbe"
printf 'import VerifiedCCSpec.C.Mem\n' > "$scratch/src/LogicProbe/Ok.lean"
printf 'import VerifiedCCLogic.Exec\n' > "$scratch/src/LogicProbe/Direct.lean"
printf 'import LogicProbe.Direct\n' > "$scratch/src/LogicProbe/Trans.lean"
printf 'import VerifiedCC.IR.Types\n' > "$scratch/src/LogicProbe/Compiler.lean"
# Two roots each defining `main` (executables): clean, though their
# declarations cannot be in one environment.
printf 'def main : IO Unit := pure ()\n' > "$scratch/src/LogicProbe/Main1.lean"
printf 'def main : IO Unit := pure ()\n' > "$scratch/src/LogicProbe/Main2.lean"
LAKE_RESTORE_ARTIFACTS=true lake build VerifiedCCSpec.C.Mem VerifiedCCLogic.Exec VerifiedCC.IR.Types >/dev/null 2>&1 \
  || { echo "FAIL logic-imports selftest: the probes' imports do not build"; exit 1; }
for m in Ok Direct Trans Compiler Main1 Main2; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" exec lean --root="$4" -o "$2.olean" -i "$2.ilean" "$3"' sh \
    "$scratch/lib" "$scratch/lib/LogicProbe/$m" "$scratch/src/LogicProbe/$m.lean" "$scratch/src" >/dev/null 2>&1 \
    || { echo "FAIL logic-imports selftest: the probe LogicProbe.$m did not build"; exit 1; }
done
run_probe() { # SCRIPT ARGS...: run a check with the probes on the search path
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH"; export LEAN_PATH; shift; exec lean --run "$@"' sh "$scratch/lib" "$@"
}
own_check() { run_probe scripts/SpecImports.lean "${dep_args[@]}" "$own_arg" "--own=$scratch/lib:LogicProbe" "${label[@]}" "$@"; }
use_check() { run_probe scripts/LogicImports.lean "$@"; }
selftest() { # description, expected (accept|reject), reason (regex, for a refusal), command...
  local d=$1 want=$2 pat=$3 r out why=; shift 3
  if out=$("$@" 2>&1); then r=accept
  elif [ $? = 1 ]; then r=reject
  else r=error; fi
  # The reason is looked for in every failure line (their order follows
  # the import graph); one line is shown.
  local fails; fails=$(grep 'FAIL' <<<"$out" | sed "s|$scratch|SCRATCH|g")
  case $r in
    reject) why=$(grep -m1 -E -- "${pat:-FAIL}" <<<"$fails" || head -1 <<<"$fails") ;;
    error) why=$(tail -1 <<<"$out") ;;
  esac
  if [ $r = "$want" ] && { [ $r = accept ] || grep -qE -- "$pat" <<<"$fails"; }; then
    echo "PASS logic-imports selftest: $d${why:+ [$why]}"
  else echo "FAIL logic-imports selftest: $d (got $r, want $want${pat:+ for '$pat'})${why:+ [$why]}"; status=1; fi
}
selftest "the ownership check accepts an import of the specification" accept '' own_check LogicProbe.Ok
selftest "the ownership check accepts an import of the library" accept '' own_check LogicProbe.Direct
selftest "the ownership check refuses an import of a compiler module" reject \
  'contains VerifiedCC.IR.Types, which is not the proof tools' own_check LogicProbe.Compiler
selftest "the use check accepts a closure without the library" accept '' use_check LogicProbe.Ok LogicProbe.Compiler
selftest "the use check accepts two executables' roots, each defining main" accept '' \
  use_check LogicProbe.Main1 LogicProbe.Main2
selftest "the use check refuses a direct import of the library" reject 'contains VerifiedCCLogic.Exec' use_check LogicProbe.Direct
selftest "the use check refuses a transitive import of the library" reject 'contains VerifiedCCLogic.Exec' use_check LogicProbe.Trans
selftest "the use check refuses an import of the library from the second root" reject 'contains VerifiedCCLogic.Exec' \
  use_check LogicProbe.Ok LogicProbe.Trans
[ $status -eq 0 ] && echo "logic-imports: clean"
exit $status
