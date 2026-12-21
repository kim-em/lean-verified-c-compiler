#!/usr/bin/env bash
# The specification library `VerifiedCCSpec` imports nothing from the
# compiler, the proofs, the driver or the tests (PLAN.md, *Components*;
# docs/TRUST.md). Two checks, on the elaborated environment
# (scripts/SpecImports.lean):
#  1. ownership: every module of the import closure of the library's
#     modules is the specification's (root VerifiedCCSpec, in this
#     repository's build) or a declared dependency's (a package of
#     lake-manifest.json, or the toolchain): an allowlist, transitive;
#  2. the root VerifiedCCSpec.lean imports, in its import closure, every
#     module of VerifiedCCSpec/ (so that building the library builds all
#     of the specification);
#  3. the compiler's libraries (VerifiedCC, Driver, Main, and lean-cc's
#     root Driver.Main) import only the specification, themselves and
#     the declared dependencies: in particular not the tracker's sample
#     theorems (TrackerTheorems, docs/TRACKER.md, *Theorems*), which are
#     proofs about programs, not part of the compiler.
# (A textual scan of the import lines, which did not see comments, was
# dropped in PR #96's second review: the closure decides.)
# Then self-test, in a private scratch directory (nothing is written to
# the checkout), that check 1 fails on a bad import, direct or transitive,
# on a module of an unknown local root and on an undeclared owner, and
# check 2 on a module the root does not import, each for its reason.
# Run by scripts/audit.sh and tests/run.sh.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"

# The module of every .lean file under VerifiedCCSpec/ (tracked or not,
# so a new file is checked before it is added).
spec_files() { find VerifiedCCSpec -name '*.lean' -type f | LC_ALL=C sort; }
mod_of() { local m=${1%.lean}; echo "${m//\//.}"; }

# The declared dependencies: the package directories of lake-manifest.json.
dep_args=()
pkgs=$(python3 -I -c 'import json
for p in json.load(open("lake-manifest.json"))["packages"]: print(p["name"].strip("\u00ab\u00bb"))') \
  || { echo "spec-imports: cannot read lake-manifest.json" >&2; exit 2; }
while read -r pkg; do
  [ -n "$pkg" ] || continue
  [ -d ".lake/packages/$pkg" ] || { echo "spec-imports: the package $pkg of lake-manifest.json is not in .lake/packages" >&2; exit 2; }
  dep_args+=("--dep=.lake/packages/$pkg")
done <<<"$pkgs"
[ "${#dep_args[@]}" -gt 0 ] || { echo "spec-imports: lake-manifest.json lists no package" >&2; exit 2; }
own_arg="--own=.lake/build/lib/lean:VerifiedCCSpec"
status=0
# find's status checked (a process substitution's is lost): a directory
# it cannot read is a refusal, not a shorter list.
list=$(spec_files) || { echo "spec-imports: cannot list VerifiedCCSpec/" >&2; exit 2; }
[ -n "$list" ] || { echo "spec-imports: no file under VerifiedCCSpec/" >&2; exit 2; }
mapfile -t files <<< "$list"
mods=(VerifiedCCSpec)
for f in "${files[@]}"; do mods+=("$(mod_of "$f")"); done
LAKE_RESTORE_ARTIFACTS=true lake build "${mods[@]}" >/dev/null 2>&1 || { echo "spec-imports: the specification does not build" >&2; exit 2; }
lake env lean --run scripts/SpecImports.lean "${dep_args[@]}" "$own_arg" --root=VerifiedCCSpec "${mods[@]}" || status=1
compiler_own="--own=.lake/build/lib/lean:VerifiedCCSpec,VerifiedCC,Driver,Main"
LAKE_RESTORE_ARTIFACTS=true lake build VerifiedCC Driver Main Driver.Main >/dev/null 2>&1 || { echo "spec-imports: the compiler does not build" >&2; exit 2; }
lake env lean --run scripts/SpecImports.lean "${dep_args[@]}" "$compiler_own" "--what=the compiler" VerifiedCC Driver Main Driver.Main || status=1

# Self-test, in a private scratch directory: the probes are compiled there
# with `lean -o` (no lake target, nothing written to the checkout's
# sources or build). Probe modules of root SpecProbe are the
# specification's for the probe run (a second --own); NewRoot is a local
# root no one declared.
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/src/SpecProbe" "$scratch/src/NewRoot" "$scratch/lib"
printf 'import VerifiedCC.IR.Types\n' > "$scratch/src/SpecProbe/Direct.lean"
printf 'import SpecProbe.Direct\n' > "$scratch/src/SpecProbe/Trans.lean"
printf 'import VerifiedCCSpec.C.Mem\n' > "$scratch/src/SpecProbe/Ok.lean"
printf 'def newRootThing : Nat := 0\n' > "$scratch/src/NewRoot/Thing.lean"
printf 'import TrackerTheorems.Text\n' > "$scratch/src/SpecProbe/Thm.lean"
printf 'import NewRoot.Thing\nimport VerifiedCCSpec.C.Mem\n' > "$scratch/src/SpecProbe/Unknown.lean"
LAKE_RESTORE_ARTIFACTS=true lake build VerifiedCC.IR.Types VerifiedCCSpec.C.Mem TrackerTheorems.Text >/dev/null 2>&1 || { echo "FAIL spec-imports selftest: the probes' imports do not build"; exit 1; }
probe_build() { # MODULE: compile scratch/src/MODULE.lean into scratch/lib
  local f=${1//.//}
  mkdir -p "$(dirname "$scratch/lib/$f")"
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" exec lean --root="$4" -o "$2.olean" -i "$2.ilean" "$3"' sh \
    "$scratch/lib" "$scratch/lib/$f" "$scratch/src/$f.lean" "$scratch/src"
}
for m in NewRoot.Thing SpecProbe.Direct SpecProbe.Trans SpecProbe.Ok SpecProbe.Unknown SpecProbe.Thm; do
  probe_build $m >/dev/null 2>&1 || { echo "FAIL spec-imports selftest: the probe $m did not build"; exit 1; }
done
probe_check() { # MODULE...: check 3 on probe modules, root SpecProbe owned
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH"; export LEAN_PATH; shift; exec lean --run "$@"' sh "$scratch/lib" \
    scripts/SpecImports.lean "${dep_args[@]}" "$own_arg" "--own=$scratch/lib:SpecProbe" "$@"
}
selftest() { # description, expected (accept|reject), reason (regex, for a refusal), command...
  local d=$1 want=$2 pat=$3 r out why=; shift 3
  if out=$("$@" 2>&1); then r=accept; else r=reject; why=$(grep -m1 'FAIL' <<<"$out" | sed "s|$scratch|SCRATCH|g"); fi
  if [ $r = "$want" ] && { [ $r = accept ] || grep -qE -- "$pat" <<<"$why"; }; then
    echo "PASS spec-imports selftest: $d${why:+ [$why]}"
  else echo "FAIL spec-imports selftest: $d (got $r, want $want${pat:+ for '$pat'})${why:+ [$why]}"; status=1; fi
}
selftest "the ownership check refuses a direct import of a compiler module" reject \
  'contains VerifiedCC.IR.Types, which is not the specification' probe_check SpecProbe.Direct
selftest "the ownership check refuses a transitive import of a compiler module" reject \
  'contains VerifiedCC.IR.Types, which is not the specification' probe_check SpecProbe.Trans
selftest "the ownership check refuses a module of an unknown local root" reject \
  'contains NewRoot.Thing, which is not the specification' probe_check SpecProbe.Unknown
selftest "the ownership check accepts an import of the specification" accept '' probe_check SpecProbe.Ok
selftest "the ownership check refuses a module whose owner is undeclared" reject 'SpecProbe.Ok .*from no declared dependency' \
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH"; export LEAN_PATH; shift; exec lean --run "$@"' sh "$scratch/lib" \
    scripts/SpecImports.lean "${dep_args[@]}" "$own_arg" SpecProbe.Ok
selftest "the compiler's ownership check refuses an import of the sample theorems" reject \
  "the compiler's import closure contains TrackerTheorems.Text, which is not the compiler's" \
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH"; export LEAN_PATH; shift; exec lean --run "$@"' sh "$scratch/lib" \
    scripts/SpecImports.lean "${dep_args[@]}" "$compiler_own" "--what=the compiler" "--own=$scratch/lib:SpecProbe" SpecProbe.Thm
selftest "the root check refuses a module the root does not import" reject 'VerifiedCCSpec does not import SpecProbe.Ok' \
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH"; export LEAN_PATH; shift; exec lean --run "$@"' sh "$scratch/lib" \
    scripts/SpecImports.lean "${dep_args[@]}" "$own_arg" "--own=$scratch/lib:SpecProbe" --root=VerifiedCCSpec SpecProbe.Ok
[ $status -eq 0 ] && echo "spec-imports: clean"
exit $status
