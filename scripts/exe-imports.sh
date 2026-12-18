#!/usr/bin/env bash
# The executable lean-cc links no test module and not the umbrella module
# VerifiedCC (scripts/ExeImports.lean): Lean runs the initialisers of its
# whole import closure at every start, so a test module's closed values
# are computed by every lean-cc invocation (#167's complex tests cost 1.8 s a
# start through Driver.Main's `import VerifiedCC`). The root module is the
# one lakefile.toml gives the executable lean-cc. A test module is one
# whose name has a component containing Tests, Example or Fixture, or a
# witness module (ExeImports.lean lists them); one named otherwise is not
# recognised. Then self-test (the probes' sources and compiled files in a
# private scratch directory; the modules they import are built as usual,
# under .lake/build) that the check fails on a test module imported
# transitively, on each witness module, on a regression-example module, on
# a compiled-run fixture and on the umbrella, each for its reason (a
# refusal is exit status 1), and passes a closure without them.
# Run by scripts/audit.sh.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
python3 -I -c 'import tomllib' 2>/dev/null || { echo "exe-imports: python3 has no tomllib (Python 3.11 or later is needed to read lakefile.toml; docs/TOOLCHAIN.md)" >&2; exit 2; }
exe_root=$(python3 -I -c 'import tomllib
exes = [e for e in tomllib.load(open("lakefile.toml", "rb")).get("lean_exe", []) if e.get("name") == "lean-cc"]
if len(exes) != 1 or "root" not in exes[0]: raise SystemExit(1)
print(exes[0]["root"])') || { echo "exe-imports: lakefile.toml has no one lean_exe lean-cc with a root" >&2; exit 2; }
status=0
LAKE_RESTORE_ARTIFACTS=true lake build "$exe_root" >/dev/null 2>&1 || { echo "exe-imports: $exe_root does not build" >&2; exit 2; }
lake env lean --run scripts/ExeImports.lean "$exe_root" || status=1

# Self-test: probe modules compiled in the scratch directory with `lean -o`.
scratch=$(mktemp -d) && [ -n "$scratch" ] && [ -d "$scratch" ] || { echo "FAIL exe-imports selftest: cannot make a scratch directory"; exit 1; }
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/src/ExeProbe" "$scratch/lib/ExeProbe"
printf 'import Driver.UnitRecord\n' > "$scratch/src/ExeProbe/Ok.lean"
printf 'import VerifiedCC.C.SemTestsInts\n' > "$scratch/src/ExeProbe/Mid.lean"
printf 'import Driver.UnitRecord\nimport ExeProbe.Mid\n' > "$scratch/src/ExeProbe/Trans.lean"
printf 'import VerifiedCC\n' > "$scratch/src/ExeProbe/Umbrella.lean"
printf 'import VerifiedCC.Spike.WitnessProbes\n' > "$scratch/src/ExeProbe/Witness.lean"
printf 'import Driver.UnitRecord\nimport VerifiedCC.Spike.FlatExamples\n' > "$scratch/src/ExeProbe/Ex.lean"
printf 'import VerifiedCC.Spike.CodegenProof.NanFixture\n' > "$scratch/src/ExeProbe/Fix.lean"
printf 'import VerifiedCC.Spike.WitnessCheck\n' > "$scratch/src/ExeProbe/WCheck.lean"
LAKE_RESTORE_ARTIFACTS=true lake build Driver.UnitRecord VerifiedCC.C.SemTestsInts VerifiedCC.Spike.WitnessProbes VerifiedCC.Spike.FlatExamples VerifiedCC.Spike.CodegenProof.NanFixture VerifiedCC.Spike.WitnessCheck VerifiedCC >/dev/null 2>&1 \
  || { echo "FAIL exe-imports selftest: the probes' imports do not build"; exit 1; }
for m in Ok Mid Trans Umbrella Witness Ex Fix WCheck; do
  lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" exec lean --root="$4" -o "$2.olean" -i "$2.ilean" "$3"' sh \
    "$scratch/lib" "$scratch/lib/ExeProbe/$m" "$scratch/src/ExeProbe/$m.lean" "$scratch/src" >/dev/null 2>&1 \
    || { echo "FAIL exe-imports selftest: the probe ExeProbe.$m did not build"; exit 1; }
done
selftest() { # description, expected (accept|reject), reason (regex, for a refusal), module
  local d=$1 want=$2 pat=$3 r out why=
  if out=$(lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH"; export LEAN_PATH; shift; exec lean --run "$@"' sh "$scratch/lib" \
      scripts/ExeImports.lean "$4" 2>&1); then r=accept
  elif [ $? = 1 ]; then r=reject; why=$(grep -m1 -E -- "FAIL.*$pat" <<<"$out" || grep -m1 FAIL <<<"$out")
  else r=error; why=$(tail -1 <<<"$out"); fi
  if [ $r = "$want" ] && { [ $r = accept ] || grep -qE -- "$pat" <<<"$why"; }; then
    echo "PASS exe-imports selftest: $d${why:+ [$why]}"
  else echo "FAIL exe-imports selftest: $d (got $r, want $want${pat:+ for '$pat'})${why:+ [$why]}"; status=1; fi
}
selftest "a closure without test modules passes" accept "" ExeProbe.Ok
selftest "a test module imported through another module is refused" reject "contains VerifiedCC\\.C\\.SemTestsInts: a test module" ExeProbe.Trans
selftest "a witness test module, whose name has no Tests, is refused" reject "contains VerifiedCC\\.Spike\\.WitnessProbes: a test module \\(the witness" ExeProbe.Witness
selftest "a regression-example module imported directly is refused" reject "contains VerifiedCC\\.Spike\\.FlatExamples: a test module" ExeProbe.Ex
selftest "a regression-example module imported through another is refused" reject "contains VerifiedCC\\.Spike\\.Examples: a test module" ExeProbe.Ex
selftest "a compiled-run fixture module is refused for its own name" reject "contains VerifiedCC\\.Spike\\.CodegenProof\\.NanFixture: a test module" ExeProbe.Fix
selftest "the witness verdict module is refused for its own name" reject "contains VerifiedCC\\.Spike\\.WitnessCheck: a test module \\(the witness" ExeProbe.WCheck
selftest "the umbrella VerifiedCC is refused" reject "contains VerifiedCC: the umbrella module" ExeProbe.Umbrella
exit $status
