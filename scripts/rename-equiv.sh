#!/usr/bin/env bash
# Is a change of the trusted definitions a rename? (docs/design/HYGIENE.md,
# *Statement dependencies*; the "…1" rename.) A rename changes every
# statement listing it reaches: the names, the module column, and the
# fingerprint of each constant that refers to a renamed one (names are
# part of the encoding). So the golden diff of a rename cannot be read.
# Instead: list the statements of the tree before the rename, OLD_REV,
# with the rename map MAP applied (scripts/StatementDeps.lean
# `--rename=`), and require exactly this tree's golden files
# (tests/statement-deps/: the same files, byte for byte, and the same
# elisions). Then the statements after the rename mean what they meant
# before, up to the map, and the map is what the reviewer reads.
#
# Run scripts/statement-deps.sh too: it checks that the golden files are
# this tree's.
#
# OLD_REV is built in a private scratch directory (git archive; the
# packages and, to save time, this tree's build are copied there), so
# nothing is written to the checkout. Its theorem lists and elisions are
# its own; the listing is this tree's StatementDeps.lean.
#
# Usage: scripts/rename-equiv.sh OLD_REV MAP
#        scripts/rename-equiv.sh --selftest
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
golden=tests/statement-deps
lister=$root/scripts/StatementDeps.lean

# compare_dirs OUT GOLDEN: OUT (a renamed listing, with elided.renamed)
# against the golden directory GOLDEN (its *.txt and elided.txt).
compare_dirs() {
  local out=$1 g=$2 rc=0 f b
  for f in "$out"/*.txt; do
    b=$(basename "$f")
    if [ ! -f "$g/$b" ]; then echo "FAIL rename-equiv: $b: no golden file (the renamed statement is not tracked)"; rc=1
    elif cmp -s "$f" "$g/$b"; then echo "PASS rename-equiv: $b (renamed, identical)"
    else
      echo "FAIL rename-equiv: $b differs from the renamed listing ('-' renamed before, '+' golden):"
      diff -U0 "$f" "$g/$b" | grep '^[-+][^-+]' | head -20 | sed 's/^/    /'; rc=1
    fi
  done
  for f in "$g"/*.txt; do
    b=$(basename "$f"); [ "$b" = elided.txt ] && continue
    [ -f "$out/$b" ] || { echo "FAIL rename-equiv: golden $b is no renamed statement of the old tree"; rc=1; }
  done
  # The elisions: both files must be there, and every golden row is
  # THEOREM CONSTANT (PR #124's first review: a missing file or a row
  # with more columns was passed over).
  local bad want
  if [ ! -f "$g/elided.txt" ] || [ ! -r "$g/elided.txt" ]; then
    echo "FAIL rename-equiv: no elision file $g/elided.txt"; return 1
  fi
  [ -f "$out/elided.renamed" ] || { echo "FAIL rename-equiv: the renamed listing wrote no elided.renamed"; return 1; }
  bad=$(sed 's/#.*//' "$g/elided.txt" | awk 'NF && NF != 2 {print NR": "$0}' | head -3)
  if [ -n "$bad" ]; then echo "FAIL rename-equiv: malformed row of $g/elided.txt (THEOREM CONSTANT): $bad"; return 1; fi
  want=$(sed 's/#.*//' "$g/elided.txt" | awk 'NF {print $1, $2}' | LC_ALL=C sort)
  if [ "$(cat "$out/elided.renamed")" = "$want" ]; then
    echo "PASS rename-equiv: the elisions (renamed, identical)"
  else echo "FAIL rename-equiv: the elisions differ from the renamed ones:"
    diff <(cat "$out/elided.renamed") <(printf '%s\n' "$want") | head -10 | sed 's/^/    /'; rc=1
  fi
  return $rc
}

if [ "${1-}" = --selftest ]; then
  # Probe modules compiled with `lean -o` in a scratch directory: an "old"
  # library, its rename, and planted changes that are no rename.
  scratch=$(mktemp -d) && [ -d "$scratch" ] || { echo "FAIL rename-equiv selftest: cannot make a scratch directory" >&2; exit 2; }
  trap 'rm -rf "$scratch"' EXIT
  status=0
  mk() { # MODULE SOURCE
    local f=${1//.//}; mkdir -p "$(dirname "$scratch/src/$f")" "$(dirname "$scratch/lib/$f")"
    printf '%s\n' "$2" > "$scratch/src/$f.lean"
    lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH" exec lean --root="$4" -o "$2.olean" "$3"' sh \
      "$scratch/lib" "$scratch/lib/$f" "$scratch/src/$f.lean" "$scratch/src" \
      || { echo "FAIL rename-equiv selftest: the probe $1 did not build"; exit 1; }
  }
  list() { # OUTDIR MODULE ELIDE [--rename=MAP]
    lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH"; export LEAN_PATH; shift; exec lean --run "$@"' sh "$scratch/lib" \
      "$lister" "$1" "$2" "--elide=$3" "${@:4}" probeStmt
  }
  lib() { # SLICE IN CHECK-BODY MESSAGE
    printf '%s\n' "namespace $1" "def check (n : Nat) : Bool := $3" \
      'def kind : Nat → Nat' '  | 0 => 1' '  | n + 1 => n' "end $1" \
      "def $2 (n : Nat) : Prop := $1.check n = true ∧ $1.kind n ≥ 0" \
      "def msg : String := \"$4\"" 'def probeCompile (n : Nat) : Nat := n + 1' \
      "def probeStmt : Prop := ∀ n, $2 n → $2 (probeCompile n) ∧ msg.length > 0"
  }
  mk ProbeOld.A "$(lib Slice1 InSlice1 'n > 0' 'slice1.type: outside the first slice')"
  mk ProbeNew.A "$(lib Slice InSlice 'n > 0' 'slice.type: outside the slice')"
  mk ProbeBody.A "$(lib Slice InSlice 'n > 1' 'slice.type: outside the slice')"
  mk ProbeStr.A "$(lib Slice InSlice 'n > 0' 'slice.typo: outside the slice')"
  printf 'probeStmt probeCompile\n' > "$scratch/elide"
  cat > "$scratch/map" <<'MAP'
# a probe rename
name Slice1 => Slice
name InSlice1 => InSlice
module ProbeOld => ProbeNew
string slice1. => slice.
string outside the first slice => outside the slice
MAP
  # The goldens of each "new" tree, and the old tree renamed.
  for t in New Body Str; do
    mkdir -p "$scratch/g$t"; cp "$scratch/elide" "$scratch/g$t/elided.txt"
    list "$scratch/g$t" "Probe$t.A" "$scratch/elide" >/dev/null || { echo "FAIL rename-equiv selftest: listing Probe$t"; exit 1; }
  done
  for t in Body Str; do sed -i "s/Probe$t\.A/ProbeNew.A/" "$scratch/g$t"/probeStmt.txt; done
  st() { # description, expected (same|differs), REASON (an ERE the output of a refusal must match; '' for same), command...
    local d=$1 want=$2 reason=$3 r out why=; shift 3
    if out=$("$@" 2>&1); then r=same; else r=differs; why=$(grep -m1 -E '^FAIL|statement-deps:' <<<"$out" | sed "s|$scratch|SCRATCH|g"); fi
    if [ $r != "$want" ]; then echo "FAIL rename-equiv selftest: $d (expected $want, got $r)${why:+ [$why]}"; status=1
    elif [ $r = differs ] && ! grep -qE -- "$reason" <<<"$out"; then
      echo "FAIL rename-equiv selftest: $d (refused, but not for its reason /$reason/: ${why:-no reason})"; status=1
    else echo "PASS rename-equiv selftest: $d ($r)${why:+ [$why]}"; fi
  }
  # LISTING: a listing that must succeed (the probe is about what it lists).
  must() { "$@" >/dev/null 2>&1 || { echo "FAIL rename-equiv selftest: the listing $* failed" | sed "s|$scratch|SCRATCH|g"; status=1; }; }
  list "$scratch/o" ProbeOld.A "$scratch/elide" "--rename=$scratch/map" >/dev/null \
    || { echo "FAIL rename-equiv selftest: the renamed listing failed"; exit 1; }
  grep -q '^Slice.kind.match_1 ' "$scratch/o/probeStmt.txt" && grep -q ' ProbeNew.A$' "$scratch/o/probeStmt.txt" \
    || { echo "FAIL rename-equiv selftest: the probe lists no renamed auxiliary constant or module"; status=1; }
  st "a rename (names, auxiliary constants, module, strings) is accepted" same '' compare_dirs "$scratch/o" "$scratch/gNew"
  must list "$scratch/u" ProbeOld.A "$scratch/elide"
  printf 'probeStmt probeCompile\n' > "$scratch/u/elided.renamed"
  st "the old tree, not renamed, against the renamed goldens" differs 'probeStmt.txt differs from the renamed listing' compare_dirs "$scratch/u" "$scratch/gNew"
  st "a planted change of a definition body is refused" differs 'probeStmt.txt differs from the renamed listing' compare_dirs "$scratch/o" "$scratch/gBody"
  st "a string the map does not rename is refused" differs 'probeStmt.txt differs from the renamed listing' compare_dirs "$scratch/o" "$scratch/gStr"
  # The map is part of what is compared: a map missing a rule, or with a
  # wrong one, is refused.
  grep -v '^string outside' "$scratch/map" > "$scratch/map2"
  must list "$scratch/o2" ProbeOld.A "$scratch/elide" "--rename=$scratch/map2"
  st "a map missing a rule is refused" differs 'probeStmt.txt differs from the renamed listing' compare_dirs "$scratch/o2" "$scratch/gNew"
  # A map that merges two constants is no rename: the listing fails.
  { cat "$scratch/map"; echo 'name probeCompile => msg'; } > "$scratch/map3"
  st "a map merging two constants is refused" differs 'gives two listed constants the name msg' list "$scratch/o3" ProbeOld.A "$scratch/elide" "--rename=$scratch/map3"
  # Malformed maps.
  for bad in 'name Slice1' 'name Slice1 => Slice1' 'name A B => C' 'frob X => Y' $'name A => B\nname A => C' \
      'name . => bogus' 'name A => .' 'module . => X' 'name A..B => C'; do
    printf '%s\n' "$bad" > "$scratch/map4"
    st "the malformed map '${bad//$'\n'/; }' is refused" differs 'malformed line|two name rules|is not a name' list "$scratch/o4" ProbeOld.A "$scratch/elide" "--rename=$scratch/map4"
  done
  # The elisions are compared too.
  mkdir -p "$scratch/gEl"; cp "$scratch/gNew"/*.txt "$scratch/gEl/"; printf 'probeStmt msg\n' > "$scratch/gEl/elided.txt"
  st "changed elisions are refused" differs 'the elisions differ' compare_dirs "$scratch/o" "$scratch/gEl"
  # A missing or malformed golden elision file (PR #124's first review).
  mkdir -p "$scratch/gNoEl"; cp "$scratch/gNew/probeStmt.txt" "$scratch/gNoEl/"
  st "a golden directory without elided.txt is refused" differs 'no elision file' compare_dirs "$scratch/o" "$scratch/gNoEl"
  mkdir -p "$scratch/gEl3"; cp "$scratch/gNew"/*.txt "$scratch/gEl3/"; printf 'probeStmt probeCompile extra\n' > "$scratch/gEl3/elided.txt"
  st "an elision row with a third column is refused" differs 'malformed row' compare_dirs "$scratch/o" "$scratch/gEl3"
  # A golden file without a renamed counterpart, and the reverse.
  mkdir -p "$scratch/gX"; cp "$scratch/gNew"/*.txt "$scratch/gX/"; cp "$scratch/gNew/probeStmt.txt" "$scratch/gX/probeOther.txt"
  st "a golden file that is no renamed statement is refused" differs 'golden probeOther.txt is no renamed statement' compare_dirs "$scratch/o" "$scratch/gX"
  mkdir -p "$scratch/gY"; cp "$scratch/gNew/elided.txt" "$scratch/gY/"
  st "a renamed statement without its golden file is refused" differs 'probeStmt.txt: no golden file' compare_dirs "$scratch/o" "$scratch/gY"
  # Injective across the listings (PR #124's first review): two
  # independent statements, or the constants of two independent listings,
  # that the map sends to one name.
  mk ProbeTwo.A "$(printf '%s\n' 'def helperA (n : Nat) : Nat := n' 'def helperB (b : Bool) : Bool := b' \
    'def rootA : Prop := ∀ n, helperA n = n' 'def rootB : Prop := ∀ b, helperB b = b')"
  : > "$scratch/elide0"
  two() { # OUTDIR MAP
    lake env sh -c 'LEAN_PATH="$1:$LEAN_PATH"; export LEAN_PATH; shift; exec lean --run "$@"' sh "$scratch/lib" \
      "$lister" "$1" ProbeTwo.A "--elide=$scratch/elide0" "--rename=$2" rootA rootB
  }
  printf 'name rootA => root\nname rootB => root\n' > "$scratch/mapT"
  st "two statements renamed to one name are refused" differs 'gives root[AB] and root[AB] the same name root' two "$scratch/t1" "$scratch/mapT"
  [ -e "$scratch/t1/root.txt" ] && { echo "FAIL rename-equiv selftest: a refused listing wrote a file"; status=1; }
  printf 'name helperA => helper\nname helperB => helper\n' > "$scratch/mapH"
  st "constants of two listings renamed to one name are refused" differs 'gives helper[AB] and helper[AB] the same name helper' two "$scratch/t2" "$scratch/mapH"
  printf 'name helperA => helperC\n' > "$scratch/mapOk"
  st "the same probe with an injective map is accepted" same '' two "$scratch/t3" "$scratch/mapOk"
  exit $status
fi

[ $# -eq 2 ] || { echo "usage: scripts/rename-equiv.sh OLD_REV MAP | --selftest" >&2; exit 2; }
old_rev=$1; map=$(cd "$(dirname "$2")" && pwd)/$(basename "$2")
[ -r "$map" ] || { echo "rename-equiv: cannot read $2" >&2; exit 2; }
git rev-parse --verify -q "$old_rev^{commit}" >/dev/null || { echo "rename-equiv: $old_rev is no commit" >&2; exit 2; }
scratch=$(mktemp -d) && [ -d "$scratch" ] || { echo "rename-equiv: cannot make a scratch directory" >&2; exit 2; }
trap 'rm -rf "$scratch"' EXIT
old=$scratch/old; mkdir -p "$old"
git archive "$old_rev" | tar -x -C "$old" || { echo "rename-equiv: cannot extract $old_rev" >&2; exit 2; }
# The packages: the old tree's manifest must pin what this tree has.
cmp -s lake-manifest.json "$old/lake-manifest.json" \
  || { echo "rename-equiv: $old_rev pins other packages (lake-manifest.json differs); a rename changes no dependency" >&2; exit 2; }
mkdir -p "$old/.lake"
cp -a .lake/packages "$old/.lake/" || { echo "rename-equiv: cannot copy the packages" >&2; exit 2; }
# This tree's build, so that what the rename did not touch is not rebuilt
# (lake decides by content hashes; a stale artifact is rebuilt).
[ -d .lake/build ] && { cp -a .lake/build "$old/.lake/" || { echo "rename-equiv: cannot copy the build" >&2; exit 2; }; }
(
  cd "$old" || exit 2
  . scripts/main-theorems.sh
  th_names=("${mt_names[@]}"); th_mods=("${mt_mods[@]}")
  mt_list=scripts/main-statements.txt; . scripts/main-theorems.sh
  for m in "${th_mods[@]}"; do case " ${mt_mods[*]} " in *" $m "*) ;; *) mt_mods+=("$m") ;; esac; done
  mt_names=("${th_names[@]}" "${mt_names[@]}")
  lake build "${mt_mods[@]}" >"$scratch/build.log" 2>&1 \
    || { echo "rename-equiv: $old_rev's main theorems do not build:" >&2; tail -20 "$scratch/build.log" >&2; exit 2; }
  modules=$(IFS=,; echo "${mt_mods[*]}")
  lake env lean --run "$lister" "$scratch/out" "$modules" --elide=tests/statement-deps/elided.txt \
    "--rename=$map" "${mt_names[@]}" || { echo "rename-equiv: the renamed listing of $old_rev failed" >&2; exit 2; }
) || exit $?
if compare_dirs "$scratch/out" "$golden"; then
  echo "rename-equiv: this tree's statements are $old_rev's, renamed by $2"
else
  echo "rename-equiv: this tree's statements are NOT $old_rev's renamed by $2: the change is more than the map (review it as a change of the trusted base)"
  exit 1
fi
