#!/usr/bin/env bash
# Statement-dependency stability check (PLAN.md, *The correctness theorems*;
# *Testing*, item 11; docs/design/HYGIENE.md). For each main theorem in
# scripts/main-theorems.txt, list the constants its statement depends on
# (scripts/StatementDeps.lean) and compare with the committed golden file
# tests/statement-deps/<NAME>.txt. Then self-test that the check notices a
# changed definition and ignores a changed proof.
#
# Usage: scripts/statement-deps.sh            check (exit 1 on any change)
#        scripts/statement-deps.sh --update   rewrite the golden files
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
golden=tests/statement-deps
elide="$golden/elided.txt"
update=0
case "${1-}" in
  "") ;;
  --update) update=1 ;;
  *) echo "usage: scripts/statement-deps.sh [--update]" >&2; exit 2 ;;
esac
. scripts/main-theorems.sh
[ "${#mt_names[@]}" -gt 0 ] || { echo "statement-deps: scripts/main-theorems.txt lists no theorem" >&2; exit 2; }
# The statements not yet proved (definitions `…Statement`, listed in
# scripts/main-statements.txt) are checked the same way.
th_names=("${mt_names[@]}"); th_mods=("${mt_mods[@]}")
mt_list=scripts/main-statements.txt; . scripts/main-theorems.sh
for m in "${th_mods[@]}"; do case " ${mt_mods[*]} " in *" $m "*) ;; *) mt_mods+=("$m") ;; esac; done
mt_names=("${th_names[@]}" "${mt_names[@]}")
mt_modules=$(IFS=,; echo "${mt_mods[*]}")
# The probe module (#1186). An entry already at its path is not this run's
# (another run's probe, or a file that is not a probe at all), so it is
# neither overwritten nor deleted: the run is refused. Otherwise the run
# claims the path by one exclusive create, open(2) with O_CREAT, O_EXCL and
# O_NOFOLLOW, which fails on anything there, a symbolic link (dangling or to
# a device) or a FIFO included; so the early -L/-e test below only refuses
# sooner, and an entry made after it is not taken over either. `owned`
# records that this run's create succeeded, and `probe_id` the device and
# inode of the file it created; the later writes assume the probe stays in
# place (#1215), and the cleanup removes it only if it is still that file. The cleanup, registered
# before the claim, removes the probe only when `owned` is set, the probe's
# build outputs first and its source last (so that no other run can claim
# the path while this one still removes outputs under its name), with
# failglob off (an output glob matching nothing is no error). After the
# claim, HUP, INT and TERM run the cleanup themselves (`on_sig`), the three
# ignored and the EXIT trap disarmed first; the cleanup ignores them too
# from its first command, so once teardown has begun a further signal does
# not cut it short (one arriving before that first command runs `on_sig`,
# which cleans up in its place). Across the claim those three are deferred
# in the script (`sig`), and the claiming process (exec'd in the command
# substitution, so no intermediate shell a group signal could stop) blocks
# them before it creates the file and reports success once open(2) has
# created it: a run stopped there either has not created the probe or
# records that it owns it. A probe can still be left by SIGKILL, or by a
# signal the script inherited as ignored (bash cannot trap it); later runs
# then refuse until it is removed by hand.
probe=VerifiedCC/StatementDepsProbe.lean
owned=0; probe_id=; scratch=; sig=
cleanup() {
  trap '' HUP INT TERM
  shopt -u failglob
  if [ "$owned" = 1 ]; then
    rm -rf .lake/build/lib/lean/VerifiedCC/StatementDepsProbe.* .lake/build/ir/VerifiedCC/StatementDepsProbe.*
    # Only the file this run created (#1210): the same device and inode as
    # at the claim, and not a link. A file put at the path after this run's
    # probe was moved away is not removed.
    if [ -n "$probe_id" ] && [ ! -L "$probe" ] && [ "$(stat -c %d:%i -- "$probe" 2>/dev/null)" = "$probe_id" ]; then
      rm -f "$probe"
    fi
  fi
  if [ -n "$scratch" ]; then rm -rf "$scratch"; fi
}
trap cleanup EXIT
# on_sig STATUS: a signal after the claim (or one arriving as the EXIT trap
# starts) runs the cleanup itself, with the three signals ignored and the
# EXIT trap disarmed, then exits with the signal's status.
on_sig() { trap '' HUP INT TERM; trap - EXIT; cleanup; exit "$1"; }
occupied() {
  echo "statement-deps: $probe already exists; it is not this run's probe, so it is left as it is. If a statement-deps.sh run may be active in this tree, wait until none is, then move the entry away" >&2
  exit 2
}
if [ -L "$probe" ] || [ -e "$probe" ]; then occupied; fi
trap 'sig=129' HUP; trap 'sig=130' INT; trap 'sig=143' TERM
# The descriptor is left to the claimer's exit to close: ownership follows
# from open(2) alone, whatever close(2) reports.
r=0
err=$(exec python3 -I -c '
import os, signal, sys
signal.pthread_sigmask(signal.SIG_BLOCK, {signal.SIGHUP, signal.SIGINT, signal.SIGTERM})
try:
    os.open(sys.argv[1], os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o644)
except FileExistsError:
    os._exit(3)
except OSError as e:
    print(e.strerror or e, file=sys.stderr); sys.stderr.flush(); os._exit(4)
os._exit(0)
' "$probe" 2>&1) || r=$?
if [ "$r" -eq 0 ]; then owned=1; probe_id=$(stat -c %d:%i -- "$probe") || probe_id=; fi
trap 'on_sig 129' HUP; trap 'on_sig 130' INT; trap 'on_sig 143' TERM
if [ -n "$sig" ]; then exit "$sig"; fi
case "$r" in
  0) ;;
  3) occupied ;;
  *) echo "statement-deps: cannot create the probe $probe: ${err:-exit $r}" >&2; exit 2 ;;
esac
scratch=$(mktemp -d) || { echo "statement-deps: mktemp -d failed" >&2; exit 2; }
LAKE_RESTORE_ARTIFACTS=true lake build "${mt_mods[@]}" >/dev/null 2>&1 || { echo "statement-deps: the main theorems' modules do not build" >&2; exit 2; }
lake env lean --run scripts/StatementDeps.lean "$scratch/now" "$mt_modules" --elide="$elide" "${mt_names[@]}" \
  || { echo "statement-deps: listing failed" >&2; exit 2; }
lake env lean --run scripts/StatementDeps.lean --selftest || { echo "FAIL statement-deps: self-test (SHA-256, literal constants, inductive fields)" >&2; exit 2; }

status=0
if [ $update -eq 1 ]; then
  # Any failure to write or remove a golden file fails the update.
  mkdir -p "$golden" || { echo "statement-deps: cannot create $golden" >&2; exit 2; }
  [ -L "$golden" ] && { echo "statement-deps: $golden is a symlink, not the golden directory" >&2; exit 2; }
  for n in "${mt_names[@]}"; do
    # The destination is an exact file path: `cp` into a directory there
    # would succeed by writing inside it (PR 10's third review).
    # A symlink would be followed by `cp`, writing outside the golden
    # directory and leaving the checked-in entry unchanged (PR 10's fourth
    # review).
    if [ -L "$golden/$n.txt" ]; then
      echo "FAIL statement-deps: $golden/$n.txt is a symlink, not a golden file" >&2; status=1; continue
    fi
    if [ -d "$golden/$n.txt" ]; then
      echo "FAIL statement-deps: $golden/$n.txt is a directory, not a golden file" >&2; status=1; continue
    fi
    cp -T -- "$scratch/now/$n.txt" "$golden/$n.txt" && [ -f "$golden/$n.txt" ] && [ ! -L "$golden/$n.txt" ] \
      || { echo "FAIL statement-deps: could not write $golden/$n.txt" >&2; status=1; }
  done
  # Golden files of theorems no longer listed.
  for f in "$golden"/*.txt; do
    b=$(basename "$f" .txt); [ "$b" = elided ] && continue
    grep -qxF "$b" < <(printf '%s\n' "${mt_names[@]}") && continue
    if rm -f "$f" && [ ! -e "$f" ]; then echo "removed $f"
    else echo "FAIL statement-deps: could not remove $f" >&2; status=1; fi
  done
  if [ $status -eq 0 ]; then
    echo "statement-deps: golden files rewritten; review the diff (git diff $golden)."
  else
    echo "statement-deps: the golden files were NOT fully rewritten; fix the errors above and rerun --update." >&2
    exit 1
  fi
else
  for n in "${mt_names[@]}"; do
    g="$golden/$n.txt"
    if [ ! -r "$g" ]; then
      echo "FAIL statement-deps: no golden file $g"; status=1
    elif cmp -s "$g" "$scratch/now/$n.txt"; then
      echo "PASS statement-deps: $n (statement and $(( $(grep -vc '^#' "$g") - 1 )) constants unchanged)"
    else
      echo "FAIL statement-deps: the constants the statement of $n depends on changed:"
      diff -U0 "$g" "$scratch/now/$n.txt" | grep '^[-+][^-+]' | head -40 | sed 's/^/    /'
      status=1
    fi
  done
  for f in "$golden"/*.txt; do
    b=$(basename "$f" .txt); [ "$b" = elided ] && continue
    grep -qxF "$b" < <(printf '%s\n' "${mt_names[@]}") || { echo "FAIL statement-deps: $f names no listed main theorem"; status=1; }
  done
  if [ $status -ne 0 ]; then
    cat <<'MSG'

  The definitions a main theorem's statement depends on are its meaning, and
  are part of the trusted base (PLAN.md, *Ground rules*, "Changes that wait for
  the human"; docs/TRUST.md). A change here needs human review: update
  docs/C-SEMANTICS.md / docs/TARGET-SEMANTICS.md / docs/TRUST.md to match, run
  `scripts/statement-deps.sh --update`, commit the golden files with the change,
  and label the PR `needs-human-review`. Lines are NAME KIND FINGERPRINT MODULE
  ('-' was, '+' is now); a changed fingerprint is a changed type or body.
MSG
  fi
fi

# --- Self-test: the check sees a changed definition, a changed type, a
#     new dependency, a changed statement over the same constants, a changed
#     literal and a changed binder info, and ignores a changed proof and an
#     elided body.
st() { # description, expect (same|differs), source A, source B
  local a b
  for v in A B; do
    if [ $v = A ]; then printf '%s\n' "$3" > "$probe"; else printf '%s\n' "$4" > "$probe"; fi
    # (Every probe build here is without the artifact cache: a throwaway build, whose outputs nobody reuses.)
    LAKE_ARTIFACT_CACHE=false lake build VerifiedCC.StatementDepsProbe >/dev/null 2>&1 || { echo "FAIL statement-deps selftest: probe '$1' $v did not build"; status=1; return; }
    printf 'probeThm probeCompile\n' > "$scratch/elide"
    lake env lean --run scripts/StatementDeps.lean "$scratch/$v" VerifiedCC.StatementDepsProbe \
      --elide="$scratch/elide" probeThm >/dev/null || { echo "FAIL statement-deps selftest: '$1' $v listing failed"; status=1; return; }
  done
  if cmp -s "$scratch/A/probeThm.txt" "$scratch/B/probeThm.txt"; then r=same; else r=differs; fi
  [ $r = "$2" ] && echo "PASS statement-deps selftest: $1 ($r)" || { echo "FAIL statement-deps selftest: $1 (expected $2, got $r)"; status=1; }
}
base='def probeCompile (n : Nat) : Nat := n + 1
def probeSem (n : Nat) : Prop := n > 0'
st "changed semantic definition" differs \
  "$base"$'\n''theorem probeThm (n : Nat) : probeSem (probeCompile n) := Nat.succ_pos n' \
  "${base/n > 0/n ≥ 0}"$'\n''theorem probeThm (n : Nat) : probeSem (probeCompile n) := Nat.zero_le _'
st "changed proof" same \
  "$base"$'\n''theorem probeThm (n : Nat) : probeSem (probeCompile n) := Nat.succ_pos n' \
  "$base"$'\n''theorem probeThm (n : Nat) : probeSem (probeCompile n) := by unfold probeSem probeCompile; omega'
st "changed elided (compiler) body" same \
  "$base"$'\n''theorem probeThm (n : Nat) : probeSem (probeCompile n) := Nat.succ_pos n' \
  "${base/n + 1/1 + n}"$'\n''theorem probeThm (n : Nat) : probeSem (probeCompile n) := by unfold probeSem probeCompile; omega'
st "new dependency of the statement" differs \
  "$base"$'\n''theorem probeThm (n : Nat) : probeSem (probeCompile n) := Nat.succ_pos n' \
  "$base"$'\n''def probeOther (n : Nat) : Nat := n'$'\n''theorem probeThm (n : Nat) : probeSem (probeCompile (probeOther n)) := Nat.succ_pos n'
# A statement not yet proved, as a definition of a Prop: its value is followed.
for v in A B; do
  if [ $v = A ]; then sem='n > 0'; else sem='n ≥ 0'; fi
  printf '%s\n' "def probeSem (n : Nat) : Prop := $sem" 'def probeStmt : Prop := ∀ n, probeSem n' > "$probe"
  LAKE_ARTIFACT_CACHE=false lake build VerifiedCC.StatementDepsProbe >/dev/null 2>&1 &&
    lake env lean --run scripts/StatementDeps.lean "$scratch/D$v" VerifiedCC.StatementDepsProbe probeStmt >/dev/null ||
    { echo "FAIL statement-deps selftest: statement-definition probe $v"; status=1; }
done
if [ -r "$scratch/DA/probeStmt.txt" ] && grep -q '^probeSem def' "$scratch/DA/probeStmt.txt" &&
    ! cmp -s "$scratch/DA/probeStmt.txt" "$scratch/DB/probeStmt.txt"; then
  echo "PASS statement-deps selftest: a statement definition's dependencies are followed (differs)"
else echo "FAIL statement-deps selftest: a statement definition's dependencies are not followed"; status=1; fi
st "added redundant hypothesis (same constants)" differs \
  "$base"$'\n''theorem probeThm (n : Nat) : probeSem (probeCompile n) := Nat.succ_pos n' \
  "$base"$'\n''theorem probeThm (n : Nat) (_h : probeSem (probeCompile n)) : probeSem (probeCompile n) := Nat.succ_pos n'
# Two literals whose 32-bit `hash Expr` collides on the pinned toolchain gave
# identical listings before the SHA-256 fingerprints (PR 10's third review).
st "changed Nat literal (32-bit hash collision)" differs \
  "$base"$'\n''def probeK : Nat := 116525'$'\n''theorem probeThm : probeK = 116525 := rfl' \
  "$base"$'\n''def probeK : Nat := 190205'$'\n''theorem probeThm : probeK = 190205 := rfl'
# Byte-array literals (`b"…"`, `Literal.byteArrayVal` from v4.38.0-rc1) of
# one length differing in one byte: the payload is encoded, not just the
# tag or the length.
st "changed byte-array literal (one byte)" differs \
  "$base"$'\n''def probeK : ByteArray := b"ab"'$'\n''theorem probeThm : probeK = probeK := rfl' \
  "$base"$'\n''def probeK : ByteArray := b"ac"'$'\n''theorem probeThm : probeK = probeK := rfl'
# The constants leanexport lists for a literal (`litConstants` in
# StatementDeps.lean) are listed, checked by those that nothing else in the
# probe reaches: UInt8.ofNat for a byte-array literal (ByteArray and its
# constructor ByteArray.mk come through the probe's type anyway), and
# String.ofList and Char.ofNat for a string literal. Each literal kind is
# its own probe, so dropping either path fails one.
lit_probe() { # description, dir, lean line, grep patterns...
  local d=$1 dir=$2 line=$3 p; shift 3
  printf '%s\n' "$base" "$line" > "$probe"
  if LAKE_ARTIFACT_CACHE=false lake build VerifiedCC.StatementDepsProbe >/dev/null 2>&1 \
     && lake env lean --run scripts/StatementDeps.lean "$scratch/$dir" VerifiedCC.StatementDepsProbe probeThm >/dev/null; then
    for p in "$@"; do grep -q "$p" "$scratch/$dir/probeThm.txt" || { echo "FAIL statement-deps selftest: $d (no /$p/)"; status=1; return; }; done
    echo "PASS statement-deps selftest: $d"
  else echo "FAIL statement-deps selftest: $d (the probe did not build or list)"; status=1; fi
}
lit_probe "a byte-array literal's constant UInt8.ofNat is listed" BA \
  'def probeK : ByteArray := b"ab"'$'\n''theorem probeThm : probeK.data.size = 2 := rfl' '^UInt8.ofNat def'
lit_probe "a string literal's constants (String.ofList, Char.ofNat) are listed" STR \
  'theorem probeThm : "ab" = "ab" := rfl' '^String.ofList def' '^Char.ofNat def'
st "changed binder info only" differs \
  "$base"$'\n''def probeK (n : Nat) : Nat := n'$'\n''theorem probeThm : probeK 1 = 1 := rfl' \
  "$base"$'\n''def probeK {n : Nat} : Nat := n'$'\n''theorem probeThm : @probeK 1 = 1 := rfl'
# Two different constants that print alike (`«#x.y»` and `«#x».y`): the
# listing would not say which changed, so it refuses.
printf '%s\n' 'def «#x.y» : Nat := 1' 'def «#x».y : Nat := 2' \
  'theorem probeThm : «#x.y» + «#x».y = 3 := rfl' > "$probe"
LAKE_ARTIFACT_CACHE=false lake build VerifiedCC.StatementDepsProbe >/dev/null 2>&1 \
  && ! lake env lean --run scripts/StatementDeps.lean "$scratch/N" VerifiedCC.StatementDepsProbe probeThm 2>"$scratch/N.err" >/dev/null \
  && grep -q "two listed constants print as" "$scratch/N.err" \
  && echo "PASS statement-deps selftest: two constants printed alike are refused" \
  || { echo "FAIL statement-deps selftest: two constants printed alike are not refused"; status=1; }
# An elided body used by a listed definition matters, so the listing refuses.
printf '%s\n' 'def probeCompile (n : Nat) : Nat := n + 1' 'def probeSem (n : Nat) : Prop := probeCompile n > 0' \
  'theorem probeThm (n : Nat) : probeSem n := Nat.succ_pos n' > "$probe"
if ! LAKE_ARTIFACT_CACHE=false lake build VerifiedCC.StatementDepsProbe >/dev/null 2>&1; then
  echo "FAIL statement-deps selftest: elision probe did not build"; status=1
elif ! out=$(lake env lean --run scripts/StatementDeps.lean "$scratch/C" VerifiedCC.StatementDepsProbe \
    --elide="$scratch/elide" probeThm 2>&1) && grep -q "elided constant probeCompile is used by probeSem" <<<"$out"; then
  echo "PASS statement-deps selftest: elided body used by a semantic definition is refused"
else echo "FAIL statement-deps selftest: elided body used by a semantic definition was accepted"; status=1; fi
# Issue #27 and PR #43's first review: a statement that wraps another
# tracked statement (is an application of it) may elide what that one
# elides; only on the wrapper path. pd ID ELIDE-ROWS SOURCE [NAME...]:
# list probeTop, probeStmt and the NAMEs; the output (or the error) in
# $scratch/ID. A positive probe passes only if pd succeeds (PR #43's
# fifth review: a later name's refusal leaves the earlier files).
pd() {
  printf '%s\n' "$3" > "$probe"; printf "$2" > "$scratch/elide-$1"
  LAKE_ARTIFACT_CACHE=false lake build VerifiedCC.StatementDepsProbe >/dev/null 2>&1 || { echo "FAIL statement-deps selftest: probe $1 did not build"; status=1; return 1; }
  lake env lean --run scripts/StatementDeps.lean "$scratch/$1" VerifiedCC.StatementDepsProbe \
    --elide="$scratch/elide-$1" probeTop probeStmt "${@:4}" > "$scratch/$1.out" 2>&1
}
rows='probeTop probeCompile\nprobeStmt probeCompile\n'
wrap() { printf '%s\n' "def probeCompile (n : Nat) : Nat := $1" "def probeSem2 (n : Nat) : Prop := $2" \
  'def probeStmt (P : Nat → Prop) : Prop := ∀ n, P (probeCompile n)' 'def probeTop : Prop := probeStmt probeSem2'; }
pd EA "$rows" "$(wrap 'n + 1' 'n > 0')"; ea=$?; pd EB "$rows" "$(wrap '1 + n' 'n > 0')"; eb=$?
pd EC "$rows" "$(wrap 'n + 1' 'n ≥ 0')"; ec=$?
if [ $ea -eq 0 ] && [ $eb -eq 0 ] && [ -r "$scratch/EA/probeTop.txt" ] && grep -q '^probeCompile elided' "$scratch/EA/probeTop.txt" &&
    grep -q '^probeStmt def' "$scratch/EA/probeTop.txt" && cmp -s "$scratch/EA/probeTop.txt" "$scratch/EB/probeTop.txt"; then
  echo "PASS statement-deps selftest: a statement wrapping a tracked statement elides what that one elides (same)"
else echo "FAIL statement-deps selftest: wrapper elision"; status=1; fi
if [ $ea -eq 0 ] && [ $ec -eq 0 ] && [ -r "$scratch/EC/probeTop.txt" ] && ! cmp -s "$scratch/EA/probeTop.txt" "$scratch/EC/probeTop.txt"; then
  echo "PASS statement-deps selftest: a semantic definition reached through the wrapper is still followed (differs)"
else echo "FAIL statement-deps selftest: a semantic argument of the wrapper is not followed"; status=1; fi
# Without the inner statement's own elision: refused.
pd F 'probeTop probeCompile\n' "$(wrap 'n + 1' 'n > 0')"
grep -q "elided constant probeCompile is used by probeStmt" "$scratch/F.out" \
  && echo "PASS statement-deps selftest: a definition that does not elide the constant itself still refuses it" \
  || { echo "FAIL statement-deps selftest: nested elision accepted without the inner statement's own elision"; status=1; }
# Not a wrapper: the tracked statement under a negation, directly or
# through a semantic definition (probeTop := probeSem, probeSem := ¬ probeStmt 0).
neg() { printf '%s\n' 'def probeCompile (n : Nat) : Nat := n + 1' 'def probeStmt (k : Nat) : Prop := probeCompile k = k + 1' "$1"; }
pd G "$rows" "$(neg 'def probeTop : Prop := ¬ probeStmt 0')"
grep -q "elided constant probeCompile is used by probeStmt" "$scratch/G.out" \
  && echo "PASS statement-deps selftest: a negated tracked statement is no wrapper (refused)" \
  || { echo "FAIL statement-deps selftest: a negated tracked statement inherited the elision"; status=1; }
pd H "$rows" "$(neg 'def probeSem : Prop := ¬ probeStmt 0')"$'\n''def probeTop : Prop := probeSem'
grep -q "elided constant probeCompile is used by probeStmt" "$scratch/H.out" \
  && echo "PASS statement-deps selftest: a tracked statement reached through a semantic definition is no wrapper (refused)" \
  || { echo "FAIL statement-deps selftest: elision inherited through a semantic definition"; status=1; }
# Reached both as the wrapper and from a semantic argument: refused.
pd I "$rows" "$(neg 'def probeSem (n : Nat) : Prop := ¬ probeStmt n')"$'\n''def probeTop : Prop := probeStmt (@ite _ (probeSem 0) (Classical.propDecidable _) 0 1)'
grep -q "is used by probeSem, which is not a statement wrapper\|elided constant probeCompile is used by probeStmt" "$scratch/I.out" \
  && echo "PASS statement-deps selftest: a wrapper also used by a semantic definition is refused" \
  || { echo "FAIL statement-deps selftest: a wrapper used by a semantic definition was accepted"; status=1; }
# PR #43's second review: inherited elision applies only to the exact
# wrapper occurrence. Two wrapper levels (probeTop wraps probeMid, which
# wraps probeStmt): accepted alone (J), refused when the inner wrapper
# also occurs in an argument (K, the reviewer's probeMid (¬ probeStmt …))
# or a binder type (L).
rows3='probeTop probeCompile\nprobeMid probeCompile\nprobeStmt probeCompile\n'
two() { printf '%s\n' 'def probeCompile (n : Nat) : Nat := n + 1' 'def probeSem2 (n : Nat) : Prop := n > 0' \
  'def probeStmt (P : Nat → Prop) : Prop := ∀ n, P (probeCompile n)' \
  'def probeMid (P : Nat → Prop) : Prop := probeStmt P' "$1"; }
if pd J "$rows3" "$(two 'def probeTop : Prop := probeMid probeSem2')" probeMid && [ -r "$scratch/J/probeTop.txt" ] && grep -q '^probeCompile elided' "$scratch/J/probeTop.txt"; then
  echo "PASS statement-deps selftest: two wrapper levels elide what the innermost elides"
else echo "FAIL statement-deps selftest: two wrapper levels"; status=1; fi
pd K "$rows3" "$(two 'def probeTop : Prop := probeMid (fun _ => ¬ probeStmt (fun n => n = 1))')" probeMid
grep -q "the statement wrapper probeStmt occurs in probeTop other than as the head" "$scratch/K.out" \
  && echo "PASS statement-deps selftest: an inner wrapper also in an argument is refused" \
  || { echo "FAIL statement-deps selftest: an inner wrapper in an argument inherited the elision"; status=1; }
pd L "$rows3" "$(two 'def probeTop (_h : probeStmt (fun _ => False)) : Prop := probeMid probeSem2')" probeMid
grep -q "the statement wrapper probeStmt occurs in probeTop other than as the head" "$scratch/L.out" \
  && echo "PASS statement-deps selftest: a wrapper in a binder type is refused" \
  || { echo "FAIL statement-deps selftest: a wrapper in a binder type inherited the elision"; status=1; }
# A statement that elides nothing inherits nothing, so a semantic use of
# the tracked statement it applies is no refusal: every body is listed (M).
if pd M 'probeStmt probeCompile\n' "$(neg 'def probeSem (n : Nat) : Prop := ¬ probeStmt n')"$'\n''def probeTop : Prop := probeStmt (@ite _ (probeSem 0) (Classical.propDecidable _) 0 1)' && [ -r "$scratch/M/probeTop.txt" ] && grep -q '^probeCompile def' "$scratch/M/probeTop.txt"; then
  echo "PASS statement-deps selftest: an unelided statement lists every body (no wrapper guard)"
else echo "FAIL statement-deps selftest: an unelided statement was refused or elided"; status=1; fi
# PR #43's third review: an inherited elision does not cover a direct
# use of the elided constant in the wrapper's argument (N, the reviewer's
# Top := Inner (fun _ => impl 0 = 0)).
pd N "$rows" "$(wrap 'n + 1' 'n > 0' | sed 's/^def probeTop .*/def probeTop : Prop := probeStmt (fun _ => probeCompile 0 = 0)/')"
grep -q "the elided constant probeCompile, inherited from the statement wrapper probeStmt, occurs directly in probeTop" "$scratch/N.out" \
  && echo "PASS statement-deps selftest: a direct use of an inherited elided constant is refused" \
  || { echo "FAIL statement-deps selftest: a direct use of an inherited elided constant was elided"; status=1; }
# PR #43's fourth review: a wrapper reached through the retained type of
# an elided definition is outside the wrapper path (O: probeImpl2's type
# names probeStmt; probeTop names probeImpl2 only, at a type equal to it
# by definition).
pd O 'probeTop probeCompile\nprobeTop probeImpl2\nprobeStmt probeCompile\n' "$(printf '%s\n' \
  'def probeCompile (n : Nat) : Nat := n + 1' \
  'def probeStmt (P : Nat → Prop) : Prop := ∀ n, P (probeCompile n)' \
  'def probeImpl2 : probeStmt (fun _ => True) → Nat := fun _ => 0' \
  'def probeUse {α : Type} (_ : α) : Prop := True' \
  'def probeTop : Prop := probeStmt (fun _ => @probeUse ((∀ _ : Nat, True) → Nat) probeImpl2)')"
grep -q "the statement wrapper probeStmt is used by the type of probeImpl2" "$scratch/O.out" \
  && echo "PASS statement-deps selftest: a wrapper in an elided definition's type is refused" \
  || { echo "FAIL statement-deps selftest: a wrapper in an elided definition's type was accepted: $(head -2 "$scratch/O.out")"; status=1; }
# PR #43's fifth review: a probe whose later name is refused fails,
# though the files of the names before it are written (P: probeTop is
# listed, then the unknown probeNone refused), which is why each
# positive probe above requires pd to succeed.
if pd P "$rows" "$(wrap 'n + 1' 'n > 0')" probeNone; then
  echo "FAIL statement-deps selftest: a probe with a refused name succeeded"; status=1
elif [ -r "$scratch/P/probeTop.txt" ]; then
  echo "PASS statement-deps selftest: a probe with a refused later name fails though earlier files exist"
else echo "FAIL statement-deps selftest: probe P: $(head -2 "$scratch/P.out")"; status=1; fi
exit $status
