#!/usr/bin/env bash
# The lowering's proof is to name its no-volatile-byte invariant
# (`InvAt.novol`, `IR.NoVolMem`: no block has a volatile byte) only in the
# files that define, establish and keep it, and in Rel.lean, which derives
# from it the access-level facts `VolAccAt` and `LocalNoVol`
# (VerifiedCC/Proof/Lower/VolAccess.lean) that every other site uses: the
# allowlist ALLOWED of scripts/novol_sites.py (IR/Instr/Sem.lean and
# Proof/Lower/NoVol.lean, VolFree.lean, StmtAt.lean, Rel.lean,
# InvStep.lean, SimEnv.lean, SimRet.lean). So volatile part (c), c-2a-ii,
# can replace the invariant, changing the bridge in Rel.lean and the
# invariant's establishment and preservation in the allowlisted files,
# while the access sites keep their interfaces. An allowlisted file is
# exempt as a whole: the check does not see whether a use there belongs to
# the invariant's maintenance or bridge.
#
# The check is textual, over the code of every tracked .lean file, lexed
# by scripts/audit_source.py (comments, strings, raw strings, character
# literals and name literals removed; line numbers kept). Outside the
# allowlist it refuses: an identifier beginning `NoVolMem` or `noVolMem_`,
# qualified or not; the identifier `novol_init_of`; and a `.novol` field
# token whatever its receiver (`hinv.novol`, `(hinv).novol`,
# `hinv |>.novol`, `InvAt.novol`), except the one spelling
# `SettingAt.novol` (`SettingAt.novol hS`, possibly namespace-qualified),
# the programs' objects' fact, which is not the memory's. Lean's
# identifier boundaries apply: `novol_init_of'`, `h.novol'`, `h.novol?`
# and `myNoVolMem` are other names. It is a guard against reintroducing a
# use by name, not a proof: a field reached without its name (an anonymous
# constructor pattern) is not seen.
#
# The self-test runs first: on probe files in a scratch directory, the
# check must refuse each forbidden spelling (including ones hidden from a
# naive lexer by a raw string or a character literal, and one inside an
# interpolated string's hole), report the right line, pass each allowed
# spelling (comments, strings, other identifiers, SettingAt.novol), and
# not check an allowlisted file. Run by scripts/audit.sh.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd) && cd "$root" || { echo "check-novol-sites: cannot enter the repository" >&2; exit 2; }
tmp=$(mktemp -d) && [ -n "$tmp" ] && [ -d "$tmp" ] || { echo "check-novol-sites: cannot make a scratch directory" >&2; exit 2; }
trap 'rm -rf "$tmp"' EXIT
scan() { python3 -I "$root/scripts/novol_sites.py" "$@"; }

status=0
fail() { echo "check-novol-sites: self-test FAIL: $*" >&2; status=1; }
probe=VerifiedCC/Proof/Lower/Probe.lean
fx=$tmp/fx
mkdir -p "$fx/VerifiedCC/Proof/Lower" "$fx/VerifiedCC/IR/Instr" || { echo "check-novol-sites: cannot make the fixture directories" >&2; exit 2; }
printf '%s\0' "$probe" > "$tmp/probe.list" || { echo "check-novol-sites: cannot write the fixture list" >&2; exit 2; }
expect() { # expect STATUS TEXT: the probe holding TEXT gives exit STATUS
  printf '%s\n' "$2" > "$fx/$probe" || { echo "check-novol-sites: cannot write a fixture" >&2; exit 2; }
  scan "$fx" "$tmp/probe.list" >/dev/null 2>&1; local got=$?
  [ "$got" -eq "$1" ] || fail "exit $got, not $1, on: $2"
}
# Refused: each token, in code.
expect 1 'theorem t (h : NoVolMem m) : True := trivial'
expect 1 'theorem t (h : IR.NoVolMem m) : True := trivial'
expect 1 'example := NoVolMem_of'
expect 1 'example := (hnv.memEq hm).hit _ _ _ |>.trans noVolMem_loadV'
expect 1 'example := VerifiedCC.Proof.Lower.noVolMem_red'
expect 1 'example := novol_init_of hl'
expect 1 'example := Lower.novol_init_of hl'
expect 1 '  exact head_load hA hP henv.novol hg'
expect 1 '  exact (hinv.novol m rfl).hit _ _ _'
expect 1 '  exact (hinv).novol m rfl'
expect 1 '  exact hinv |>.novol m rfl'
expect 1 "  exact hinv'.novol m rfl"
expect 1 '  exact hS.novol m rfl -- hS : InvAt ..'
expect 1 '  exact InvAt.novol hinv m rfl'
expect 1 '  exact XSettingAt.novol hS'
expect 1 '  exact (SettingAt hS).novol'
# Refused: a token a naive lexer hides, after a raw string holding `"` and
# `/-`, after the character literal '"', and in an interpolated hole.
expect 1 'example := (r#"x"/-"#, hinv.novol)'
expect 1 'example := (r#"a "b"#, hinv.novol, "c")'
expect 1 "example := ('\"', hinv.novol)"
expect 1 'example := s!"{hinv.novol}"'
# The reported line is the token's, after a multi-line comment and string.
printf '%s\n' '/- one' 'two -/ def s := "a' 'b"' '  exact hinv.novol' > "$fx/$probe" \
  || { echo "check-novol-sites: cannot write a fixture" >&2; exit 2; }
out=$(scan "$fx" "$tmp/probe.list" 2>&1)
case "$out" in *"$probe:4: \`.novol\`"*) ;; *) fail "the line of a refused token is not reported as 4: $out" ;; esac
# Passed: tokens in comments and strings, other identifiers, SettingAt.novol.
expect 0 '/-- Comes from `InvAt.novol` (`NoVolMem`), today. -/ theorem t : True := trivial -- NoVolMem'
expect 0 '/- nested /- NoVolMem -/ hinv.novol -/ def t := 0'
expect 0 'def s := "NoVolMem hinv.novol novol_init_of"'
expect 0 'def s := r#"NoVolMem "hinv.novol" novol_init_of"#'
expect 0 'def s := s!"{x} hinv.novol"'
expect 0 "example := (h.novol', h.novol?, novol_init_of', b_novol, my_novol_init_of, myNoVolMem, xnoVolMem_a)"
expect 0 '  exact InvAt.star hS.units hS.objs (SettingAt.novol hS) hst hinv'
expect 0 '  exact Lower.SettingAt.novol hS'
expect 0 '  exact VerifiedCC.Proof.Lower.SettingAt.novol hS'
expect 0 '  exact hinv.volAcc.star hrs'
# An allowlisted file is not checked.
printf '%s\n' 'def NoVolMem (m : Mem) : Prop := True' > "$fx/VerifiedCC/IR/Instr/Sem.lean" \
  && printf '%s\0' VerifiedCC/IR/Instr/Sem.lean > "$tmp/allowed.list" \
  || { echo "check-novol-sites: cannot write a fixture" >&2; exit 2; }
scan "$fx" "$tmp/allowed.list" >/dev/null 2>&1 || fail "an allowlisted file is refused"
[ $status -eq 0 ] || exit 1
echo "check-novol-sites: self-test passed"

# The check, over every tracked .lean file.
git ls-files -z -- '*.lean' > "$tmp/files" || { echo "check-novol-sites: git ls-files failed" >&2; exit 2; }
scan "$root" "$tmp/files"
