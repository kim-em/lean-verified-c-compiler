#!/usr/bin/env bash
# Self-test for the semantic audit: a probe module with each forbidden
# construct must make scripts/Audit.lean fail, once per construct.
set -uo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
probe=VerifiedCC/AuditProbe.lean dep=VerifiedCC/AuditProbeDep.lean
trap 'rm -f "$probe" "$dep"; rm -rf .lake/build/lib/lean/VerifiedCC/AuditProbe.* .lake/build/ir/VerifiedCC/AuditProbe.* .lake/build/lib/lean/VerifiedCC/AuditProbeDep.* .lake/build/ir/VerifiedCC/AuditProbeDep.*' EXIT
status=0
check() { # description, lean source, expected message
  printf '%s\n' "$2" > "$probe"
  # (Without the artifact cache: the probe is a throwaway build, whose outputs nobody reuses.)
  LAKE_ARTIFACT_CACHE=false lake build VerifiedCC.AuditProbe >/dev/null 2>&1 || { echo "selftest: probe '$1' did not build"; status=1; return; }
  if out=$(lake env lean --run scripts/Audit.lean VerifiedCC VerifiedCC.AuditProbe 2>&1); then
    echo "FAIL audit missed: $1"; status=1
  elif grep -q "$3" <<<"$out"; then echo "PASS audit catches: $1"
  else echo "FAIL audit wrong message for $1: $out"; status=1; fi
}
check "axiom" 'axiom probeAx : False' "axiom probeAx"
check "sorry" 'theorem probeS : 1 = 2 := by sorry' "uses sorry"
# Through an imported theorem's body: probeUse's own proof has no sorry,
# the theorem it uses (in another module) has, so only a collection that
# follows imported bodies names probeUse. The dependency is a `module`,
# so its theorem's proof is in its private data (the .olean.private file
# of the module system), which the collection must load.
printf '%s\n' 'module' 'public theorem probeDepS : 1 = 2 := by sorry' > "$dep"
check "sorry in an imported theorem's body" 'import VerifiedCC.AuditProbeDep
theorem probeUse : 1 = 2 := probeDepS' "VerifiedCC.AuditProbe: probeUse uses sorry"
rm -f "$dep"
check "native_decide" 'set_option trustEvalAsAxioms true in
theorem probeN : 2 + 2 = 4 := by native_decide' "probeN depends on axiom"
check "extern" '@[extern "probe_c"] def probeE (n : Nat) : Nat := n' "is @\[extern\]"
check "implemented_by" 'def probeI (n : Nat) : Nat := n
@[implemented_by probeI] def probeJ (n : Nat) : Nat := n' "implemented_by"
# Textual check: Lean-aware lexing (fixtures are generated in a scratch
# directory, never committed).
scratch=$(mktemp -d)
trap 'rm -rf "$scratch"; rm -f "$probe" "$dep"; rm -rf .lake/build/lib/lean/VerifiedCC/AuditProbe.* .lake/build/ir/VerifiedCC/AuditProbe.* .lake/build/lib/lean/VerifiedCC/AuditProbeDep.* .lake/build/ir/VerifiedCC/AuditProbeDep.*' EXIT
lex() { # description, expected status (0 clean, 1 finding), source
  printf '%s\n' "$3" > "$scratch/t.lean"
  python3 -I scripts/audit_source.py "$scratch/t.lean" >/dev/null 2>&1; rc=$?
  [ "$rc" -eq "$2" ] && echo "PASS textual audit: $1" || { echo "FAIL textual audit: $1 (rc=$rc)"; status=1; }
}
lex "block-comment opener in a string does not hide code" 1 'def a := "/-"
axiom bad : False'
lex "strings, line comments and nested block comments are ignored" 0 'def b := "sorry" -- sorry
/- nested /- sorry -/ still -/
def c := 1'
lex "interpolation holes are code" 1 'def d := s!"x{(sorry : Nat)}y"'
lex "character literal holding a quote" 1 "def e := '\"'
axiom z : True"
lex "quoted identifiers, name literals and raw strings are not code" 0 'def «sorry» := 1
def f := `sorry
def g := r#"sorry"#'
lex "attribute command and multi-line attributes" 1 'attribute [extern "x"] f'
lex "a block comment separates tokens" 1 'private/- note -/axiom p : True'
lex "identifiers that merely contain a forbidden word" 0 "def sorry? : Nat := 1
def x.axiomatic := 2
def externs : Nat := 3
def external : Nat := 4"
# The FFI attribute's name is forbidden everywhere (PR 10's third review).
lex "FFI attribute name in a line comment" 1 'def a := 1 -- extern int x;'
lex "FFI attribute name in a block comment" 1 '/- extern -/ def a := 1'
lex "FFI attribute name in a docstring" 1 '/-- An `extern` object. -/ def a := 1'
lex "FFI attribute name in a module docstring" 1 '/-! ### extern int a[]; -/'
lex "FFI attribute name in a string" 1 'def a := "extern"'
lex "FFI attribute name in a raw string" 1 'def a := r#"extern"#'
lex "FFI attribute name in a name literal" 1 'def a := `extern'
lex "FFI attribute name in a primed identifier" 1 "def extern' : Nat := 0"
lex "multi-line implemented_by" 1 '@[
  implemented_by g] def h := 1'
chmod 000 "$scratch/t.lean"
if [ -r "$scratch/t.lean" ]; then echo "SKIP textual audit: unreadable file (running as a user who can read it)"
else python3 -I scripts/audit_source.py "$scratch/t.lean" >/dev/null 2>&1; rc=$?
  [ "$rc" -eq 2 ] && echo "PASS textual audit: unreadable file is a scan failure" || { echo "FAIL textual audit: unreadable file (rc=$rc)"; status=1; }
fi
exit $status
