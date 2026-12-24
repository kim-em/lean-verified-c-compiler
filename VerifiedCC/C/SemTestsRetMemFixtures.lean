/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Fixture: a structure result returned in memory (Quake Q5)

`SemTestsRetMem`'s fixture, `struct t { long a, b, c; }` (24 bytes) and a
unit with a definition `s` whose declared result type is `struct t` and
whose body is a bare return (a Lean body: C17 6.8.6.4p1 forbids
`return;` there, so it is no C source), in a module that imports no
other test module. `SemTestsCallOutMemPlace` builds on it alone, so that
the mutants of `VerifiedCCSpec.C.Step` named against its tests are not
hidden by a proof in another test module (scripts/mutation_check.py,
`q5-placemem-refused`, `q5-placemem-noplace`, `q5-placemem-pre`,
`q5-extret-reset`).
-/

namespace VerifiedCC.C.SemTestsRetMem

open LeanCFrontend LeanCFrontend.Ast

def longTy : QualType := .mk (.int .long) {} none
def mLong (n : String) (off : Nat) : Member := { name := some n, type := longTy, offset := off, align := 8 }

/-- `struct t { long a, b, c; }`: 24 bytes. -/
def tComp : Composite :=
  { tag := some "t", isUnion := false, members := #[mLong "a" 0, mLong "b" 8, mLong "c" 16], size := 24, align := 8,
    complete := true, hasFlexibleArray := false, packed := false }
/-- `struct p { long a, b; }`: 16 bytes. -/
def pComp : Composite := { tComp with tag := some "p", members := #[mLong "a" 0, mLong "b" 8], size := 16 }
/-- A synthetic composite of 24 bytes with the union flag set (its members
keep `tComp`'s offsets, so it is no C union layout; only the flag
matters to `retInMem`). -/
def uComp : Composite := { tComp with tag := some "u", isUnion := true }
/-- An incomplete structure, with a recorded size of 24 bytes that
`retInMem` must not read. -/
def iComp : Composite := { tComp with tag := some "i", members := #[], complete := false }

def comps : Array Composite := #[tComp, pComp, uComp, iComp]

def tTy : QualType := .mk (.composite 0) {} none
def sBody : FunctionBody := { params := #[], locals := #[], body := .ret none }
def sTy : FunType := .mk tTy [] false true
def sF : FunctionDecl :=
  { name := "s", symbol := "s", type := sTy, linkage := .internal, definition := .external, isInline := false,
    noreturn := false, body := some sBody, loc := default }
def unitS : Program where
  target := "x86_64-linux"
  composites := comps
  enums := #[]
  strings := #[]
  globals := #[]
  functions := #[sF]
def LS : Linked := { target := Target.x86_64_linux, profile := fun _ => VerifiedCC.C.Profile.base, units := [unitS] }

end VerifiedCC.C.SemTestsRetMem
