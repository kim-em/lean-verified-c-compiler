/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc.LowerTests
import VerifiedCC.Backend.X64.Select
import VerifiedCC.Compile.Linearise
import VerifiedCC.Backend.X64.Emit

/-!
# Tests: the label of an initialiser's address word (`refLabel`)

The address word `&x` of a static initialiser names the symbol the C
semantics resolves `x` to (`C.Linked.resolve`, by `C.declLinkage`: the
first of the unit's objects named `x`, otherwise its function). A unit
with two object entries for one name, one of external linkage and one of
internal linkage (which the frontend never produces, but which nothing in
the intake rules out), resolves by the first; `refLabel` agrees, so the
loaded word is the address of the block the startup memory's pointer
designates (`Bridge.DataImage`). The rule "internal if any entry is" would
point the word at the internal object while the C pointer is to the
external one.
-/

namespace VerifiedCC.Backend.X64.RefLabelTests

open LeanCFrontend VerifiedCC.IR VerifiedCC.IR.Lc.LowerTests VerifiedCC.Compile

/-- `int x = 1;` with internal linkage. -/
def xInternal : Ast.GlobalVar :=
  { name := "x", symbol := "x", type := intTy, linkage := .internal, status := .definition, threadLocal := false,
    align := 4, init := some (Ast.GlobalInit.mk default #[.int 4 1] none 0), loc := pos0 }

/-- `int *p = &x;`. -/
def pX : Ast.GlobalVar := { usedPtr with init := some (Ast.GlobalInit.mk default #[.addr "x" 0] none 0) }

/-- g1 (a declaration of `int x` with external linkage), g2 (`static int x = 1;`), p (`int *p = &x;`). -/
def splitProg : Ast.Program :=
  { target := "x86_64-linux", composites := #[], enums := #[], strings := #[], functions := #[],
    globals := #[declInt "x", xInternal, pX] }

/-- The same entries, the internal one first. -/
def splitProgRev : Ast.Program := { splitProg with globals := #[xInternal, declInt "x", pX] }

/-- The label `p`'s address word refers to, in the emitted unit. -/
def wordLabel (P : Ast.Program) : String :=
  match Lower.unit Target.x86_64_linux P with
  | .ok u => refLabel { debugLines := false, debugPrefixMap := [], unitTag := "u0", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic } (select (linearise u)) "x"
  | .error _ => "error"

/-- The C semantics resolves `x` by the first entry. -/
theorem resolve_first :
    ({ target := Target.x86_64_linux, units := [splitProg], profile := fun _ => C.Profile.base } : C.Linked).resolve 0 "x" =
      ({ target := Target.x86_64_linux, units := [splitProg], profile := fun _ => C.Profile.base } : C.Linked).blockOf ⟨none, "x"⟩ ∧
    ({ target := Target.x86_64_linux, units := [splitProgRev], profile := fun _ => C.Profile.base } : C.Linked).resolve 0 "x" =
      ({ target := Target.x86_64_linux, units := [splitProgRev], profile := fun _ => C.Profile.base } : C.Linked).blockOf ⟨some 0, "x"⟩ := by
  decide

/-- The address word's label agrees: the external `x` in the first unit,
the unit's internal `x` in the second. -/
theorem refLabel_first : wordLabel splitProg = "x" ∧ wordLabel splitProgRev = "u0.x" := by
  decide

end VerifiedCC.Backend.X64.RefLabelTests
