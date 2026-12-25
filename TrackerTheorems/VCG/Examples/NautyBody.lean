/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Tactic
import TrackerTheorems.NautyCanonIO.Program

/-! Regression: `c_body` on `nauty()` (nauty.c), whose double constant
(nauty.c:328) is a bit vector literal: kept as `BitVec.ofNat`, its
`Fin` bound proof not unfolded. -/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.NautyCanonIO

/-- `nauty()`'s body. -/
def nautyBody : FunctionBody :=
  ((nauty.functions.toList.find? (·.symbol == "nauty")).get!).body.get!

c_body nyB := nautyBody.body

/-! Regression: an entry's `ParamsOK` by `c_side` over a closed
`b.params.toList` of a large unit (naugraph.c) with a typedef'd integer
parameter (`boolean digraph` of `isautom`): `IntParam.x86'` takes any
written name, and a runtime exception of one alternative (the recursion
depth reached unfolding the unit) is its failure only (`c_first`). -/

/-- `isautom`'s declaration (naugraph.c). -/
def iaDecl : FunctionDecl := (naugraph.functions.toList.find? (·.symbol == "isautom")).get!

/-- `isautom`'s body. -/
def iaBody : FunctionBody := iaDecl.body.get!

example {L : Linked} {u b : Nat} (hT : L.target = .x86_64_linux) (gp pp : Ptr) :
    ∃ ls, ParamsOK L (bindFrom (Act.start u iaDecl iaBody) ["g", "perm", "digraph", "m", "n"] b)
      iaBody.params.toList [.ptr gp, .ptr pp, .int 1, .int 3, .int 5] ls :=
  ⟨_, by c_side⟩

/-- `densenauty`'s declaration (naugraph.c). -/
def dnDecl : FunctionDecl := (naugraph.functions.toList.find? (·.symbol == "densenauty")).get!

/-- `densenauty`'s body, through a lookup like the nauty proofs' `fb`. -/
def dnBody : FunctionBody := dnDecl.body.getD iaBody

/-- Nine parameters, seven of them pointers (four to typedef-named types,
three `int *`). -/
example {L : Linked} {u b : Nat} (hT : L.target = .x86_64_linux) (p₁ p₂ p₃ p₄ p₅ p₆ p₇ : Ptr) :
    ∃ ls, ParamsOK L (bindFrom (Act.start u dnDecl dnBody)
        ["g", "lab", "ptn", "orbits", "options", "stats", "m", "n", "h"] b)
      dnBody.params.toList [.ptr p₁, .ptr p₂, .ptr p₃, .ptr p₄, .ptr p₅, .ptr p₆, .int 1, .int 7, .ptr p₇] ls :=
  ⟨_, by c_side⟩

end VerifiedCC.Logic.VCG.Examples
