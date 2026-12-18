/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Shape
import TrackerTheorems.Logic.Measure

/-!
# A function designator

The function designator of a direct call, `f` decayed to a pointer
(C17 6.3.2.1p4), as it is evaluated (`FnF`): the source, the decay node
with the name not yet resolved or resolved, and the pointer.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- The forms of the designator `fe` (the decay of the variable `v`) as
it is evaluated, `v` designating the block `b`. -/
inductive FnF (X : Ctx) (m : Mem) (v : Ast.Expr) (cst fe : Bool) (pT : QualType) (cat : ValueCat) (l : SrcPos)
    (b : BlockId) : RExpr → Prop
  | src : FnF X m v cst fe pT cat l b (.src (.mk (.conv .functionDecay v cst fe) pT cat l))
  | op {k} : PE X m v k → FnF X m v cst fe pT cat l b (.op (.conv .functionDecay v cst fe) pT [k])
  | val : FnF X m v cst fe pT cat l b (.val (.ptr (.blk b 0)) [])

section
variable {X : Ctx} {m m' : Mem} {r : VarRef} {t : QualType} {lv : SrcPos} {cst fe : Bool} {pT : QualType}
  {cat : ValueCat} {l : SrcPos} {b : BlockId}

theorem red_decay_src {x : RExpr}
    (h : Red X (.src (.mk (.conv .functionDecay (.mk (.var r) t .lvalue lv) cst fe) pT cat l)) m x m') :
    x = .op (.conv .functionDecay (.mk (.var r) t .lvalue lv) cst fe) pT [.src (.mk (.var r) t .lvalue lv)] ∧ m' = m := by
  cases h <;> simp_all [kidsOf, vmKids]

theorem red_decay_op {k x : RExpr} (hk : PE X m (.mk (.var r) t .lvalue lv) k)
    (h : Red X (.op (.conv .functionDecay (.mk (.var r) t .lvalue lv) cst fe) pT [k]) m x m') :
    ∃ b', refBlock X r = some b' ∧ k = .loc (.blk b' 0) [] ∧ x = .val (.ptr (.blk b' 0)) [] ∧ m' = m := by
  rcases hk.var_cases with rfl | ⟨b', hb, rfl⟩
  · cases h with
    | pendLift _ hi => rcases List.getElem?_eq_some_iff.mp hi with ⟨hlt, hget⟩; simp at hlt; subst hlt; simp at hget
  · cases h with
    | funDecay => exact ⟨b', hb, rfl, rfl, rfl⟩
    | defer => simp_all [storeLhs]
    | pendLift _ hi => rcases List.getElem?_eq_some_iff.mp hi with ⟨hlt, hget⟩; simp at hlt; subst hlt; simp at hget
end

end VerifiedCC.Logic
