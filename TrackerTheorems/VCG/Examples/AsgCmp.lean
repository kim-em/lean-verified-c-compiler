/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AsgCmpV

/-!
`reach_vcg_iteAsg` at the shape of nauty's
`if ((x = workset0 & g[lab[i]]) != 0)` (naugraph.c:422): `x` a `setword`
(`unsigned long`) local. The tree is the frontend's for that test (lean-cc's
AST record): the assignment's node, then `0` converted by the usual
arithmetic conversions. The right operand `e` and the side facts are
hypotheses; the point is that the rule's conclusion matches the frontend's
tree, and that the branch taken is the `then` branch exactly when the
value stored is nonzero.
-/

namespace VerifiedCC.Logic.VCG.Examples.AsgCmpEx

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none

/-- `(x = e) != 0`, with the frontend's node shape. -/
abbrev cond (e : Ast.Expr) (tX : QualType) (p : SrcPos) : Ast.Expr :=
  .mk (.cmp .ne (.unsigned 64) (.mk (.assign (.mk (.var (.local "x")) tX .lvalue p) e) tUL .rvalue p)
    (.mk (.conv .usualArith (.mk (.intConst 0) tI .rvalue p) false false []) tUL .rvalue p) false) tI .rvalue p

example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
    (hIK : IKeep I K) {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
    {p : SrcPos} {tX : QualType} (hF : Fr L m₀ A Sc M) {s : Slot} (hl : look Sc "x" = some s)
    (hlay : s.lay = .int 8 false 8) (hlo : LayOK L A tX (.int 8 false 8))
    {e : Ast.Expr} {v : Int} (hv : pureVal ⟨L, A⟩ M e = some v)
    (hR : pureVal ⟨L, A⟩ M (.mk (.conv .usualArith (.mk (.intConst 0) tI .rvalue p) false false []) tUL .rvalue p) =
      some 0)
    (hag : ∀ e₀, Sub e₀ (.mk (.conv .usualArith (.mk (.intConst 0) tI .rvalue p) false false []) tUL .rvalue p) →
      ValsAgree ⟨L, A⟩ (storeMem M s.b 8 v) M e₀)
    (hav : LoadsAvoid ⟨L, A⟩ M s.b (.mk (.conv .usualArith (.mk (.intConst 0) tI .rvalue p) false false []) tUL
      .rvalue p))
    (hK : ∀ b, K b → b < m₀.next) {tS eS : Stmt}
    (hI : I (.stmt (.ite (cond e tX p) tS eS) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd Sc "x" (.int (wrapInt false 8 v))) M' →
      I (.stmt (if v ≠ 0 then tS else eS) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (if v ≠ 0 then tS else eS) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.ite (cond e tX p) tS eS) k A stk M, log) := by
  refine reach_vcg_iteAsg hIK hF hl hlay hlo hv (by decide) hR hag hav rfl hK hI fun M' hF' hI' => ?_
  have e₁ : (cmpRes .ne v 0 ≠ 0) = (v ≠ 0) := by
    by_cases hz : v = 0 <;> simp [cmpRes, cmpNum, hz]
  simp only [e₁] at hI' ⊢
  exact h M' hF' hI'

end VerifiedCC.Logic.VCG.Examples.AsgCmpEx
