/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AssignCS

/-!
# A conditional assigned to an integer variable, by `c_vcg`

Regressions for `VCG/AssignCS.lean`, the expressions as the frontend gives
them: nauty's `save = (allsamelevel > eqlev_canon ? allsamelevel-1 : eqlev_canon);`
(nauty.c:1051) on slots `x`, `y`, `z`, with both branches taken, and a
pure right operand, still closed.
-/

namespace VerifiedCC.Logic.VCG.Examples.AssignCSEx

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

abbrev intT : QualType := .mk (.int .int) {} none

/-- A read of the integer variable `x`. -/
abbrev rd (x : String) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) intT .lvalue default) false false []) intT .rvalue default

abbrev lv (x : String) : Ast.Expr := .mk (.var (.local x)) intT .lvalue default

/-- `y > z ? y - 1 : z`. -/
abbrev rhsE : Ast.Expr :=
  .mk (.cond (.mk (.cmp .gt (.signed 32) (rd "y") (rd "z") false) intT .rvalue default)
    (.mk (.arith .sub (.signed 32) (rd "y") (.mk (.intConst 1) intT .rvalue default) false) intT .rvalue default)
    (rd "z")) intT .rvalue default

abbrev asgS (x : String) (e : Ast.Expr) : Stmt := .expr (.mk (.assign (lv x) e) intT .rvalue default)

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`x = (y > z ? y - 1 : z);`**, `y = 5`, `z = 3`: `x` is `4`. -/
example (hIK : IKeep I K) (hF : Fr L m₀ A S M) {sx sy sz : Slot} (hx : look S "x" = some sx)
    (hy : look S "y" = some sy) (hz : look S "z" = some sz) (hlx : sx.lay = .int 4 true 4)
    (hly : sy.lay = .int 4 true 4) (hlz : sz.lay = .int 4 true 4) (hvy : sy.v = .int 5) (hvz : sz.v = .int 3)
    (hlo : LayOK L A intT (.int 4 true 4)) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (asgS "x" rhsE) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd S "x" (.int 4)) M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (asgS "x" rhsE) k A stk M, log) := by
  c_vcg
  exact h _ ‹_› ‹_›

/-- `y = 2`, `z = 3`: the `else` branch, `x` is `3`. -/
example (hIK : IKeep I K) (hF : Fr L m₀ A S M) {sx sy sz : Slot} (hx : look S "x" = some sx)
    (hy : look S "y" = some sy) (hz : look S "z" = some sz) (hlx : sx.lay = .int 4 true 4)
    (hly : sy.lay = .int 4 true 4) (hlz : sz.lay = .int 4 true 4) (hvy : sy.v = .int 2) (hvz : sz.v = .int 3)
    (hlo : LayOK L A intT (.int 4 true 4)) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (asgS "x" rhsE) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd S "x" (.int 3)) M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (asgS "x" rhsE) k A stk M, log) := by
  c_vcg
  exact h _ ‹_› ‹_›

/-- A pure right operand, `x = y - 1;`: still closed with the new rule
tagged. -/
example (hIK : IKeep I K) (hF : Fr L m₀ A S M) {sx sy : Slot} (hx : look S "x" = some sx)
    (hy : look S "y" = some sy) (hlx : sx.lay = .int 4 true 4) (hly : sy.lay = .int 4 true 4)
    (hvy : sy.v = .int 5) (hlo : LayOK L A intT (.int 4 true 4)) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (asgS "x" (.mk (.arith .sub (.signed 32) (rd "y") (.mk (.intConst 1) intT .rvalue default) false)
      intT .rvalue default)) k A stk M, log))
    (h : ∀ M', Fr L m₀ A (upd S "x" (.int 4)) M' → I (.stmt .null k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (asgS "x" (.mk (.arith .sub (.signed 32) (rd "y")
      (.mk (.intConst 1) intT .rvalue default) false) intT .rvalue default)) k A stk M, log) := by
  c_vcg
  exact h _ ‹_› ‹_›

end

end VerifiedCC.Logic.VCG.Examples.AssignCSEx
