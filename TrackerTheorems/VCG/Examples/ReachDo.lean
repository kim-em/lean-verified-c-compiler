/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachVCG

/-! Regression: `do { } while (0);` by `c_enter` on `Reach`: `reach_doWhile`
enters the body, `reach_nullDo` tests at its end, and the false test
leaves the loop; then one pass whose body writes the tested slot and
whose nonzero test goes back to the loop's head. -/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K)
    {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} (hF : Fr L m₀ A S M) {k : Cont} {stk : List Frame}
    {log : List Event} {l : SrcPos}
    (hI : I (.stmt (.doWhile .null (.mk (.intConst 0) (.mk (.int .int) {} none) .rvalue l)) k A stk M, log))
    (hc : I (.stmt .null k A stk M, log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (.doWhile .null (.mk (.intConst 0) (.mk (.int .int) {} none) .rvalue l)) k A stk M, log) := by
  c_enter
  exact hc ‹_›

/-- The `int` type and a read of the `int` local `x`. -/
abbrev rdoI : QualType := .mk (.int .int) {} none
abbrev rdoX (l : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "x")) rdoI .lvalue l) false false []) rdoI .rvalue l

/-- **`do { x = 1; } while (x);`, one pass** (C17 6.8.5.2p1): the body
writes the tested slot, the test reads the written memory, and its nonzero
branch goes back to the loop's head (`hloop`). -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K)
    {m₀ : Mem} {A : Act} {M : Mem} {c bx : BlockId}
    (hF : Fr L m₀ A [⟨c, 1, [⟨"x", bx, .int 4 true 4, .int 0⟩]⟩] M)
    (hlo : LayOK L A rdoI (.int 4 true 4)) (hK : ∀ b, K b → b < m₀.next)
    {k : Cont} {stk : List Frame} {log : List Event} {l : SrcPos}
    (hI : I (.stmt (.doWhile (.expr (.mk (.assign (.mk (.var (.local "x")) rdoI .lvalue l)
      (.mk (.intConst 1) rdoI .rvalue l)) rdoI .rvalue l)) (rdoX l)) k A stk M, log))
    (hloop : ∀ M', Fr L m₀ A [⟨c, 1, [⟨"x", bx, .int 4 true 4, .int 1⟩]⟩] M' →
      I (.stmt (.doWhile (.expr (.mk (.assign (.mk (.var (.local "x")) rdoI .lvalue l)
        (.mk (.intConst 1) rdoI .rvalue l)) rdoI .rvalue l)) (rdoX l)) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (.doWhile (.expr (.mk (.assign (.mk (.var (.local "x")) rdoI .lvalue l)
        (.mk (.intConst 1) rdoI .rvalue l)) rdoI .rvalue l)) (rdoX l)) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.doWhile (.expr (.mk (.assign (.mk (.var (.local "x")) rdoI .lvalue l)
      (.mk (.intConst 1) rdoI .rvalue l)) rdoI .rvalue l)) (rdoX l)) k A stk M, log) :=
  reach_doWhile hIK hI fun hI₁ =>
    reach_vcg_assign hIK hF rfl rfl hlo (v := 1) (by c_val) (by decide) hK hI₁ fun M' hF' _ hI' =>
      reach_nullDo hIK (x := 1) (by c_val) hI' (fun _ hI'' => hloop M' hF' hI'') (fun h => absurd h (by decide))

/-- The body `{ x = 1; }` as a compound statement. -/
abbrev rdoBody (l : SrcPos) : Stmt :=
  .block #[] #[.expr (.mk (.assign (.mk (.var (.local "x")) rdoI .lvalue l) (.mk (.intConst 1) rdoI .rvalue l)) rdoI .rvalue l)]

/-- **`do { x = 1; } while (x);` by the tactics** (C17 6.8.2, 6.8.5.2p1):
`c_enter` enters the loop, `c_vcg` runs the block (entry, the assignment,
the block's end) to the test, which reads the written slot, and its
nonzero branch goes back to the loop's head. -/
example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K)
    {m₀ : Mem} {A : Act} {M : Mem} {c bx : BlockId}
    (hF : Fr L m₀ A [⟨c, 1, [⟨"x", bx, .int 4 true 4, .int 0⟩]⟩] M)
    (hlo : LayOK L A rdoI (.int 4 true 4)) (hK : ∀ b, K b → b < m₀.next)
    {k : Cont} {stk : List Frame} {log : List Event} {l : SrcPos}
    (hI : I (.stmt (.doWhile (rdoBody l) (rdoX l)) k A stk M, log))
    (hloop : ∀ M', Fr L m₀ A [⟨c, 1, [⟨"x", bx, .int 4 true 4, .int 1⟩]⟩] M' →
      I (.stmt (.doWhile (rdoBody l) (rdoX l)) k A stk M', log) →
      Reach (openLTS L E) I W Q (.stmt (.doWhile (rdoBody l) (rdoX l)) k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.doWhile (rdoBody l) (rdoX l)) k A stk M, log) := by
  c_enter
  c_vcg
  exact hloop _ ‹_› ‹_›

end VerifiedCC.Logic.VCG.Examples
