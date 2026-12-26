/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachVCG

/-! Regression: `do { } while (0);` by `c_enter` on `Reach`: `reach_doWhile`
enters the body, `reach_nullDo` tests at its end, and the false test
leaves the loop. -/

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

end VerifiedCC.Logic.VCG.Examples
