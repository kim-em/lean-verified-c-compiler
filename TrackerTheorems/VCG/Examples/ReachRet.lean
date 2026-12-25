/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachVCG

/-! Regression: `return 7;` on `Reach` to an open specification's return
continuation (`OpenSpec`'s shape, with the unit): `c_vcg` takes the
`return` by `reach_ret`, and `c_reach_ret` hands the `.ret` state to the
continuation by `reach_retSpec`, the function and unit from the
activation's start. -/

namespace VerifiedCC.Logic.VCG.Examples

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast TrackerTheorems.Run

example {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K)
    {u : Nat} {d : FunctionDecl} {b : FunctionBody} {xs : List String} {c n : Nat} {σ : List Slot}
    {m₀ M : Mem} (hF : Fr L m₀ (bindFrom (Act.start u d b) xs c) [⟨c, n, σ⟩] M) {stk : List Frame}
    {log : List Event} {l : SrcPos}
    (hk : ∀ (k : Cont) (m₂ : Mem) (a' : Act), I (.ret (.int 7) k a' stk m₂, log) → a'.fn = d → a'.unit = u →
      Keeps m₀ (m₂.freeAll k.scopes) → MemOK (m₂.freeAll k.scopes) →
      Reach (openLTS L E) I W Q (.ret (.int 7) k a' stk m₂, log))
    (hI : I (.stmt (.ret (some (.mk (.intConst 7) (.mk (.int .int) {} none) .rvalue l)))
      (.endBlock (List.range' c n) .stop) (bindFrom (Act.start u d b) xs c) stk M, log)) :
    Reach (openLTS L E) I W Q (.stmt (.ret (some (.mk (.intConst 7) (.mk (.int .int) {} none) .rvalue l)))
      (.endBlock (List.range' c n) .stop) (bindFrom (Act.start u d b) xs c) stk M, log) := by
  c_vcg
  c_reach_ret hk
  rfl

end VerifiedCC.Logic.VCG.Examples
