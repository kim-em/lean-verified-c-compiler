/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Deferred stores: a redex with no immediate step has none

`Red.defer` steps a redex wherever one of the other rules steps it to a
value, leaving the store pending; `Red.pendLift` steps a node one of
whose operands has a pending store. So a redex whose operands are
evaluated (none pending), with at most two operands (no held read,
`Red.compoundHeld`), has no step if it has none to an expression
without a pending store (`Red.noStep_of_imm`).
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C

theorem Red.noStep_of_imm {X : Ctx} {n ty kids m} (hk : ∀ k ∈ kids, k.done.isSome) (hl : kids.length ≤ 2)
    (h : ∀ r' m', Red X (.op n ty kids) m r' m' → (∀ st e, r' ≠ .pend st e) → False) :
    ¬ ∃ r' m', Red X (.op n ty kids) m r' m' := by
  rintro ⟨r', m', hr⟩
  by_cases hp : ∃ st e, r' = .pend st e
  · cases hr with
    | defer _ _ hi => exact h _ _ hi (fun _ _ h => by cases h)
    | pendLift _ hi => simpa [RExpr.done] using hk _ (List.mem_of_getElem? hi)
    | compoundHeld => simp at hl
    | logAndL | logOrL => obtain ⟨_, _, hp⟩ := hp; split at hp <;> cases hp
    | _ => obtain ⟨_, _, hp⟩ := hp; cases hp
  · exact h _ _ hr fun st e he => hp ⟨st, e, he⟩

end VerifiedCC.Proof.CStep
