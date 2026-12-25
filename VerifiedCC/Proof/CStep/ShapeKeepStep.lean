/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.ShapeKeep

/-!
# Every step keeps the blocks' alignment, kind, size and declared type

`shapeKeep_step`: when both a step's source and its target have a memory
(`memOf`; a final state such as `.halted` has none), the target's keeps
the shape (`ShapeKeep`) of the source's: the blocks below the source's
`next` keep their alignment, kind, size and declared type.
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem

/-! ### Steps -/

/-- The memory of a state (`emit`'s inner state's), if it has one. -/
def memOf : State → Option Mem
  | .stmt _ _ _ _ m | .expr _ _ _ _ _ m | .ret _ _ _ _ m | .wait _ m => some m
  | .emit _ s => memOf s
  | .wrong | .envWrong | .halted | .trapped | .refused => none

theorem shk_callStep {L : Linked} {E : EnvSpec} {log e c k a stk m l s}
    (h : CallStep L E log e c k a stk m l s) : ∀ m', memOf s = some m' → ShapeKeep m m' := by
  intro m' hm'
  cases h
  all_goals simp only [memOf, Option.some.injEq, reduceCtorEq] at hm'
  all_goals (try subst hm')
  all_goals shk_sat
  all_goals first
    | shk_close
    -- `externalMem`: the result object, allocated since `m`, updated.
    | ((repeat shk_one)
       refine shk_update_fresh ?_ ?_
       · shk_close
       · have hb := shk_alloc_snd (by assumption)
         rw [hb]; apply ShapeKeep.next_le; shk_close)

/-- **Every step keeps the alignment, kind, size and declared type of the blocks below the
source's `next`**, when both states have a memory. -/
theorem shapeKeep_step {L : Linked} {E : EnvSpec} {log s l s'} (h : Step L E log s l s') :
    ∀ m m', memOf s = some m → memOf s' = some m' → ShapeKeep m m' := by
  intro m m' hm hm'
  cases h
  case call =>
    simp only [memOf, Option.some.injEq] at hm; subst hm
    exact shk_callStep (by assumption) m' hm'
  all_goals simp only [memOf, Option.some.injEq, reduceCtorEq] at hm hm'
  all_goals (try (split at hm' <;> simp only [memOf, Option.some.injEq] at hm'))
  all_goals (try (rw [hm] at hm'; cases hm'; exact ShapeKeep.refl _))
  all_goals (try subst hm)
  all_goals (try subst hm')
  all_goals shk_sat
  all_goals shk_close

end VerifiedCC.Proof.CStep
