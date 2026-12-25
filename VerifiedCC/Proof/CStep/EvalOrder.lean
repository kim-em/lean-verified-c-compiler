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

/-- `Red.noStep_of_imm` for any number of operands: a held read's steps
(`Red.compoundHeld`, `Red.vmCompoundHeld`) end in a value, never in a
pending store, so the bound on the operands is not needed (VLA PR
2c-ii-b: the three operands of `vmPtrCompoundAssign` with its element
size computed). -/
theorem Red.noStep_of_imm' {X : Ctx} {n ty kids m} (hk : ∀ k ∈ kids, k.done.isSome)
    (h : ∀ r' m', Red X (.op n ty kids) m r' m' → (∀ st e, r' ≠ .pend st e) → False) :
    ¬ ∃ r' m', Red X (.op n ty kids) m r' m' := by
  rintro ⟨r', m', hr⟩
  by_cases hp : ∃ st e, r' = .pend st e
  · cases hr with
    | defer _ _ hi => exact h _ _ hi (fun _ _ h => by cases h)
    | pendLift _ hi => simpa [RExpr.done] using hk _ (List.mem_of_getElem? hi)
    | logAndL | logOrL => obtain ⟨_, _, hp⟩ := hp; split at hp <;> cases hp
    | _ => obtain ⟨_, _, hp⟩ := hp; cases hp
  · exact h _ _ hr fun st e he => hp ⟨st, e, he⟩

/-! ### Read-modify-writes in progress (`RExpr.rmwOpen`, `Step.call`) -/

mutual
/-- A read-modify-write in progress is at a position (`Plug`). -/
theorem rmwOpen_pos : ∀ {e : RExpr}, e.rmwOpen = true → ∃ N, (∀ r', ∃ e', Plug e N r' e') ∧ N.rmwHere = true
  | .pend st e, h => by
    by_cases hs : st.rmw = true
    · exact ⟨_, fun _ => ⟨_, .here⟩, by simp [RExpr.rmwHere, hs]⟩
    · have he : e.rmwOpen = true := by simp_all [RExpr.rmwOpen]
      obtain ⟨N, hp, hn⟩ := rmwOpen_pos he
      exact ⟨N, fun r' => by obtain ⟨e', h'⟩ := hp r'; exact ⟨_, .pend h'⟩, hn⟩
  | .op n ty kids, h => by
    by_cases hh : heldRead n kids = true
    · exact ⟨_, fun _ => ⟨_, .here⟩, by simpa [RExpr.rmwHere] using hh⟩
    · have hk : rmwOpenList kids = true := by simp_all [RExpr.rmwOpen]
      obtain ⟨i, k, hi, N, hp, hn⟩ := rmwOpenList_pos hk
      exact ⟨N, fun r' => by obtain ⟨e', h'⟩ := hp r'; exact ⟨_, .kid hi h'⟩, hn⟩
  | .seqd n ty fp r, h => by
    obtain ⟨N, hp, hn⟩ := rmwOpen_pos (e := r) (by simpa [RExpr.rmwOpen] using h)
    exact ⟨N, fun r' => by obtain ⟨e', h'⟩ := hp r'; exact ⟨_, .seqd h'⟩, hn⟩
  | .src _, h | .val _ _, h | .loc _ _, h | .hole _, h => by simp [RExpr.rmwOpen] at h

theorem rmwOpenList_pos : ∀ {ks : List RExpr}, rmwOpenList ks = true →
    ∃ (i : Nat) (k : RExpr), ks[i]? = some k ∧ ∃ N, (∀ r', ∃ e', Plug k N r' e') ∧ N.rmwHere = true
  | [], h => by simp [rmwOpenList] at h
  | k :: ks, h => by
    by_cases hk : k.rmwOpen = true
    · exact ⟨0, k, rfl, rmwOpen_pos hk⟩
    · obtain ⟨i, k', hi, hN⟩ := rmwOpenList_pos (ks := ks) (by simp_all [rmwOpenList])
      exact ⟨i + 1, k', by simpa using hi, hN⟩
end

end VerifiedCC.Proof.CStep
