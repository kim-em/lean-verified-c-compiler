/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Evaluation contexts of the C semantics

Shared C-step helper lemmas about `Plug`: a position found by `Plug` can
be filled with anything (`Plug.replug`); the number of call holes of a
runtime expression (`RExpr.holes`) changes by what a `Plug` takes out
and puts in (`Plug.holes`); and a runtime expression with a hole has a
`Plug` position at it (`hole_plug`).
-/

namespace VerifiedCC.Proof.CStep

open VerifiedCC.C

mutual
/-- The number of call holes in a runtime expression. -/
def _root_.VerifiedCC.C.RExpr.holes : RExpr → Nat
  | .hole _ => 1
  | .op _ _ ks => holesL ks
  | .seqd _ _ _ r => r.holes
  | .src _ | .val _ _ | .loc _ _ => 0

/-- The number of call holes in a list of runtime expressions. -/
def holesL : List RExpr → Nat
  | [] => 0
  | k :: ks => k.holes + holesL ks
end

theorem holesL_set : ∀ (ks : List RExpr) (i : Nat) (k k' : RExpr), ks[i]? = some k →
    holesL (ks.set i k') + k.holes = holesL ks + k'.holes
  | [], _, _, _, h => by cases h
  | x :: ks, 0, k, k', h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h
    simp only [List.set_cons_zero, holesL]; omega
  | x :: ks, i + 1, k, k', h => by
    simp only [List.getElem?_cons_succ] at h
    have := holesL_set ks i k k' h
    simp only [List.set_cons_succ, holesL]; omega

/-- `Plug` takes out `r` and puts in `r'`. -/
theorem _root_.VerifiedCC.C.Plug.holes {e r r' e' : RExpr} (h : Plug e r r' e') : e'.holes + r.holes = e.holes + r'.holes := by
  induction h with
  | here => omega
  | @kid n ty kids i k r r' k' hk _ ih =>
    simp only [RExpr.holes]
    have := holesL_set kids i k k' hk
    omega
  | seqd _ ih => simpa [RExpr.holes] using ih

/-- A position found by `Plug` can be filled with anything. -/
theorem _root_.VerifiedCC.C.Plug.replug {e r r' e' : RExpr} (h : Plug e r r' e') (r'' : RExpr) : ∃ e'', Plug e r r'' e'' := by
  induction h with
  | here => exact ⟨_, .here⟩
  | kid hk _ ih => obtain ⟨k'', hk''⟩ := ih; exact ⟨_, .kid hk hk''⟩
  | seqd _ ih => obtain ⟨e'', h''⟩ := ih; exact ⟨_, .seqd h''⟩

theorem holesL_pos : ∀ (ks : List RExpr), holesL ks ≠ 0 → ∃ (i : Nat) (k : RExpr), ks[i]? = some k ∧ k.holes ≠ 0
  | [], h => absurd rfl h
  | k :: ks, h => by
    by_cases hk : k.holes = 0
    · obtain ⟨i, k', hi, hk'⟩ := holesL_pos ks (by simp only [holesL] at h; omega)
      exact ⟨i + 1, k', by simp only [List.getElem?_cons_succ]; exact hi, hk'⟩
    · exact ⟨0, k, rfl, hk⟩

/-- An expression with a hole has a `Plug` position at a hole. -/
theorem hole_plug : ∀ (e : RExpr), e.holes ≠ 0 → ∃ fp, ∀ x, ∃ e', Plug e (.hole fp) x e'
  | .hole fp, _ => ⟨fp, fun _ => ⟨_, .here⟩⟩
  | .op n ty ks, h => by
    obtain ⟨i, k, hi, hk⟩ := holesL_pos ks (by simpa [RExpr.holes] using h)
    have : sizeOf k < 1 + sizeOf n + sizeOf ty + sizeOf ks := by
      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hi)
      omega
    obtain ⟨fp, hfp⟩ := hole_plug k hk
    exact ⟨fp, fun x => by obtain ⟨k', hk'⟩ := hfp x; exact ⟨_, .kid hi hk'⟩⟩
  | .seqd n ty fp' r, h => by
    obtain ⟨fp, hfp⟩ := hole_plug r (by simpa [RExpr.holes] using h)
    exact ⟨fp, fun x => by obtain ⟨r', hr'⟩ := hfp x; exact ⟨_, .seqd hr'⟩⟩
  | .src _, h | .val _ _, h | .loc _ _, h => absurd rfl h
termination_by e => sizeOf e

theorem holes_le_holesL : ∀ (ks : List RExpr) (i : Nat) (k : RExpr), ks[i]? = some k → k.holes ≤ holesL ks
  | [], _, _, h => by cases h
  | x :: ks, 0, k, h => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; simp only [holesL]; omega
  | x :: ks, i + 1, k, h => by
    simp only [List.getElem?_cons_succ] at h
    have := holes_le_holesL ks i k h
    simp only [holesL]; omega

/-- What `Plug` takes out has at most the holes of the whole. -/
theorem _root_.VerifiedCC.C.Plug.holes_le {e r r' e' : RExpr} (h : Plug e r r' e') : r.holes ≤ e.holes := by
  induction h with
  | here => exact Nat.le_refl _
  | kid hk _ ih => simp only [RExpr.holes]; exact Nat.le_trans ih (holes_le_holesL _ _ _ hk)
  | seqd _ ih => simpa [RExpr.holes] using ih

/-- A `Plug` into an expression with no hole takes out no hole. -/
theorem _root_.VerifiedCC.C.Plug.holes_zero {e r r' e' : RExpr} (h : Plug e r r' e') (he : e.holes = 0) :
    r.holes = 0 := by
  have := h.holes_le; omega

end VerifiedCC.Proof.CStep
