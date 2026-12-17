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
  | .pend _ e => e.holes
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
  | pend _ ih => simpa [RExpr.holes] using ih

/-- A position found by `Plug` can be filled with anything. -/
theorem _root_.VerifiedCC.C.Plug.replug {e r r' e' : RExpr} (h : Plug e r r' e') (r'' : RExpr) : ∃ e'', Plug e r r'' e'' := by
  induction h with
  | here => exact ⟨_, .here⟩
  | kid hk _ ih => obtain ⟨k'', hk''⟩ := ih; exact ⟨_, .kid hk hk''⟩
  | seqd _ ih => obtain ⟨e'', h''⟩ := ih; exact ⟨_, .seqd h''⟩
  | pend _ ih => obtain ⟨e'', h''⟩ := ih; exact ⟨_, .pend h''⟩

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
  | .pend st e, h => by
    obtain ⟨fp, hfp⟩ := hole_plug e (by simpa [RExpr.holes] using h)
    exact ⟨fp, fun x => by obtain ⟨e', he'⟩ := hfp x; exact ⟨_, .pend he'⟩⟩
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
  | pend _ ih => simpa [RExpr.holes] using ih

/-- A `Plug` into an expression with no hole takes out no hole. -/
theorem _root_.VerifiedCC.C.Plug.holes_zero {e r r' e' : RExpr} (h : Plug e r r' e') (he : e.holes = 0) :
    r.holes = 0 := by
  have := h.holes_le; omega


/-! ### `PlugRet` -/

/-- A position found by `Plug` is one for `PlugRet` too. -/
theorem _root_.VerifiedCC.C.Plug.plugRet {e r r' e' : RExpr} (h : Plug e r r' e') : ∃ e'', PlugRet e r r' e'' := by
  induction h with
  | here => exact ⟨_, .here⟩
  | kid hk _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .kid hk h⟩
  | seqd _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .seqd h⟩
  | pend _ ih => obtain ⟨_, h⟩ := ih; exact ⟨_, .pend h⟩

/-- A position found by `Plug` is one for `PlugRed` too. -/
theorem _root_.VerifiedCC.C.Plug.plugRed {e r r' e' : RExpr} (h : Plug e r r' e') : ∃ e'', PlugRed e r r' e'' := by
  unfold PlugRed
  split
  · exact h.plugRet
  · exact ⟨_, h⟩

/-- `PlugRet` takes out `r` and puts in `r'`, as `Plug` does. -/
theorem _root_.VerifiedCC.C.PlugRet.holes {e r r' e' : RExpr} (h : PlugRet e r r' e') :
    e'.holes + r.holes = e.holes + r'.holes := by
  induction h with
  | here => omega
  | @kid n ty kids i k r r' k' hk _ ih =>
    simp only [RExpr.holes]
    have := holesL_set kids i k k' hk
    omega
  | seqd _ ih => simpa [RExpr.holes] using ih
  | pend _ ih => simpa [RExpr.holes] using ih

mutual
/-- Two runtime expressions that differ at most in the footprints of
the first operands of sequenced operators (`.seqd`), as a `Plug` and a
`PlugRet` at the same position do (`PlugRet.plug`). -/
inductive SeqEq : RExpr → RExpr → Prop
  | src {e} : SeqEq (.src e) (.src e)
  | val {v fp} : SeqEq (.val v fp) (.val v fp)
  | loc {p fp} : SeqEq (.loc p fp) (.loc p fp)
  | hole {fp} : SeqEq (.hole fp) (.hole fp)
  | op {n ty ks ks'} : SeqEqL ks ks' → SeqEq (.op n ty ks) (.op n ty ks')
  | seqd {n ty fp fp' e e'} : SeqEq e e' → SeqEq (.seqd n ty fp e) (.seqd n ty fp' e')
  | pend {st e e'} : SeqEq e e' → SeqEq (.pend st e) (.pend st e')

/-- `SeqEq`, operand by operand. -/
inductive SeqEqL : List RExpr → List RExpr → Prop
  | nil : SeqEqL [] []
  | cons {k k' ks ks'} : SeqEq k k' → SeqEqL ks ks' → SeqEqL (k :: ks) (k' :: ks')
end

mutual
theorem SeqEq.refl : ∀ e : RExpr, SeqEq e e
  | .src _ => .src
  | .val _ _ => .val
  | .loc _ _ => .loc
  | .hole _ => .hole
  | .op _ _ ks => .op (SeqEqL.refl ks)
  | .seqd _ _ _ r => .seqd (SeqEq.refl r)
  | .pend _ e => .pend (SeqEq.refl e)

theorem SeqEqL.refl : ∀ ks : List RExpr, SeqEqL ks ks
  | [] => .nil
  | k :: ks => .cons (SeqEq.refl k) (SeqEqL.refl ks)
end

theorem SeqEqL.set : ∀ {ks : List RExpr} {i : Nat} {k k₁ k₂ : RExpr}, ks[i]? = some k → SeqEq k₁ k₂ →
    SeqEqL (ks.set i k₁) (ks.set i k₂)
  | [], _, _, _, _, h, _ => by cases h
  | _ :: ks, 0, _, _, _, _, h => .cons h (SeqEqL.refl ks)
  | x :: _, i + 1, _, _, _, hk, h => .cons (SeqEq.refl x) (SeqEqL.set (by simpa using hk) h)

/-- **A `PlugRet` is a `Plug` up to `SeqEq`.** -/
theorem _root_.VerifiedCC.C.PlugRet.plug {e r r' e' : RExpr} (h : PlugRet e r r' e') :
    ∃ e₁, Plug e r r' e₁ ∧ SeqEq e₁ e' := by
  induction h with
  | here => exact ⟨_, .here, SeqEq.refl _⟩
  | kid hk _ ih => obtain ⟨_, hp, hs⟩ := ih; exact ⟨_, .kid hk hp, .op (SeqEqL.set hk hs)⟩
  | seqd _ ih => obtain ⟨_, hp, hs⟩ := ih; exact ⟨_, .seqd hp, .seqd hs⟩
  | pend _ ih => obtain ⟨_, hp, hs⟩ := ih; exact ⟨_, .pend hp, .pend hs⟩

/-- **A `Plug` is a `PlugRet` up to `SeqEq`.** -/
theorem _root_.VerifiedCC.C.Plug.plugRetEq {e r r' e' : RExpr} (h : Plug e r r' e') :
    ∃ e₁, PlugRet e r r' e₁ ∧ SeqEq e' e₁ := by
  induction h with
  | here => exact ⟨_, .here, SeqEq.refl _⟩
  | kid hk _ ih => obtain ⟨_, hp, hs⟩ := ih; exact ⟨_, .kid hk hp, .op (SeqEqL.set hk hs)⟩
  | seqd _ ih => obtain ⟨_, hp, hs⟩ := ih; exact ⟨_, .seqd hp, .seqd hs⟩
  | pend _ ih => obtain ⟨_, hp, hs⟩ := ih; exact ⟨_, .pend hp, .pend hs⟩

/-- `PlugRet` is transitive: a position inside the subexpression at a
position. -/
theorem _root_.VerifiedCC.C.PlugRet.trans {e x y e' r r' : RExpr} (h₁ : PlugRet e x y e') (h₂ : PlugRet x r r' y) :
    PlugRet e r r' e' := by
  induction h₁ with
  | here => exact h₂
  | kid hk _ ih => exact .kid hk (ih h₂)
  | seqd _ ih => exact .seqd (ih h₂)
  | pend _ ih => exact .pend (ih h₂)

/-- `PlugRed` takes out `r` and puts in `r'`, as `Plug` does. -/
theorem _root_.VerifiedCC.C.PlugRed.holes {e r r' e' : RExpr} (h : PlugRed e r r' e') :
    e'.holes + r.holes = e.holes + r'.holes := by
  unfold PlugRed at h
  split at h
  · exact h.holes
  · exact h.holes

/-- A `PlugRed` into an expression with no hole takes out no hole. -/
theorem _root_.VerifiedCC.C.PlugRed.holes_zero {e r r' e' : RExpr} (h : PlugRed e r r' e') (he : e.holes = 0) :
    r.holes = 0 := by
  unfold PlugRed at h
  split at h
  · obtain ⟨_, hp, -⟩ := h.plug; exact hp.holes_zero he
  · exact h.holes_zero he

end VerifiedCC.Proof.CStep
