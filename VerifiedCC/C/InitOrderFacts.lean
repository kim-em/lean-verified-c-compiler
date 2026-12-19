/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Short lists split around one element (for the initialiser-order tests)

`Step.initEarly` and `Step.initSlotsEarly` name the store they evaluate
early by a split `pre ++ x :: post` of the remaining steps. The
semantics tests invert such a split for the short lists they use.
-/

namespace VerifiedCC.C.InitOrderFacts

theorem split_one {α : Type} {x y : α} {pre post : List α} (h : [x] = pre ++ y :: post) :
    pre = [] ∧ y = x ∧ post = [] := by
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.1.symm, h.2.symm⟩
  | cons p pre => simp at h

theorem split_two {α : Type} {x₁ x₂ y : α} {pre post : List α} (h : [x₁, x₂] = pre ++ y :: post) :
    (pre = [] ∧ y = x₁ ∧ post = [x₂]) ∨ (pre = [x₁] ∧ y = x₂ ∧ post = []) := by
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | cons p pre =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    obtain ⟨rfl, rfl, rfl⟩ := split_one h
    exact .inr ⟨rfl, rfl, rfl⟩

theorem split_three {α : Type} {x₁ x₂ x₃ y : α} {pre post : List α} (h : [x₁, x₂, x₃] = pre ++ y :: post) :
    (pre = [] ∧ y = x₁ ∧ post = [x₂, x₃]) ∨ (pre = [x₁] ∧ y = x₂ ∧ post = [x₃]) ∨
      (pre = [x₁, x₂] ∧ y = x₃ ∧ post = []) := by
  cases pre with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    exact .inl ⟨rfl, h.1.symm, h.2.symm⟩
  | cons p pre =>
    simp only [List.cons_append, List.cons.injEq] at h
    obtain ⟨rfl, h⟩ := h
    rcases split_two h with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact .inr (.inl ⟨rfl, rfl, rfl⟩)
    · exact .inr (.inr ⟨rfl, rfl, rfl⟩)

end VerifiedCC.C.InitOrderFacts
