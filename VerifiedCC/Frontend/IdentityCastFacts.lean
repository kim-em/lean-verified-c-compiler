/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Typed

/-!
# What an identity pointer cast is

`Slice.identityPtrCast` (#808) admits a `cast` of a pointer of the slice
to its own type. `identityPtrCast_spec` gives what the proofs take from
it: the kind is `cast`, the operand's type is a pointer of the slice,
the result's slice type is the operand's, and the two types are
compatible (`C.tyCompat`, the premise of `C.Conv.castPtr`).
-/

namespace VerifiedCC.Frontend

open LeanCFrontend LeanCFrontend.Ast

theorem identityPtrCast_spec {k : ConvKind} {s d : QualType} (h : Slice.identityPtrCast k s d = true) :
    k = .cast ∧ (∃ τ, Slice.QualType.slice? s = some (.ptr τ)) ∧
      Slice.QualType.slice? d = Slice.QualType.slice? s ∧ C.tyCompat s.ty d.ty = true := by
  unfold Slice.identityPtrCast at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hk, hp⟩, hid⟩, hc⟩ := h
  refine ⟨by cases k <;> first | rfl | exact absurd hk (by decide), ?_, ?_, hc⟩
  · revert hp
    generalize Slice.QualType.slice? s = o
    rcases o with _ | t
    · simp
    · cases t <;> simp
  · unfold Slice.identityConv at hid
    revert hid
    generalize Slice.QualType.slice? s = o₁
    generalize Slice.QualType.slice? d = o₂
    rcases o₁ with _ | a <;> rcases o₂ with _ | b <;> simp
    intro h; exact h.symm

/-- An identity pointer cast is not of a pointer to a function (fn-ptr
F3a). -/
theorem identityPtrCast_notFn {k : ConvKind} {s d : QualType} (h : Slice.identityPtrCast k s d = true) :
    ∀ r ps, Slice.QualType.slice? s ≠ some (.ptr (.fn r ps)) := by
  intro r ps hs
  unfold Slice.identityPtrCast at h
  rw [hs] at h
  simp at h

/-- An identity pointer cast is never of another kind than `cast`. -/
theorem identityPtrCast_cast {k : ConvKind} {s d : QualType} (hk : k ≠ .cast) :
    Slice.identityPtrCast k s d = false := by
  unfold Slice.identityPtrCast
  cases k <;> first | exact absurd rfl hk | rfl

/-- An identity pointer cast's result type is a slice type. -/
theorem identityPtrCast_none {k : ConvKind} {s d : QualType} (h : Slice.QualType.slice? d = none) :
    Slice.identityPtrCast k s d = false := by
  unfold Slice.identityPtrCast Slice.identityConv
  rw [h]
  cases Slice.QualType.slice? s <;> simp

end VerifiedCC.Frontend
