/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Typed
import VerifiedCC.Proof.Lower.SliceV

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

theorem identityPtrCast_spec {es : Array EnumInfo} {k : ConvKind} {s d : QualType} (h : Slice.identityPtrCast es k s d = true) :
    k = .cast ∧ (∃ τ, Slice.QualType.sliceV? es s = some (.ptr τ)) ∧
      Slice.QualType.sliceV? es d = Slice.QualType.sliceV? es s ∧ C.tyCompat s.ty d.ty = true := by
  unfold Slice.identityPtrCast at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨hk, hp⟩, hid⟩, hc⟩ := h
  refine ⟨by cases k <;> first | rfl | exact absurd hk (by decide), ?_, ?_, hc⟩
  · revert hp
    cases ho : Slice.QualType.sliceP? es s with
    | none => simp
    | some t =>
      have := Proof.Lower.sliceV_of_sliceP ho
      cases t <;> simp_all
  · unfold Slice.identityConv at hid
    revert hid
    cases h₁ : Slice.QualType.sliceP? es s <;> cases h₂ : Slice.QualType.sliceP? es d <;> simp
    intro h; subst h
    rw [Proof.Lower.sliceV_of_sliceP h₁, Proof.Lower.sliceV_of_sliceP h₂]

/-- An identity pointer cast is not of a pointer to a function (fn-ptr
F3a). -/
theorem identityPtrCast_notFn {es : Array EnumInfo} {k : ConvKind} {s d : QualType} (h : Slice.identityPtrCast es k s d = true) :
    ∀ r ps, Slice.QualType.sliceV? es s ≠ some (.ptr (.fn r ps)) := by
  intro r ps hs
  unfold Slice.identityPtrCast at h
  cases ho : Slice.QualType.sliceP? es s with
  | none => rw [ho] at h; simp at h
  | some t =>
    rw [Proof.Lower.sliceV_of_sliceP ho] at hs; cases hs
    rw [ho] at h; simp at h

/-- An identity pointer cast is never of another kind than `cast`. -/
theorem identityPtrCast_cast {es : Array EnumInfo} {k : ConvKind} {s d : QualType} (hk : k ≠ .cast) :
    Slice.identityPtrCast es k s d = false := by
  unfold Slice.identityPtrCast
  cases k <;> first | exact absurd rfl hk | rfl

/-- An identity pointer cast's result type is a slice type. -/
theorem identityPtrCast_none {es : Array EnumInfo} {k : ConvKind} {s d : QualType} (h : Slice.QualType.sliceV? es d = none) :
    Slice.identityPtrCast es k s d = false := by
  unfold Slice.identityPtrCast Slice.identityConv
  rw [Proof.Lower.sliceP_none h]
  cases Slice.QualType.sliceP? es s <;> simp

end VerifiedCC.Frontend
