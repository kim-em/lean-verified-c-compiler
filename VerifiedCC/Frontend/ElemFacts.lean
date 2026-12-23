/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Slice

/-!
# The array case of the element types (arrays-of-structures unblocker)

`Slice.QualType.elem?`, `elemV?` and `vmElem?` have, since the
arrays-of-structures unblocker, a case of their own for an array of
structures or unions (`Ty.arr (Ty.comp c) n`) before the general case
of an array of fixed length. These are the two cases as equations, for
the proofs that unfold the array case of an element type whose element
is not known.
-/

namespace VerifiedCC.Frontend.Slice

open LeanCFrontend LeanCFrontend.Ast

/-- The element is not a structure or union (the general array case). -/
def NotComp (e : QualType) : Prop := ∀ c, e.ty ≠ .composite c

theorem notComp_or (e : QualType) : (∃ c q w, e = .mk (.composite c) q w) ∨ NotComp e := by
  obtain ⟨t, q, w⟩ := e
  cases t
  case composite c => exact .inl ⟨c, q, w, rfl⟩
  all_goals exact .inr (fun c h => by cases h)

theorem elem_arr_comp {c n : Nat} {q q' : Quals} {w w' : Option String} :
    QualType.elem? (.mk (.array (.mk (.composite c) q' w') (.fixed n)) q w) =
      if sliceQuals q && sliceQuals q' && n > 0 && !vaEntry c then some (.arr (.comp c) n) else none := by
  simp only [QualType.elem?]

theorem elem_arr {e : QualType} {n : Nat} {q : Quals} {w : Option String} (h : NotComp e) :
    QualType.elem? (.mk (.array e (.fixed n)) q w) =
      if sliceQuals q && n > 0 then (QualType.elem? e).map (.arr · n) else none := by
  obtain ⟨t, q', w'⟩ := e
  cases t
  case composite c => exact absurd rfl (h c)
  all_goals simp only [QualType.elem?]

theorem elemV_arr_comp {c n : Nat} {q q' : Quals} {w w' : Option String} :
    QualType.elemV? (.mk (.array (.mk (.composite c) q' w') (.fixed n)) q w) =
      if sliceQualsAt true q && sliceQuals q' && n > 0 && !vaEntry c then some (.arr (.comp c) n) else none := by
  simp only [QualType.elemV?]

theorem elemV_arr {e : QualType} {n : Nat} {q : Quals} {w : Option String} (h : NotComp e) :
    QualType.elemV? (.mk (.array e (.fixed n)) q w) =
      if sliceQualsAt true q && n > 0 then (QualType.elemV? e).map (.arr · n) else none := by
  obtain ⟨t, q', w'⟩ := e
  cases t
  case composite c => exact absurd rfl (h c)
  all_goals simp only [QualType.elemV?]

theorem vmElem_arr_comp {c n : Nat} {q q' : Quals} {w w' : Option String} :
    QualType.vmElem? (.mk (.array (.mk (.composite c) q' w') (.fixed n)) q w) =
      if sliceQuals q && sliceQuals q' && n > 0 && !vaEntry c then some (.arr (.comp c) n) else none := by
  simp only [QualType.vmElem?]

theorem vmElem_arr {e : QualType} {n : Nat} {q : Quals} {w : Option String} (h : NotComp e) :
    QualType.vmElem? (.mk (.array e (.fixed n)) q w) =
      if sliceQuals q && n > 0 then (QualType.vmElem? e).map (.arr · n) else none := by
  obtain ⟨t, q', w'⟩ := e
  cases t
  case composite c => exact absurd rfl (h c)
  all_goals simp only [QualType.vmElem?]

/-- A bare structure or union is no element type: `QualType.elem?`
never returns a bare `Ty.comp` (it occurs under `Ty.arr`, here, or under
`Ty.ptr`, `CType.slice?`'s pointer to a structure). -/
@[simp] theorem elem_comp {c : Nat} {q : Quals} {w : Option String} :
    QualType.elem? (.mk (.composite c) q w) = none := by
  simp [QualType.elem?, CType.slice?]

@[simp] theorem vmElem_comp {c : Nat} {q : Quals} {w : Option String} :
    QualType.vmElem? (.mk (.composite c) q w) = none := by
  simp [QualType.vmElem?, CType.vmSlice?]

@[simp] theorem elemV_comp {c : Nat} {q : Quals} {w : Option String} :
    QualType.elemV? (.mk (.composite c) q w) = none := by
  simp [QualType.elemV?, CType.sliceV?]

/-- `typeReject` rejects, whichever of its codes it gives
(`slice.va-list-ptr`, `slice.vla` or `slice.type`). -/
@[simp] theorem typeReject_ne (loc : SrcPos) (what : String) (q : QualType) (scope : String) :
    (typeReject loc what q scope).rejections.isEmpty = false := by
  unfold typeReject; split <;> rfl

@[simp] theorem typeReject_rejections_ne (loc : SrcPos) (what : String) (q : QualType) (scope : String) :
    (typeReject loc what q scope).rejections ≠ #[] := by
  unfold typeReject; split <;> simp [reject]

end VerifiedCC.Frontend.Slice
