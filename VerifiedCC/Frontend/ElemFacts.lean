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

theorem elem_arr_comp {es : Array EnumInfo} {c n : Nat} {q q' : Quals} {w w' : Option String} :
    QualType.elem? es (.mk (.array (.mk (.composite c) q' w') (.fixed n)) q w) =
      if sliceQuals q && sliceQuals q' && n > 0 && !vaEntry c then some (.arr (.comp c) n) else none := by
  simp only [QualType.elem?]

theorem elem_arr {es : Array EnumInfo} {e : QualType} {n : Nat} {q : Quals} {w : Option String} (h : NotComp e) :
    QualType.elem? es (.mk (.array e (.fixed n)) q w) =
      if sliceQuals q && n > 0 then (QualType.elem? es e).map (.arr · n) else none := by
  obtain ⟨t, q', w'⟩ := e
  cases t
  case composite c => exact absurd rfl (h c)
  all_goals simp only [QualType.elem?]

theorem elemV_arr_comp {es : Array EnumInfo} {c n : Nat} {q q' : Quals} {w w' : Option String} :
    QualType.elemV? es (.mk (.array (.mk (.composite c) q' w') (.fixed n)) q w) =
      if sliceQualsAt true q && sliceQuals q' && n > 0 && !vaEntry c then some (.arr (.comp c) n) else none := by
  simp only [QualType.elemV?]

theorem elemV_arr {es : Array EnumInfo} {e : QualType} {n : Nat} {q : Quals} {w : Option String} (h : NotComp e) :
    QualType.elemV? es (.mk (.array e (.fixed n)) q w) =
      if sliceQualsAt true q && n > 0 then (QualType.elemV? es e).map (.arr · n) else none := by
  obtain ⟨t, q', w'⟩ := e
  cases t
  case composite c => exact absurd rfl (h c)
  all_goals simp only [QualType.elemV?]

theorem vmElem_arr_comp {es : Array EnumInfo} {c n : Nat} {q q' : Quals} {w w' : Option String} :
    QualType.vmElem? es (.mk (.array (.mk (.composite c) q' w') (.fixed n)) q w) =
      if sliceQuals q && sliceQuals q' && n > 0 && !vaEntry c then some (.arr (.comp c) n) else none := by
  simp only [QualType.vmElem?]

theorem vmElem_arr {es : Array EnumInfo} {e : QualType} {n : Nat} {q : Quals} {w : Option String} (h : NotComp e) :
    QualType.vmElem? es (.mk (.array e (.fixed n)) q w) =
      if sliceQuals q && n > 0 then (QualType.vmElem? es e).map (.arr · n) else none := by
  obtain ⟨t, q', w'⟩ := e
  cases t
  case composite c => exact absurd rfl (h c)
  all_goals simp only [QualType.vmElem?]

/-- A bare structure or union is no element type: `QualType.elem?`
never returns a bare `Ty.comp` (it occurs under `Ty.arr`, here, or under
`Ty.ptr`, `CType.slice?`'s pointer to a structure). -/
@[simp] theorem elem_comp {es : Array EnumInfo} {c : Nat} {q : Quals} {w : Option String} :
    QualType.elem? es (.mk (.composite c) q w) = none := by
  simp [QualType.elem?, CType.slice?]

@[simp] theorem vmElem_comp {es : Array EnumInfo} {c : Nat} {q : Quals} {w : Option String} :
    QualType.vmElem? es (.mk (.composite c) q w) = none := by
  simp [QualType.vmElem?, CType.vmSlice?]

@[simp] theorem elemV_comp {es : Array EnumInfo} {c : Nat} {q : Quals} {w : Option String} :
    QualType.elemV? es (.mk (.composite c) q w) = none := by
  simp [QualType.elemV?, CType.sliceV?]

/-- `typeReject` rejects, whichever of its codes it gives
(`slice.va-list-ptr`, `slice.vla` or `slice.type`). -/
@[simp] theorem typeReject_ne {es : Array EnumInfo} (loc : SrcPos) (what : String) (q : QualType) (scope : String) :
    (typeReject es loc what q scope).rejections.isEmpty = false := by
  unfold typeReject; split <;> rfl

@[simp] theorem typeReject_rejections_ne {es : Array EnumInfo} (loc : SrcPos) (what : String) (q : QualType) (scope : String) :
    (typeReject es loc what q scope).rejections ≠ #[] := by
  unfold typeReject; split <;> simp [reject]

/-! ### `QualType.compObject?` at any depth (the arrays-of-structures unblocker's PR 2)

Since PR 2 an array of arrays of structures or unions is a `compObject?`
(the entry and the number of structures or unions in all dimensions).
The two cases as equations and as an inversion, for the proofs. -/

theorem compObject_comp {c : Nat} {q : Quals} {w : Option String} :
    QualType.compObject? (.mk (.composite c) q w) = if sliceQuals q then some (c, 1) else none := by
  simp only [QualType.compObject?]

theorem compObject_arr {e : QualType} {n : Nat} {q : Quals} {w : Option String} :
    QualType.compObject? (.mk (.array e (.fixed n)) q w) =
      if sliceQuals q && n > 0 then (QualType.compObject? e).map (fun (c, m) => (c, n * m)) else none := by
  simp only [QualType.compObject?]

/-- A `compObject?` is a structure or union of the slice's qualifiers,
or a fixed, positive array of the slice's qualifiers of a `compObject?`. -/
theorem compObject_cases {q : QualType} {c n : Nat} (h : QualType.compObject? q = some (c, n)) :
    (q.ty = .composite c ∧ sliceQuals q.quals = true ∧ n = 1) ∨
    ∃ e k m, q.ty = .array e (.fixed k) ∧ sliceQuals q.quals = true ∧ 0 < k ∧
      QualType.compObject? e = some (c, m) ∧ n = k * m := by
  obtain ⟨t, qs, w⟩ := q
  cases t
  case composite c' =>
    rw [compObject_comp] at h
    split at h
    · rename_i hq; cases h; exact .inl ⟨rfl, hq, rfl⟩
    · cases h
  case array e len =>
    cases len
    case fixed k =>
      rw [compObject_arr] at h
      split at h
      · rename_i hq
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hq
        cases he : QualType.compObject? e with
        | none => simp [he] at h
        | some p =>
          obtain ⟨c', m⟩ := p
          simp only [he, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          exact .inr ⟨e, k, m, rfl, hq.1, hq.2, he, rfl⟩
      · cases h
    all_goals simp [QualType.compObject?] at h
  all_goals simp [QualType.compObject?] at h

/-- A `compObject?` is a structure or union or an array: no scalar. -/
theorem compObject_ty {q : QualType} {c n : Nat} (h : QualType.compObject? q = some (c, n)) :
    q.ty = .composite c ∨ ∃ e k, q.ty = .array e (.fixed k) := by
  rcases compObject_cases h with ⟨h1, -, -⟩ | ⟨e, k, -, h1, -⟩
  · exact .inl h1
  · exact .inr ⟨e, k, h1⟩

/-- A `compObject?` has at least one structure or union. -/
theorem compObject_count_pos : ∀ {q : QualType} {c n : Nat}, QualType.compObject? q = some (c, n) → 0 < n
  | .mk t qs w, c, n, h => by
    rcases compObject_cases h with ⟨-, -, rfl⟩ | ⟨⟨et, eq, ew⟩, k, m, h1, -, hk, he, rfl⟩
    · exact Nat.one_pos
    · simp only [QualType.ty] at h1; subst h1
      exact Nat.mul_pos hk (compObject_count_pos he)
termination_by q => sizeOf q
decreasing_by all_goals (subst_vars; simp_wf; omega)

/-- A `compObject?`'s structure or union is the one its type holds. -/
theorem compObject_heldComp : ∀ {q : QualType} {c n : Nat}, QualType.compObject? q = some (c, n) →
    CType.heldComp? q.ty = some c
  | .mk t qs w, c, n, h => by
    rcases compObject_cases h with ⟨h1, -, -⟩ | ⟨⟨et, eq, ew⟩, k, m, h1, -, -, he, -⟩
    · simp only [QualType.ty] at h1; subst h1; rfl
    · simp only [QualType.ty] at h1; subst h1
      have := compObject_heldComp he
      simp only [QualType.ty] at this
      simp [QualType.ty, CType.heldComp?, QualType.heldComp?, this]
termination_by q => sizeOf q
decreasing_by all_goals (subst_vars; simp_wf; omega)


/-- An enumerated type's slice kind (`enumSliceKind?`) is a kind of the
slice (`intKindOk`). -/
theorem enumSliceKind?_ok {es : Array EnumInfo} {e : Nat} {k : IntKind} (h : enumSliceKind? es e = some k) :
    intKindOk k = true := by
  unfold enumSliceKind? at h
  split at h
  · split at h
    · rename_i hk; cases h; simp only [Bool.and_eq_true] at hk; exact hk.1.1
    · cases h
  · cases h


/-- An enumerated type's slice kind is its compatible integer type
(`C.enumKind`). -/
theorem enumSliceKind?_enumKind {es : Array EnumInfo} {e : Nat} {k : IntKind} (h : enumSliceKind? es e = some k) :
    VerifiedCC.C.enumKind es e = some k := by
  unfold enumSliceKind? at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

/-- An enumerated type's slice kind is wider than a byte, so not `_Bool`. -/
theorem enumSliceKind?_ne_bool {es : Array EnumInfo} {e : Nat} {k : IntKind} (h : enumSliceKind? es e = some k) :
    k ≠ .bool := by
  rintro rfl
  unfold enumSliceKind? at h
  split at h
  · split at h
    · rename_i hk; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact absurd hk.1.2 (by decide)
    · cases h
  · cases h

/-- An enumerated type's slice kind is wider than a byte on x86-64. -/
theorem enumSliceKind?_size {es : Array EnumInfo} {e : Nat} {k : IntKind} (h : enumSliceKind? es e = some k) :
    1 < (Target.x86_64_linux.intLayout k).size := by
  unfold enumSliceKind? at h
  split at h
  · split at h
    · rename_i hk; cases h; simp only [Bool.and_eq_true, decide_eq_true_eq] at hk; exact hk.1.2
    · cases h
  · cases h

/-- An enumerated type with a kind is in the table, of that compatible kind. -/
theorem enumKind_some {es : Array EnumInfo} {e : Nat} {k : IntKind} (h : VerifiedCC.C.enumKind es e = some k) :
    ∃ a, es[e]? = some a ∧ a.compatible = k := by
  unfold VerifiedCC.C.enumKind at h
  cases ha : es[e]? with
  | none => simp [ha] at h
  | some a =>
    simp only [ha] at h
    refine ⟨a, rfl, ?_⟩
    by_cases hc : a.complete <;> simp_all

/-- An enumerated type of the slice has its compatible kind in `intKindIn`. -/
theorem intKindIn_enum_slice {es : Array EnumInfo} {e : Nat} {k : IntKind} (h : enumSliceKind? es e = some k) :
    VerifiedCC.C.intKindIn es (.enum e) = some k :=
  enumSliceKind?_enumKind h

/-- An enumerated type of the slice is read and written as its slice
kind (`C.chunkOf`'s enumerated arm). -/
theorem chunkOf_enum_slice {es : Array EnumInfo} {e : Nat} {k : IntKind} (h : enumSliceKind? es e = some k) :
    VerifiedCC.C.chunkOf Target.x86_64_linux es (.enum e) = VerifiedCC.C.chunkOf Target.x86_64_linux es (.int k) := by
  have hk := enumSliceKind?_enumKind h
  have hs := enumSliceKind?_size h
  have hok := enumSliceKind?_ok h
  have hb := enumSliceKind?_ne_bool h
  simp only [VerifiedCC.C.chunkOf, hk]
  cases k <;> simp_all [intKindOk, IntKind.isBits]

/-- An enumerated type of the slice is aligned as its slice kind. -/
theorem alignOf_enum_slice {es : Array EnumInfo} {e : Nat} {k : IntKind} (h : enumSliceKind? es e = some k) :
    VerifiedCC.C.alignOf Target.x86_64_linux es (.enum e) = VerifiedCC.C.alignOf Target.x86_64_linux es (.int k) := by
  simp [VerifiedCC.C.alignOf, VerifiedCC.C.scalarAlign, enumSliceKind?_enumKind h]

/-- An enumerated type of the slice has its slice kind's access. -/
theorem accessOf_enum_slice {es : Array EnumInfo} {e : Nat} {k : IntKind} {qs : Quals} {w : Option String}
    (h : enumSliceKind? es e = some k) :
    VerifiedCC.C.accessOf Target.x86_64_linux es (.mk (.enum e) qs w) =
      VerifiedCC.C.accessOf Target.x86_64_linux es (.mk (.int k) qs w) := by
  simp only [VerifiedCC.C.accessOf, QualType.ty, chunkOf_enum_slice h, alignOf_enum_slice h]

end VerifiedCC.Frontend.Slice
