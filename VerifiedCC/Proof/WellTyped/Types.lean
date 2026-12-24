/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SliceV
import LeanCFrontend.Check.WellTyped

/-!
# `Typed` from `WellTyped`: types

The frontend's judgement compares types up to their typedef names
(`CType.erase`) and, in places, their qualifiers; `Typed` compares slice
types (`Slice.QualType.slice?`). The two agree on the slice's types,
whose qualifiers it forgets (`Slice.sliceQuals`): `slice_eq_of_erase`. The integer facts of the
judgement (`Representable`, `arithKindOf`) are those of `Typed`
(`InRange`, `kindOf`) on the slice's integer types.

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty plainQuals isVoidTy)

/-! ### Qualifiers -/

theorem plain_iff {q : Quals} : plainQuals q = true ↔ q = {} := by
  obtain ⟨c, v, r, a, m⟩ := q
  simp only [plainQuals, Quals.isNone, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩; rfl
  · intro h; cases h; simp

theorem sliceQuals_empty : Slice.sliceQuals {} = true := rfl

theorem sliceQuals_vol {q : Quals} (h : Slice.sliceQuals q = true) : q.volatile = false := by
  simp only [Slice.sliceQuals, Bool.and_eq_true, Bool.not_eq_true'] at h
  exact h.1.1

theorem slice_quals {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) :
    Slice.sliceQuals q.quals = true := by
  obtain ⟨t, qs, w⟩ := q
  simp only [Slice.QualType.slice?] at h
  split at h
  · rename_i hp; exact hp
  · cases h

theorem slice_quals' {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.slice? es q).isSome = true) :
    Slice.sliceQuals q.quals = true := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  exact slice_quals hτ

theorem void_quals {q : QualType} (h : isVoidTy q = true) : q.quals = {} ∧ q.ty = .void := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> simp only [isVoidTy, Bool.false_eq_true] at h
  exact ⟨plain_iff.1 h, rfl⟩

/-- A floating type of the floats slice is `float` or `double` with the
slice's qualifiers (`Slice.QualType.flt?`: `const` or `restrict`, not
`volatile`, of default alignment; #870). -/
theorem flt_parts {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    Slice.sliceQuals q.quals = true ∧ q.ty = .float k ∧ k ≠ .longDouble := by
  obtain ⟨t, qs, w⟩ := q
  cases t with
  | float k' =>
    cases k' <;> simp only [Slice.QualType.flt?] at h
    all_goals first
      | cases h
      | (split at h <;> cases h; rename_i hp; exact ⟨hp, rfl, by decide⟩)
  | _ => simp [Slice.QualType.flt?] at h

theorem flt_quals {q : QualType} (h : (Slice.QualType.flt? q).isSome = true) :
    Slice.sliceQuals q.quals = true := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
  exact (flt_parts hk).1

/-- A type with no floating form is not a floating type of the slice. -/
theorem flt_none {q : QualType} (h : ∀ k, q.ty ≠ .float k) : Slice.QualType.flt? q = none := by
  cases hk : Slice.QualType.flt? q with
  | none => rfl
  | some k => exact absurd (flt_parts hk).2.1 (h k)

/-- A type of the slice, a floating type of the floats slice, or `void`:
what the slice (with `floats`) admits as the type of a value. -/
def ValTy (es : Array EnumInfo) (q : QualType) : Prop :=
  isVoidTy q = true ∨ (Slice.QualType.slice? es q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true

/-! ### The typing facts at the flag `vol`

`Typed` at `vol` types values through `Slice.QualType.sliceAt? vol`
(`slice?`, or with `vol`, `sliceV?`), written out in its definitions as
the `match` of `Typed.tyOf`. The two views agree, as optional results,
on a type with a slice type and on one that is neither an integer nor a
pointer (`sliceV_eq`; both are `none` on `void`, the floating types,
arrays and structures). Where a fact's types agree, the `match` has equal
branches and is its branch (`tyOf_match_same`). -/

/-- The `match` on the flag `vol` that `Typed`'s definitions write out
(`Typed.tyOf`'s), with equal branches. -/
@[simp] theorem tyOf_match_same {α : Type} (vo : Bool) (x : α) :
    Typed.tyOf.match_1 (fun _ => α) vo (fun _ => x) (fun _ => x) = x := by
  cases vo <;> rfl

/-- `Typed.tyOf`'s `match` is `sliceAt?`. -/
theorem tyOf_match_eq {es : Array EnumInfo} (vo : Bool) (q : QualType) :
    Typed.tyOf.match_1 (fun _ => Option Ty) vo (fun _ => Slice.QualType.slice? es q) (fun _ => Slice.QualType.sliceV? es q) =
      Slice.QualType.sliceAt? es vo q := by
  cases vo <;> rfl

/-- A type with a slice type has it with `volatile` admitted too. -/
theorem sliceV_of_isSome {es : Array EnumInfo} {q : QualType} (h : (Slice.QualType.slice? es q).isSome = true) :
    Slice.QualType.sliceV? es q = Slice.QualType.slice? es q := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  rw [hτ, Lower.sliceV?_of_slice? hτ]

/-- A type that is neither an integer, an enumerated type nor a pointer
has no slice type at either flag. -/
theorem sliceAt_none_of {es : Array EnumInfo} {vo : Bool} {q : QualType} (hi : ∀ k, q.ty ≠ .int k)
    (he : ∀ e, q.ty ≠ .enum e) (hp : ∀ p, q.ty ≠ .pointer p) :
    Slice.QualType.sliceAt? es vo q = none := by
  cases hs : Slice.QualType.sliceAt? es vo q with
  | none => rfl
  | some τ =>
    obtain ⟨t, qs, w, rfl, ⟨k, -, rfl | ⟨e, rfl, -⟩, -⟩ | ⟨q', τ', rfl, -⟩⟩ := Lower.sliceAt_shape hs
    · exact absurd rfl (hi k)
    · exact absurd rfl (he e)
    · exact absurd rfl (hp q')

theorem sliceV_none_of {es : Array EnumInfo} {q : QualType} (hi : ∀ k, q.ty ≠ .int k) (he : ∀ e, q.ty ≠ .enum e)
    (hp : ∀ p, q.ty ≠ .pointer p) :
    Slice.QualType.sliceV? es q = Slice.QualType.slice? es q := by
  have h1 := sliceAt_none_of (es := es) (vo := true) hi he hp
  have h2 := sliceAt_none_of (es := es) (vo := false) hi he hp
  exact h1.trans h2.symm

/-- **The flags agree on a type** with a slice type, or that is neither an
integer nor a pointer. -/
theorem sliceV_eq {es : Array EnumInfo} {q : QualType}
    (h : (Slice.QualType.slice? es q).isSome = true ∨ ((∀ k, q.ty ≠ .int k) ∧ (∀ e, q.ty ≠ .enum e) ∧ ∀ p, q.ty ≠ .pointer p)) :
    Slice.QualType.sliceV? es q = Slice.QualType.slice? es q :=
  h.elim sliceV_of_isSome fun h => sliceV_none_of h.1 h.2.1 h.2.2

theorem sliceAt_eq {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Slice.QualType.sliceV? es q = Slice.QualType.slice? es q) :
    Slice.QualType.sliceAt? es vo q = Slice.QualType.slice? es q := by
  cases vo
  · rfl
  · exact h

/-- **The two views agree on a value type of the slice**: `sliceV? q =
slice? q`, `some` on an integer or pointer type, `none` on `void` and the
floating types. -/
theorem ValTy.sliceV {es : Array EnumInfo} {q : QualType} (h : ValTy es q) : Slice.QualType.sliceV? es q = Slice.QualType.slice? es q := by
  rcases h with h | h | h
  · have hv := (void_quals h).2
    exact sliceV_none_of (by rw [hv]; intro _ h; cases h) (by rw [hv]; intro _ h; cases h) (by rw [hv]; intro _ h; cases h)
  · exact sliceV_of_isSome h
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    have hv := (flt_parts hk).2.1
    exact sliceV_none_of (by rw [hv]; intro _ h; cases h) (by rw [hv]; intro _ h; cases h) (by rw [hv]; intro _ h; cases h)

theorem ValTy.sliceAt {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : ValTy es q) :
    Slice.QualType.sliceAt? es vo q = Slice.QualType.slice? es q := sliceAt_eq h.sliceV

theorem ValTy.quals {es : Array EnumInfo} {q : QualType} (h : ValTy es q) : Slice.sliceQuals q.quals = true :=
  h.elim (fun h => by rw [(void_quals h).1]; rfl)
    (fun h => h.elim slice_quals' flt_quals)

/-- The slice type of a type depends on its qualifiers only through
`Slice.sliceQuals`. -/
theorem slice_mk_of_sliceQuals {es : Array EnumInfo} {t : CType} {q : Quals} {w : Option String} (h : Slice.sliceQuals q = true) :
    Slice.QualType.slice? es (.mk t q w) = Slice.CType.slice? es t := by
  simp only [Slice.QualType.slice?, h, ite_true]

/-! ### Typedef names -/

theorem fnRet_erase (r : QualType) (t? : Option Slice.Ty) : Slice.fnRet? r.erase t? = Slice.fnRet? r t? := by
  obtain ⟨c, q, w⟩ := r
  cases c <;> cases t? <;> simp [QualType.erase, CType.erase, Slice.fnRet?]

theorem enumHeld_erase : ∀ t : CType, Slice.CType.enumHeld t.erase = Slice.CType.enumHeld t
  | .pointer ⟨t, _, _⟩ => by
    simp only [CType.erase, QualType.erase, Slice.CType.enumHeld]; exact enumHeld_erase t
  | .array ⟨t, _, _⟩ _ => by
    simp only [CType.erase, QualType.erase, Slice.CType.enumHeld]; exact enumHeld_erase t
  | .atomic t _ _ => by
    simp only [CType.erase, Slice.CType.enumHeld]; exact enumHeld_erase t
  | .void | .int _ | .enum _ | .float _ | .complex _ | .composite _ | .nullptr | .function _ => rfl

theorem sigPart_erase (r : QualType) (t? : Option Slice.Ty) : Slice.sigPart? r.erase t? = Slice.sigPart? r t? := by
  obtain ⟨c, q, w⟩ := r
  have he : Slice.CType.enumHeld (QualType.mk c q w).erase.ty = Slice.CType.enumHeld c := enumHeld_erase c
  unfold Slice.sigPart?
  rw [he]
  by_cases hc : Slice.CType.enumHeld c = true
  · simp only [QualType.ty, hc, ↓reduceIte]
  simp only [QualType.ty, hc, Bool.false_eq_true, ↓reduceIte]
  cases t? with
  | some _ => rfl
  | none =>
    cases c with
    | float k => cases k <;> rfl
    | _ => rfl

mutual
theorem ctype_slice_erase {es : Array EnumInfo} : ∀ t : CType, Slice.CType.slice? es t.erase = Slice.CType.slice? es t
  | .void => rfl
  | .int _ => rfl
  | .enum _ => rfl
  | .float _ => rfl
  | .complex _ => rfl
  | .pointer (.mk t q w) => by
    have ih := qual_elem_erase (es := es) (.mk t q w)
    cases t
    case function f => exact fn_ptr_slice_erase (es := es) f q w
    all_goals simp_all [CType.erase, QualType.erase, Slice.CType.slice?]
  | .array _ _ => rfl
  | .function _ => rfl
  | .composite _ => rfl
  | .nullptr => rfl
  | .atomic _ _ _ => rfl

theorem qual_slice_erase {es : Array EnumInfo} : ∀ q : QualType, Slice.QualType.slice? es q.erase = Slice.QualType.slice? es q
  | .mk t q w => by
    simp only [QualType.erase, Slice.QualType.slice?]
    rw [ctype_slice_erase (es := es) t]

theorem fn_ptr_slice_erase {es : Array EnumInfo} : ∀ (f : FunType) (q : Quals) (w : Option String),
    Slice.CType.slice? es (.pointer (.mk (.function f.erase) q none)) =
      Slice.CType.slice? es (.pointer (.mk (.function f) q w))
  | .mk r ps v p, q, w => by
    have h1 := qual_slice_erase (es := es) r
    have h2 := params_slice_erase (es := es) ps
    have h3 : (QualType.eraseList ps).isEmpty = ps.isEmpty := by cases ps <;> simp [QualType.eraseList]
    simp only [FunType.erase, Slice.CType.slice?, h1, h2, h3, fnRet_erase, sigPart_erase]

theorem params_slice_erase {es : Array EnumInfo} : ∀ ps : List QualType,
    Slice.QualType.sliceParams? es (QualType.eraseList ps) = Slice.QualType.sliceParams? es ps
  | [] => rfl
  | .mk t q w :: qs => by
    have h := qual_slice_erase (es := es) (.mk t q w)
    simp only [QualType.eraseList, Slice.QualType.sliceParams?, h, params_slice_erase (es := es) qs, sigPart_erase]
    rfl

theorem qual_elem_erase {es : Array EnumInfo} : ∀ q : QualType, Slice.QualType.elem? es q.erase = Slice.QualType.elem? es q
  | .mk (.array e n) q w => by
    have ih := qual_elem_erase (es := es) e
    cases n
    case fixed n =>
      simp only [QualType.erase, CType.erase]
      rcases Slice.notComp_or e with ⟨c, q', w', rfl⟩ | hc
      · simp only [QualType.erase, CType.erase, Slice.elem_arr_comp]
      · have hc' : Slice.NotComp e.erase := by
          obtain ⟨t, q', w'⟩ := e
          intro c h
          cases t <;> simp [QualType.erase, CType.erase, QualType.ty] at h
          subst h; exact hc _ rfl
        rw [Slice.elem_arr hc', Slice.elem_arr hc, ih]
    all_goals simp [QualType.erase, CType.erase, Slice.QualType.elem?, Slice.CType.slice?]
  | .mk (.pointer p) q w => by
    have ih := ctype_slice_erase (es := es) (.pointer p)
    simp only [QualType.erase, CType.erase, Slice.QualType.elem?] at ih ⊢; rw [ih]
  | .mk (.function f) q w => by simp [QualType.erase, CType.erase, Slice.QualType.elem?, Slice.CType.slice?]
  | .mk (.atomic b sz al) q w => by simp [QualType.erase, CType.erase, Slice.QualType.elem?, Slice.CType.slice?]
  | .mk (.float k) q w => by cases k <;> simp [QualType.erase, CType.erase, Slice.QualType.elem?]
  | .mk .void q w | .mk (.int _) q w | .mk (.enum _) q w | .mk (.complex _) q w
  | .mk (.composite _) q w | .mk .nullptr q w => by
    simp [QualType.erase, CType.erase, Slice.QualType.elem?, Slice.CType.slice?]
end

/-- **Slice types up to typedef names**: two types with the slice's
qualifiers whose erasures agree have one slice type. -/
theorem slice_eq_of_erase {es : Array EnumInfo} {a b : QualType} (ha : Slice.sliceQuals a.quals = true) (hb : Slice.sliceQuals b.quals = true)
    (h : a.ty.erase = b.ty.erase) :
    Slice.QualType.slice? es a = Slice.QualType.slice? es b := by
  obtain ⟨ta, qa, wa⟩ := a
  obtain ⟨tb, qb, wb⟩ := b
  simp only [QualType.quals] at ha hb
  simp only [QualType.ty] at h
  rw [slice_mk_of_sliceQuals ha, slice_mk_of_sliceQuals hb, ← ctype_slice_erase ta, h, ctype_slice_erase]

/-- `void` up to typedef names, unqualified. -/
theorem void_of_erase {a b : QualType} (ha : a.quals = {}) (hb : isVoidTy b = true) (h : a.ty.erase = b.ty.erase) :
    isVoidTy a = true := by
  obtain ⟨hbq, hbt⟩ := void_quals hb
  obtain ⟨ta, qa, wa⟩ := a
  simp only [QualType.quals] at ha
  subst ha
  rw [hbt] at h
  simp only [QualType.ty] at h
  cases ta <;> simp_all [CType.erase, isVoidTy, plainQuals, Quals.isNone]

/-! ### Integers -/

/-- A value of an integer kind (the judgement's `Representable`) is in its
range (`C.InRange`). -/
theorem natCast_two_pow_sub_one (n : Nat) : (((2 ^ n - 1 : Nat)) : Int) = (2 : Int) ^ n - 1 := by
  rw [Int.ofNat_sub Nat.one_le_two_pow, Int.natCast_pow]; rfl

theorem inRange_of_representable {k : IntKind} {v : Int}
    (h : Check.Representable Target.x86_64_linux k v) : C.InRange Target.x86_64_linux k v := by
  unfold Check.Representable Check.minVal Check.maxVal at h
  unfold C.InRange Target.intMin Target.intMax
  by_cases hb : k = .bool
  · subst hb
    simp only [ite_true] at h
    refine ⟨by simpa [Target.isSigned] using h.1, ?_⟩
    have : (1 : Int) ≤ (((2 ^ Target.x86_64_linux.intWidth .bool - 1 : Nat)) : Int) := by
      rw [natCast_two_pow_sub_one]; decide
    simp only [Target.isSigned, Bool.false_eq_true, ite_false]
    omega
  · simp only [hb, ite_false] at h
    split
    · rename_i hs
      simp only [hs, ite_true] at h
      refine ⟨by simpa [Int.natCast_pow] using h.1, ?_⟩
      rw [natCast_two_pow_sub_one]; exact h.2
    · rename_i hs
      simp only [hs, Bool.false_eq_true, ite_false] at h
      refine ⟨h.1, ?_⟩
      rw [natCast_two_pow_sub_one]; exact h.2

end VerifiedCC.Proof.WellTyped
