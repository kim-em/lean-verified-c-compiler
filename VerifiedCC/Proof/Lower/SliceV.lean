/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Expr

/-!
# The slice types with `volatile` admitted (`sliceV?`)

Volatile part (c), c-2a-iii-2a: `Typed` at the flag `vol` types values
through `Slice.QualType.sliceAt? vol` (`slice?`, or with `vol`,
`sliceV?`: `volatile` admitted at every level). These are the facts of
`slice?` the lowering proofs use (`Lower/Expr.lean`, `LowRTy.lean`,
`Rvalue.lean`), at either flag: `sliceV?` has the shapes `slice?` has (an
integer kind of the slice or a pointer, `sliceV_shape`), so the facts that
follow from the shape alone hold of it too; `slice?` is a part of it
(`sliceV?_of_slice?`); and the value of a lowered expression of a type of
`sliceAt? vol` has the lowered type (`ValOkAt`, `ValOk` at `vol := false`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty)

/-! ### The shapes of `sliceV?` -/

theorem sliceQualsAt_of {b : Bool} {q : Quals} (h : Slice.sliceQuals q = true) : Slice.sliceQualsAt b q = true := by
  cases b <;> simp_all [Slice.sliceQuals, Slice.sliceQualsAt]

/-- The qualifiers `sliceV?` admits (`sliceQualsAt (Slice.volOkTy t)`)
are among `sliceQualsAt true`'s. -/
theorem sliceQualsAt_true_of {b : Bool} {q : Quals} (h : Slice.sliceQualsAt b q = true) :
    Slice.sliceQualsAt true q = true := by
  cases b <;> simp_all [Slice.sliceQualsAt]

theorem sliceV_ty {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceV? es q = some τ) :
    ∃ t qs w, q = .mk t qs w ∧ Slice.CType.sliceV? es t = some τ := by
  obtain ⟨t, qs, w⟩ := q
  simp only [Slice.QualType.sliceV?] at h
  split at h
  · exact ⟨t, qs, w, rfl, h⟩
  · cases h

theorem ctype_sliceV {es : Array EnumInfo} {t : CType} {τ : Ty} (h : Slice.CType.sliceV? es t = some τ) :
    (∃ k, Slice.intKindOk k = true ∧ (t = .int k ∨ ∃ e, t = .enum e ∧ Slice.enumSliceKind? es e = some k) ∧
      τ = .int k) ∨ ∃ q τ', t = .pointer q ∧ τ = .ptr τ' := by
  unfold Slice.CType.sliceV? at h
  split at h
  · rename_i k
    split at h
    · cases h; exact .inl ⟨k, by assumption, .inl rfl, rfl⟩
    · cases h
  · rename_i e
    obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.1 h
    exact .inl ⟨k, Slice.enumSliceKind?_ok hk, .inr ⟨e, rfl, hk⟩, rfl⟩
  · split at h
    · cases h; exact .inr ⟨_, _, rfl, rfl⟩
    · cases h
  · split at h
    · cases h; exact .inr ⟨_, _, rfl, rfl⟩
    · cases h
  · split at h
    · split at h
      · cases h; exact .inr ⟨_, _, rfl, rfl⟩
      · cases h
    · cases h
  · obtain ⟨σ, -, h⟩ := Option.map_eq_some_iff.1 h
    exact .inr ⟨_, σ, rfl, h.symm⟩
  · cases h

/-- **The shapes of a slice type at either flag**: an integer kind of the
slice or a pointer. -/
theorem sliceAt_shape {es : Array EnumInfo} {vo : Bool} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceAt? es vo q = some τ) :
    ∃ t qs w, q = .mk t qs w ∧
      ((∃ k, Slice.intKindOk k = true ∧ (t = .int k ∨ ∃ e, t = .enum e ∧ Slice.enumSliceKind? es e = some k) ∧
        τ = .int k) ∨ ∃ q' τ', t = .pointer q' ∧ τ = .ptr τ') := by
  cases vo
  · obtain ⟨t, qs, w, rfl, -, ht⟩ := slice_ty h; exact ⟨t, qs, w, rfl, ctype_slice ht⟩
  · obtain ⟨t, qs, w, rfl, ht⟩ := sliceV_ty h; exact ⟨t, qs, w, rfl, ctype_sliceV ht⟩

/-! ### Pointers to volatile, as the proofs state them (#1190 (a))

Untrusted mirrors of the slice's notions of #1190 (a) (`volPtrG`,
`sigSelG`, `sliceParamsVG`, `slicePG`): the invariants of the proofs are
stated over them, and #1190 (a)-2 proves them the slice's. -/

theorem elem_none_of_volObj {es : Array EnumInfo} : ∀ {q : QualType}, Slice.volObjTy q = true → C.hasVolatile q = true →
    Slice.QualType.elem? es q = none
  | .mk (.array e (.fixed n)) q _, h, hv => by
    simp only [Slice.volObjTy, Bool.and_eq_true] at h
    simp only [C.hasVolatile, Bool.or_eq_true] at hv
    rcases Slice.notComp_or e with ⟨c, q', w', rfl⟩ | hnc
    · simp [Slice.volObjTy] at h
    rw [Slice.elem_arr hnc]
    rcases hv with hv | hv
    · simp [Slice.sliceQuals, hv]
    · rw [elem_none_of_volObj h.2 hv]; simp
  | .mk (.int k) q _, _, hv => by
    simp only [C.hasVolatile, Bool.or_false] at hv
    simp [Slice.QualType.elem?, Slice.sliceQuals, hv]
  | .mk (.array _ .incomplete) _ _, h, _ | .mk (.array _ (.variable _)) _ _, h, _
  | .mk (.array _ .unspecified) _ _, h, _
  | .mk .void _ _, h, _ | .mk (.enum _) _ _, h, _ | .mk (.float _) _ _, h, _ | .mk (.complex _) _ _, h, _
  | .mk (.function _) _ _, h, _ | .mk (.composite _) _ _, h, _ | .mk .nullptr _ _, h, _
  | .mk (.pointer _) _ _, h, _ | .mk (.atomic ..) _ _, h, _ => by simp [Slice.volObjTy] at h

/-- **A pointer to volatile of the slice** (#1190 (a)), as the proofs
state it: a pointer, with the slice's qualifiers, to a volatile object of
the slice (`Slice.volObjTy`, with a volatile part), to `volatile void`, or
to such a pointer, at any depth (`volatile int **`). -/
def volPtrG : QualType → Bool
  | .mk (.pointer (.mk .void pq _)) q _ => Slice.sliceQuals q && Slice.sliceQualsAt true pq && pq.volatile
  | .mk (.pointer p) q _ => Slice.sliceQuals q && (C.hasVolatile p && Slice.volObjTy p || volPtrG p)
  | _ => false

/-- `volPtrG` is the slice's `Slice.volPtrTy`. -/
theorem volPtrG_eq : ∀ q : QualType, volPtrG q = Slice.volPtrTy q
  | .mk (.pointer (.mk .void _ _)) _ _ => by simp [volPtrG, Slice.volPtrTy]
  | .mk (.pointer (.mk (.pointer p) pq pw)) _ _ => by
    simp only [volPtrG, Slice.volPtrTy, volPtrG_eq (.mk (.pointer p) pq pw)]
  | .mk (.pointer (.mk (.int _) _ _)) _ _ | .mk (.pointer (.mk (.enum _) _ _)) _ _
  | .mk (.pointer (.mk (.float _) _ _)) _ _ | .mk (.pointer (.mk (.complex _) _ _)) _ _
  | .mk (.pointer (.mk (.array ..) _ _)) _ _ | .mk (.pointer (.mk (.function _) _ _)) _ _
  | .mk (.pointer (.mk (.composite _) _ _)) _ _ | .mk (.pointer (.mk .nullptr _ _)) _ _
  | .mk (.pointer (.mk (.atomic ..) _ _)) _ _ => by simp [volPtrG, Slice.volPtrTy]
  | .mk .void _ _ | .mk (.int _) _ _ | .mk (.enum _) _ _ | .mk (.float _) _ _
  | .mk (.complex _) _ _ | .mk (.array ..) _ _ | .mk (.function _) _ _ | .mk (.composite _) _ _
  | .mk .nullptr _ _ | .mk (.atomic ..) _ _ => by simp [volPtrG, Slice.volPtrTy]

theorem slice_none_of_volPtrG {es : Array EnumInfo} : ∀ {q : QualType}, volPtrG q = true → Slice.QualType.slice? es q = none
  | .mk (.pointer (.mk .void pq _)) q _, h => by
    simp only [volPtrG, Bool.and_eq_true] at h
    simp [Slice.QualType.slice?, Slice.CType.slice?, Slice.sliceQuals, h.2]
  | .mk (.pointer (.mk (.composite _) _ _)) _ _, h | .mk (.pointer (.mk (.function _) _ _)) _ _, h => by
    simp [volPtrG, Slice.volObjTy] at h
  | .mk (.pointer (.mk (.pointer p) pq pw)) q _, h => by
    simp only [volPtrG, Slice.volObjTy, Bool.and_false, Bool.false_or, Bool.and_eq_true] at h
    have := slice_none_of_volPtrG (es := es) (q := .mk (.pointer p) pq pw) h.2
    have h2 : Slice.QualType.elem? es (.mk (.pointer p) pq pw) = none := by
      simpa [Slice.QualType.elem?, Slice.QualType.slice?] using this
    simp [Slice.QualType.slice?, Slice.CType.slice?, h2]
  | .mk (.pointer (.mk (.int k) pq pw)) q _, h | .mk (.pointer (.mk (.array e n) pq pw)) q _, h => by
    simp only [volPtrG, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with h' | h'
    · simp [Slice.QualType.slice?, Slice.CType.slice?, elem_none_of_volObj h'.2 h'.1]
    · simp at h'
  | .mk (.pointer (.mk (.float _) _ _)) _ _, h | .mk (.pointer (.mk (.enum _) _ _)) _ _, h
  | .mk (.pointer (.mk (.complex _) _ _)) _ _, h | .mk (.pointer (.mk .nullptr _ _)) _ _, h
  | .mk (.pointer (.mk (.atomic ..) _ _)) _ _, h => by
    simp [volPtrG, Slice.volObjTy, C.hasVolatile] at h
  | .mk .void _ _, h | .mk (.int _) _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h
  | .mk (.complex _) _ _, h | .mk (.array ..) _ _, h | .mk (.function _) _ _, h | .mk (.composite _) _ _, h
  | .mk .nullptr _ _, h | .mk (.atomic ..) _ _, h => by simp [volPtrG] at h

theorem volPtrG_ptr {q : QualType} (h : volPtrG q = true) : ∃ p qs w, q = .mk (.pointer p) qs w := by
  obtain ⟨t, qs, w⟩ := q
  cases t <;> first | exact ⟨_, _, _, rfl⟩ | simp [volPtrG] at h

/-- The parameter or result view of a pointer to a function's signature,
with the pointers to volatile (`volPtrG`, by `sliceV?`). -/
def sigSelG (es : Array EnumInfo) (q : QualType) : Option Ty :=
  if volPtrG q then Slice.QualType.sliceV? es q else Slice.QualType.slice? es q

/-- `QualType.sliceParams?`, with the pointers to volatile (`sigSelG`). -/
def sliceParamsVG (es : Array EnumInfo) : List QualType → Option Slice.TyList
  | [] => some .nil
  | q :: qs => match Slice.sigPart? q (sigSelG es q), sliceParamsVG es qs with
    | some t, some ts => if Slice.plainQuals q.quals then some (.cons t ts) else none
    | _, _ => none

/-- The slice type of a value with the pointers to volatile (`volPtrG`,
by `sliceV?`) and the pointers to functions over them (`CType.isFnPtr`,
by `sliceV?`); otherwise `slice?`'s. -/
def slicePG (es : Array EnumInfo) (q : QualType) : Option Ty :=
  if volPtrG q || Slice.CType.isFnPtr q.ty then Slice.QualType.sliceV? es q else Slice.QualType.slice? es q

theorem sigPart_selG {es : Array EnumInfo} {q : QualType} {t : Ty} (h : Slice.sigPart? q (Slice.QualType.slice? es q) = some t) :
    Slice.sigPart? q (sigSelG es q) = some t := by
  unfold sigSelG
  cases hv : volPtrG q
  · simpa using h
  · obtain ⟨p, qs, w, rfl⟩ := volPtrG_ptr hv
    rw [slice_none_of_volPtrG hv] at h
    simp [Slice.sigPart?, Slice.QualType.flt?, QualType.ty] at h
    cases hc : Slice.CType.enumHeld (CType.pointer p) <;> simp [hc] at h

theorem fnRet_selG {es : Array EnumInfo} {r : QualType} {t : Ty} (h : Slice.fnRet? r (Slice.sigPart? r (Slice.QualType.slice? es r)) = some t) :
    Slice.fnRet? r (Slice.sigPart? r (sigSelG es r)) = some t := by
  obtain ⟨rt, rq, rw⟩ := r
  cases rt
  case void =>
    have : sigSelG es (.mk .void rq rw) = Slice.QualType.slice? es (.mk .void rq rw) := by simp [sigSelG, volPtrG]
    rw [this]; exact h
  all_goals simp only [Slice.fnRet?] at h ⊢; exact sigPart_selG h

theorem sliceParamsVG_of {es : Array EnumInfo} : ∀ {ps : List QualType} {ts : Slice.TyList},
    Slice.QualType.sliceParams? es ps = some ts → sliceParamsVG es ps = some ts
  | [], _, h => by simpa [Slice.QualType.sliceParams?, sliceParamsVG] using h
  | q :: qs, ts, h => by
    simp only [Slice.QualType.sliceParams?] at h
    simp only [sliceParamsVG]
    revert h
    cases hq : Slice.sigPart? q (Slice.QualType.slice? es q) with
    | none => intro h; cases h
    | some t =>
      cases hqs : Slice.QualType.sliceParams? es qs with
      | none => intro h; cases h
      | some ts' => intro h; rw [sigPart_selG hq, sliceParamsVG_of hqs]; exact h

/-- `sigSelG` is the slice's view of a signature's part. -/
theorem sigSelG_eq {es : Array EnumInfo} (q : QualType) :
    sigSelG es q = if Slice.volPtrTy q then Slice.QualType.sliceV? es q else Slice.QualType.slice? es q := by
  unfold sigSelG; rw [volPtrG_eq]

/-- `sliceParamsVG` is the slice's `QualType.sliceParamsV?`. -/
theorem sliceParamsVG_eq {es : Array EnumInfo} : ∀ ps : List QualType, sliceParamsVG es ps = Slice.QualType.sliceParamsV? es ps
  | [] => rfl
  | q :: qs => by
    simp only [sliceParamsVG, Slice.QualType.sliceParamsV?, sigSelG_eq, sliceParamsVG_eq qs]
    cases Slice.sigPart? q (if Slice.volPtrTy q = true then Slice.QualType.sliceV? es q else Slice.QualType.slice? es q) <;>
      cases Slice.QualType.sliceParamsV? es qs <;> rfl

/-- `slicePG` is the slice's `QualType.sliceP?`. -/
theorem slicePG_eq {es : Array EnumInfo} (q : QualType) : slicePG es q = Slice.QualType.sliceP? es q := by
  unfold slicePG Slice.QualType.sliceP?; rw [volPtrG_eq]

/-- **The pointers to functions of `CType.sliceV?`**: their result and
parameters are of the views with the pointers to volatile. -/
theorem ctype_sliceV_fn {es : Array EnumInfo} {r : QualType} {ps : List QualType} {v p : Bool} {q : Quals} {w : Option String} {τ : Ty}
    (h : Slice.CType.sliceV? es (.pointer (.mk (.function (.mk r ps v p)) q w)) = some τ) :
    Slice.plainQuals q = true ∧ (p || (ps.isEmpty && !v)) = true ∧
      ∃ r' ps', Slice.fnRet? r (Slice.sigPart? r (sigSelG es r)) = some r' ∧
      sliceParamsVG es ps = some ps' ∧ τ = .ptr (.fn r' (if v then ps'.vaEnd else ps')) := by
  simp only [Slice.CType.sliceV?] at h
  split at h
  · rename_i hc
    simp only [Bool.and_eq_true] at hc
    rw [← sigSelG_eq, ← sliceParamsVG_eq] at h
    revert h
    cases hr : Slice.fnRet? r (Slice.sigPart? r (sigSelG es r)) <;>
      cases hps : sliceParamsVG es ps <;> simp only [reduceCtorEq, false_implies]
    intro h; cases h
    exact ⟨hc.1, hc.2, _, _, rfl, rfl, rfl⟩
  · cases h

/-! ### `slice?` is a part of `sliceV?` -/

mutual
theorem ctype_sliceV_of {es : Array EnumInfo} : ∀ {t : CType} {τ : Ty}, Slice.CType.slice? es t = some τ → Slice.CType.sliceV? es t = some τ
  | .int k, _, h => by simpa only [Slice.CType.slice?, Slice.CType.sliceV?] using h
  | .pointer (.mk (.composite c) q _), _, h | .pointer (.mk .void q _), _, h => by
    simp only [Slice.CType.slice?, Slice.CType.sliceV?] at h ⊢
    split at h
    · simp only [sliceQualsAt_of (by assumption), ↓reduceIte]; exact h
    · cases h
  | .pointer (.mk (.function (.mk r ps v p)) q w), _, h => by
    simp only [Slice.CType.slice?] at h
    simp only [Slice.CType.sliceV?]
    split at h
    · rename_i hc
      simp only [hc, ↓reduceIte]
      revert h
      cases hr : Slice.fnRet? r (Slice.sigPart? r (Slice.QualType.slice? es r)) <;>
        cases hps : Slice.QualType.sliceParams? es ps <;> simp only [reduceCtorEq, false_implies]
      rw [← sigSelG_eq, ← sliceParamsVG_eq, fnRet_selG hr, sliceParamsVG_of hps]; exact id
    · cases h
  | .pointer (.mk (.array e n) q w), _, h | .pointer (.mk (.int k) q w), _, h
  | .pointer (.mk (.pointer p) q w), _, h | .pointer (.mk (.float k) q w), _, h
  | .pointer (.mk (.enum k) q w), _, h | .pointer (.mk (.complex k) q w), _, h
  | .pointer (.mk .nullptr q w), _, h | .pointer (.mk (.atomic k a b) q w), _, h => by
    simp only [Slice.CType.slice?, Slice.CType.sliceV?] at h ⊢
    obtain ⟨σ, h1, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [elemV_of h1]; rfl
  | .enum _, _, h => by simpa only [Slice.CType.slice?, Slice.CType.sliceV?] using h
  | .void, _, h | .float _, _, h | .array .., _, h | .function _, _, h | .composite _, _, h
  | .complex _, _, h | .nullptr, _, h | .atomic .., _, h => by
    simp [Slice.CType.slice?] at h

theorem elemV_of {es : Array EnumInfo} : ∀ {q : QualType} {τ : Ty}, Slice.QualType.elem? es q = some τ → Slice.QualType.elemV? es q = some τ
  | .mk (.array e (.fixed n)) q _, _, h => by
    rcases Slice.notComp_or e with ⟨c, q', w', rfl⟩ | hnc
    · rw [Slice.elem_arr_comp] at h; rw [Slice.elemV_arr_comp]
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        simp only [sliceQualsAt_of hc.1.1.1, hc.1.1.2, hc.1.2, hc.2, Bool.and_self, ↓reduceIte]
        exact h
      · cases h
    rw [Slice.elem_arr hnc] at h; rw [Slice.elemV_arr hnc]
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      simp only [sliceQualsAt_of hc.1, hc.2, Bool.and_self, ↓reduceIte]
      obtain ⟨σ, h1, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [elemV_of h1]; rfl
    · cases h
  | .mk (.float .float) q _, _, h | .mk (.float .double) q _, _, h => by
    simpa only [Slice.QualType.elem?, Slice.QualType.elemV?] using h
  | .mk (.array e .incomplete) q _, _, h | .mk (.array e (.variable _)) q _, _, h
  | .mk (.array e .unspecified) q _, _, h | .mk (.float .longDouble) q _, _, h
  | .mk (.int k) q _, _, h | .mk (.pointer p) q _, _, h | .mk .void q _, _, h
  | .mk (.function f) q _, _, h | .mk (.composite c) q _, _, h | .mk (.enum k) q _, _, h
  | .mk (.complex k) q _, _, h | .mk .nullptr q _, _, h | .mk (.atomic k a b) q _, _, h => by
    simp only [Slice.QualType.elem?, Slice.QualType.elemV?] at h ⊢
    split at h
    · simp only [sliceQualsAt_of (by assumption), ↓reduceIte]; exact ctype_sliceV_of h
    · cases h
end

/-- **`slice?` is a part of `sliceV?`.** -/
theorem sliceV?_of_slice? {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) :
    Slice.QualType.sliceV? es q = some τ := by
  obtain ⟨t, qs, w⟩ := q
  simp only [Slice.QualType.slice?, Slice.QualType.sliceV?] at h ⊢
  split at h
  · simp only [sliceQualsAt_of (by assumption), ↓reduceIte]; exact ctype_sliceV_of h
  · cases h

/-- `slice?` is a part of `sliceAt? vol` at either flag. -/
theorem sliceAt_of_slice {es : Array EnumInfo} {vo : Bool} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) :
    Slice.QualType.sliceAt? es vo q = some τ := by
  cases vo
  · exact h
  · exact sliceV?_of_slice? h

/-! ### `sliceV?` is `slice?` without `volatile` -/

mutual
/-- No `volatile` anywhere in a `CType`: on no pointee, array element,
function result or parameter, at any depth. -/
def noVolC : CType → Bool
  | .pointer q => noVolQ q
  | .array e _ => noVolQ e
  | .function (.mk r ps _ _) => noVolQ r && noVolL ps
  | _ => true

/-- No `volatile` anywhere in a qualified type (`noVolC`), nor on it. -/
def noVolQ : QualType → Bool
  | .mk t q _ => !q.volatile && noVolC t

/-- No `volatile` anywhere in a list of qualified types (`noVolQ`). -/
def noVolL : List QualType → Bool
  | [] => true
  | q :: qs => noVolQ q && noVolL qs
end

theorem noVolQ_iff {t : CType} {q : Quals} {w : Option String} :
    noVolQ (.mk t q w) = true ↔ q.volatile = false ∧ noVolC t = true := by
  simp [noVolQ]

theorem noVolC_ptr {p : QualType} : noVolC (.pointer p) = noVolQ p := by simp [noVolC]

theorem sliceQualsAt_noVol {b : Bool} {q : Quals} (h : q.volatile = false) :
    Slice.sliceQualsAt b q = Slice.sliceQuals q := by
  simp [Slice.sliceQualsAt, Slice.sliceQuals, h]

theorem hasVolatile_noVol : ∀ {q : QualType}, noVolQ q = true → C.hasVolatile q = false
  | .mk (.array e _) q _, h => by
    simp only [noVolQ, noVolC, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [C.hasVolatile, h.1, hasVolatile_noVol h.2]
  | .mk .void _ _, h | .mk (.int _) _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h
  | .mk (.complex _) _ _, h | .mk (.pointer _) _ _, h | .mk (.function _) _ _, h
  | .mk (.composite _) _ _, h | .mk .nullptr _ _, h | .mk (.atomic ..) _ _, h => by
    simp only [noVolQ, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp [C.hasVolatile, h.1]

theorem volPtrTy_noVol : ∀ {q : QualType}, noVolQ q = true → Slice.volPtrTy q = false
  | .mk (.pointer (.mk .void pq pw)) _ _, h => by
    have h2 := (noVolQ_iff.1 (noVolC_ptr ▸ (noVolQ_iff.1 h).2)).1
    simp [Slice.volPtrTy, h2]
  | .mk (.pointer (.mk (.pointer p) pq pw)) q _, h => by
    have h' := noVolC_ptr ▸ (noVolQ_iff.1 h).2
    simp [Slice.volPtrTy, volPtrTy_noVol h', hasVolatile_noVol h']
  | .mk (.pointer (.mk (.int _) pq pw)) _ _, h | .mk (.pointer (.mk (.enum _) pq pw)) _ _, h
  | .mk (.pointer (.mk (.float _) pq pw)) _ _, h | .mk (.pointer (.mk (.complex _) pq pw)) _ _, h
  | .mk (.pointer (.mk (.array ..) pq pw)) _ _, h | .mk (.pointer (.mk (.function _) pq pw)) _ _, h
  | .mk (.pointer (.mk (.composite _) pq pw)) _ _, h | .mk (.pointer (.mk .nullptr pq pw)) _ _, h
  | .mk (.pointer (.mk (.atomic ..) pq pw)) _ _, h => by
    have h' := noVolC_ptr ▸ (noVolQ_iff.1 h).2
    simp [Slice.volPtrTy, hasVolatile_noVol h']
  | .mk .void _ _, _ | .mk (.int _) _ _, _ | .mk (.enum _) _ _, _ | .mk (.float _) _ _, _
  | .mk (.complex _) _ _, _ | .mk (.array ..) _ _, _ | .mk (.function _) _ _, _ | .mk (.composite _) _ _, _
  | .mk .nullptr _ _, _ | .mk (.atomic ..) _ _, _ => by simp [Slice.volPtrTy]

mutual
theorem ctype_sliceV_eq_slice_of_noVol {es : Array EnumInfo} : ∀ {t : CType}, noVolC t = true → Slice.CType.sliceV? es t = Slice.CType.slice? es t
  | .int k, _ => by simp only [Slice.CType.slice?, Slice.CType.sliceV?]
  | .pointer (.mk (.composite c) q _), h | .pointer (.mk .void q _), h => by
    simp only [noVolC, noVolQ, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [Slice.CType.slice?, Slice.CType.sliceV?, sliceQualsAt_noVol h.1]
  | .pointer (.mk (.function (.mk r ps v p)) q w), h => by
    simp only [noVolC, noVolQ, Bool.and_eq_true] at h
    simp only [Slice.CType.slice?, Slice.CType.sliceV?, volPtrTy_noVol h.2.1, Bool.false_eq_true,
      ↓reduceIte, sliceParamsV_eq_noVol h.2.2]
  | .pointer (.mk (.array e n) q w), h | .pointer (.mk (.int k) q w), h
  | .pointer (.mk (.pointer p) q w), h | .pointer (.mk (.float k) q w), h
  | .pointer (.mk (.enum k) q w), h | .pointer (.mk (.complex k) q w), h
  | .pointer (.mk .nullptr q w), h | .pointer (.mk (.atomic k a b) q w), h => by
    simp only [noVolC] at h
    simp only [Slice.CType.slice?, Slice.CType.sliceV?, elemV_eq_noVol h]
  | .void, _ | .float _, _ | .array .., _ | .function _, _ | .composite _, _
  | .enum _, _ | .complex _, _ | .nullptr, _ | .atomic .., _ => by
    simp [Slice.CType.slice?, Slice.CType.sliceV?]

theorem elemV_eq_noVol {es : Array EnumInfo} : ∀ {q : QualType}, noVolQ q = true → Slice.QualType.elemV? es q = Slice.QualType.elem? es q
  | .mk (.array (.mk et eq ew) (.fixed n)) q _, h => by
    obtain ⟨h1, h2⟩ := noVolQ_iff.1 h
    have h2' : noVolQ (.mk et eq ew) = true := by simpa only [noVolC] using h2
    cases et
    case composite c => rw [Slice.QualType.elemV?.eq_1, Slice.QualType.elem?.eq_1, sliceQualsAt_noVol h1]
    all_goals
      rw [Slice.QualType.elemV?.eq_2 _ _ _ _ _ (fun _ _ _ h => by cases h),
        Slice.QualType.elem?.eq_2 _ _ _ _ _ (fun _ _ _ h => by cases h), sliceQualsAt_noVol h1, elemV_eq_noVol h2']
  | .mk (.float .float) q _, _ | .mk (.float .double) q _, _ => by
    simp only [Slice.QualType.elem?, Slice.QualType.elemV?]
  | .mk (.array e .incomplete) q _, h | .mk (.array e (.variable _)) q _, h
  | .mk (.array e .unspecified) q _, h | .mk (.float .longDouble) q _, h
  | .mk (.int _) q _, h | .mk (.pointer _) q _, h | .mk .void q _, h
  | .mk (.function _) q _, h | .mk (.composite _) q _, h | .mk (.enum _) q _, h
  | .mk (.complex _) q _, h | .mk .nullptr q _, h | .mk (.atomic ..) q _, h => by
    simp only [noVolQ, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [Slice.QualType.elem?, Slice.QualType.elemV?, sliceQualsAt_noVol h.1,
      ctype_sliceV_eq_slice_of_noVol h.2]

/-- **`sliceV?` is `slice?` on a type with no `volatile`** (`noVolQ`: on
it, its pointees, array elements, function results and parameters, at
any depth): `volatile` is all that `sliceV?` admits beyond `slice?`. -/
theorem sliceV_eq_slice_of_noVol {es : Array EnumInfo} : ∀ {q : QualType}, noVolQ q = true → Slice.QualType.sliceV? es q = Slice.QualType.slice? es q
  | .mk t q _, h => by
    simp only [noVolQ, Bool.and_eq_true, Bool.not_eq_true'] at h
    simp only [Slice.QualType.slice?, Slice.QualType.sliceV?, sliceQualsAt_noVol h.1,
      ctype_sliceV_eq_slice_of_noVol h.2]

theorem sliceParamsV_eq_noVol {es : Array EnumInfo} : ∀ {ps : List QualType}, noVolL ps = true →
    Slice.QualType.sliceParamsV? es ps = Slice.QualType.sliceParams? es ps
  | [], _ => rfl
  | q :: qs, h => by
    simp only [noVolL, Bool.and_eq_true] at h
    simp only [Slice.QualType.sliceParamsV?, Slice.QualType.sliceParams?, volPtrTy_noVol h.1,
      Bool.false_eq_true, ↓reduceIte, sliceParamsV_eq_noVol h.2]
end

section
/-! Instances: `int`, `int *`, `int **`, `int[3]`, `void *`, `int (*)(int)`,
and a pointer to a structure. -/
private abbrev iq : QualType := .mk (.int .int) {} none
private abbrev pq (q : QualType) : QualType := .mk (.pointer q) {} none

example  {es : Array EnumInfo}: Slice.QualType.sliceV? es iq = Slice.QualType.slice? es iq := sliceV_eq_slice_of_noVol (by decide)
example  {es : Array EnumInfo}: Slice.QualType.sliceV? es (pq iq) = Slice.QualType.slice? es (pq iq) := sliceV_eq_slice_of_noVol (by decide)
example  {es : Array EnumInfo}: Slice.QualType.sliceV? es (pq (pq iq)) = Slice.QualType.slice? es (pq (pq iq)) :=
  sliceV_eq_slice_of_noVol (by decide)
example  {es : Array EnumInfo}: Slice.QualType.sliceV? es (.mk (.array iq (.fixed 3)) {} none) =
    Slice.QualType.slice? es (.mk (.array iq (.fixed 3)) {} none) := sliceV_eq_slice_of_noVol (by decide)
example  {es : Array EnumInfo}: Slice.QualType.sliceV? es (pq (.mk .void {} none)) = Slice.QualType.slice? es (pq (.mk .void {} none)) :=
  sliceV_eq_slice_of_noVol (by decide)
example  {es : Array EnumInfo}: Slice.QualType.sliceV? es (pq (.mk (.function (.mk iq [iq] false true)) {} none)) =
    Slice.QualType.slice? es (pq (.mk (.function (.mk iq [iq] false true)) {} none)) := sliceV_eq_slice_of_noVol (by decide)
example  {es : Array EnumInfo}: Slice.QualType.sliceV? es (pq (.mk (.composite 0) {} none)) =
    Slice.QualType.slice? es (pq (.mk (.composite 0) {} none)) := sliceV_eq_slice_of_noVol (by decide)
-- and a `const`-qualified pointee, `const int *`
example  {es : Array EnumInfo}: Slice.QualType.sliceV? es (pq (.mk (.int .int) { const := true } none)) =
    Slice.QualType.slice? es (pq (.mk (.int .int) { const := true } none)) := sliceV_eq_slice_of_noVol (by decide)
-- the premise is needed: they differ at `volatile int *`
example : Slice.QualType.sliceV? #[] (pq (.mk (.int .int) { volatile := true } none)) ≠
    Slice.QualType.slice? #[] (pq (.mk (.int .int) { volatile := true } none)) := by decide
end

/-- A value type of `slicePG` is one of `sliceV?`. -/
theorem sliceV_of_slicePG {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : slicePG es q = some τ) :
    Slice.QualType.sliceV? es q = some τ := by
  unfold slicePG at h
  split at h
  · exact h
  · exact sliceV?_of_slice? h

theorem sliceP_noneG {es : Array EnumInfo} {q : QualType} (h : Slice.QualType.sliceV? es q = none) : slicePG es q = none := by
  cases h' : slicePG es q with
  | none => rfl
  | some τ => rw [sliceV_of_slicePG h'] at h; cases h

/-- A value type of the slice (`sliceP?`, #1190 (a)) is one of `sliceV?`. -/
theorem sliceV_of_sliceP {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceP? es q = some τ) :
    Slice.QualType.sliceV? es q = some τ :=
  sliceV_of_slicePG (by rw [slicePG_eq]; exact h)

theorem sliceP_none {es : Array EnumInfo} {q : QualType} (h : Slice.QualType.sliceV? es q = none) : Slice.QualType.sliceP? es q = none := by
  rw [← slicePG_eq]; exact sliceP_noneG h

/-! ### Facts of the shape -/

theorem sliceAt_ne_comp {es : Array EnumInfo} {vo : Bool} {q : QualType} {c : Nat} (h : Slice.QualType.sliceAt? es vo q = some (.comp c)) :
    False := by
  obtain ⟨_, _, _, -, ⟨_, -, -, h'⟩ | ⟨_, _, -, h'⟩⟩ := sliceAt_shape h <;> cases h'

theorem sliceAt_ne_voidTy {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Slice.QualType.sliceAt? es vo q = some .void) : False := by
  obtain ⟨_, _, _, -, ⟨_, -, -, h'⟩ | ⟨_, _, -, h'⟩⟩ := sliceAt_shape h <;> cases h'

theorem sliceAt_ne_arr {es : Array EnumInfo} {vo : Bool} {q : QualType} {t : Ty} {n : Nat}
    (h : Slice.QualType.sliceAt? es vo q = some (.arr t n)) : False := by
  obtain ⟨_, _, _, -, ⟨_, -, -, h'⟩ | ⟨_, _, -, h'⟩⟩ := sliceAt_shape h <;> cases h'

theorem sliceAt_ne_flt {es : Array EnumInfo} {vo : Bool} {q : QualType} {k : FloatKind} (h : Slice.QualType.sliceAt? es vo q = some (.flt k)) :
    False := by
  obtain ⟨_, _, _, -, ⟨_, -, -, h'⟩ | ⟨_, _, -, h'⟩⟩ := sliceAt_shape h <;> cases h'

theorem sliceAt_ne_vla {es : Array EnumInfo} {vo : Bool} {q : QualType} {t : Ty} (h : Slice.QualType.sliceAt? es vo q = some (.vla t)) :
    False := by
  obtain ⟨_, _, _, -, ⟨_, -, -, h'⟩ | ⟨_, _, -, h'⟩⟩ := sliceAt_shape h <;> cases h'

theorem sliceAt_ne_fn {es : Array EnumInfo} {vo : Bool} {q : QualType} {r : Ty} {ps : Slice.TyList} :
    Slice.QualType.sliceAt? es vo q ≠ some (.fn r ps) := by
  intro h
  obtain ⟨_, _, _, -, ⟨_, -, -, h'⟩ | ⟨_, _, -, h'⟩⟩ := sliceAt_shape h <;> cases h'

/-- The lowering's scalar type of a slice type, at either flag. -/
theorem styOf?_sliceAt {es : Array EnumInfo} {vo : Bool} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceAt? es vo q = some τ) :
    styOf? es Target.x86_64_linux q.ty = some (sty τ) := by
  obtain ⟨t, qs, w, rfl, ⟨k, hk, rfl | ⟨e, rfl, he⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩⟩ := sliceAt_shape h
  · exact styOf?_int hk
  · simp only [QualType.ty, styOf?, he, Option.bind_some]
    cases k <;> first | exact absurd rfl (Slice.enumSliceKind?_ne_bool he) | rfl | cases hk
  · rfl

theorem alignOf_sliceAt {es : Array LeanCFrontend.Ast.EnumInfo} {vo : Bool} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceAt? es vo q = some τ) :
    (C.alignOf Target.x86_64_linux es q.ty).isSome := by
  obtain ⟨t, qs, w, rfl, ⟨k, hk, rfl | ⟨e, rfl, he⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩⟩ := sliceAt_shape h
  · rfl
  · simp [QualType.ty, C.alignOf, C.scalarAlign, Slice.enumSliceKind?_enumKind he]
  · rfl

theorem sliceAt_not_float {es : Array EnumInfo} {vo : Bool} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceAt? es vo q = some τ) :
    ∀ k, q.ty ≠ .float k := by
  obtain ⟨t, qs, w, rfl, ⟨k, hk, rfl | ⟨e, rfl, -⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩⟩ := sliceAt_shape h <;>
    intro k h <;> cases h

theorem styOf?_sliceAtFl {es : Array EnumInfo} {vo fl : Bool} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceAt? es vo q = some τ) :
    styOf? es Target.x86_64_linux q.ty fl = some (sty τ) := by
  cases fl
  · exact styOf?_sliceAt h
  · rw [styOf?_true (sliceAt_not_float h), styOf?_sliceAt h]

theorem sliceAt_voidTy {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : q.ty = .void) : Slice.QualType.sliceAt? es vo q = none := by
  cases hs : Slice.QualType.sliceAt? es vo q with
  | none => rfl
  | some τ =>
    obtain ⟨t, qs, w, rfl, ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨q', τ', rfl, -⟩⟩ := sliceAt_shape hs <;> cases h

theorem sliceAt_voidTy_ne {es : Array EnumInfo} {vo : Bool} {q : QualType} {τ : Ty} (hv : q.ty = .void)
    (h : Slice.QualType.sliceAt? es vo q = some τ) : False := by
  rw [sliceAt_voidTy hv] at h; cases h

theorem sliceAt_void {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Slice.isVoidTy q = true) : Slice.QualType.sliceAt? es vo q = none := by
  cases hs : Slice.QualType.sliceAt? es vo q with
  | none => rfl
  | some τ =>
    obtain ⟨t, qs, w, rfl, ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨q', τ', rfl, -⟩⟩ := sliceAt_shape hs <;> simp [Slice.isVoidTy] at h

theorem sliceAt_comp {es : Array EnumInfo} {vo : Bool} {q : QualType} {c : Nat} (h : q.ty = .composite c) :
    Slice.QualType.sliceAt? es vo q = none := by
  cases hs : Slice.QualType.sliceAt? es vo q with
  | none => rfl
  | some τ =>
    obtain ⟨t, qs, w, rfl, ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨q', τ', rfl, -⟩⟩ := sliceAt_shape hs <;> cases h

/-! ### The typing's views at the flag -/

theorem tyOf_eq {es : Array EnumInfo} (e : Ast.Expr) (vo : Bool) : Typed.tyOf es e vo = Slice.QualType.sliceAt? es vo e.ty := by
  cases vo <;> rfl

theorem sliceAt_int {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsInt es q vo = true) :
    Slice.QualType.sliceAt? es vo q = some (.int .int) := by
  cases vo <;> simpa [Typed.qIsInt] using h

theorem sliceAt_bool {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsBool es q vo = true) :
    Slice.QualType.sliceAt? es vo q = some (.int .bool) := by
  cases vo <;> simpa [Typed.qIsBool] using h

theorem sliceAt_intTy {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsIntTy es q vo = true) :
    ∃ k, Slice.QualType.sliceAt? es vo q = some (.int k) := by
  cases vo
  · exact slice_intTy h
  · unfold Typed.qIsIntTy at h; simp only at h
    split at h
    · exact ⟨_, by assumption⟩
    · cases h

theorem sliceAt_ptr {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsPtr es q vo = true) :
    ∃ τ, Slice.QualType.sliceAt? es vo q = some (.ptr τ) := by
  cases vo
  · exact slice_ptr h
  · unfold Typed.qIsPtr at h; simp only at h
    split at h
    · cases h
    · exact ⟨_, by assumption⟩
    · cases h

theorem intAt_of {es : Array EnumInfo} {vo : Bool} {e : Ast.Expr} (h : Typed.isInt es e vo = true) :
    Slice.QualType.sliceAt? es vo e.ty = some (.int .int) := by
  cases vo <;> simpa [Typed.isInt, Typed.tyOf] using h

theorem intTyAt_of {es : Array EnumInfo} {vo : Bool} {e : Ast.Expr} (h : Typed.isIntTy es e vo = true) :
    ∃ k, Slice.QualType.sliceAt? es vo e.ty = some (.int k) :=
  sliceAt_intTy (q := e.ty) h

theorem ptrAt_of {es : Array EnumInfo} {vo : Bool} {e : Ast.Expr} (h : Typed.isPtr es e vo = true) :
    ∃ τ, Slice.QualType.sliceAt? es vo e.ty = some (.ptr τ) := by
  unfold Typed.isPtr at h; rw [tyOf_eq] at h
  split at h
  · cases h
  · exact ⟨_, by assumption⟩
  · cases h

/-- `isPtr_inv`, at either flag `vol`. -/
theorem isPtr_invAt {es : Array EnumInfo} {vo : Bool} {e : Ast.Expr} (h : Typed.isPtr es e vo = true) :
    ∃ τ, Slice.QualType.sliceAt? es vo e.ty = some (.ptr τ) ∧ ∀ r ps, τ ≠ .fn r ps := by
  unfold Typed.isPtr at h; rw [tyOf_eq] at h
  split at h
  · cases h
  · rename_i τ hn hτ; exact ⟨τ, hτ, hn⟩
  · cases h

theorem scalarAt_of {es : Array EnumInfo} {vo : Bool} {e : Ast.Expr} (h : Typed.isScalar es e vo = true) :
    ∃ τ, Slice.QualType.sliceAt? es vo e.ty = some τ := by
  unfold Typed.isScalar at h; rw [tyOf_eq] at h; exact Option.isSome_iff_exists.mp h

/-- A slice type that is a function pointer is a pointer type. -/
theorem fnPtrTy_ptr {σ : Option Ty} (h : σ.any Slice.Ty.isFnPtr = true) : ∃ τ, σ = some (.ptr τ) := by
  cases σ with
  | none => cases h
  | some σ => cases σ <;> first | exact ⟨_, rfl⟩ | simp [Slice.Ty.isFnPtr] at h

theorem fnPtrAt_of {es : Array EnumInfo} {vo : Bool} {e : Ast.Expr} (h : Typed.isFnPtrE es e vo = true) :
    ∃ τ, Slice.QualType.sliceAt? es vo e.ty = some (.ptr τ) := by
  unfold Typed.isFnPtrE at h; rw [tyOf_eq] at h; exact fnPtrTy_ptr h

theorem ptrOrFnAt_of {es : Array EnumInfo} {vo : Bool} {e : Ast.Expr} (h : (Typed.isPtr es e vo || Typed.isFnPtrE es e vo) = true) :
    ∃ τ, Slice.QualType.sliceAt? es vo e.ty = some (.ptr τ) :=
  (Bool.or_eq_true_iff.1 h).elim ptrAt_of fnPtrAt_of

/-- At `vol := false`, the views are those without the flag. -/
@[simp] theorem tyOf_false {es : Array EnumInfo} (e : Ast.Expr) : Typed.tyOf es e false = Typed.tyOf es e := rfl

/-! ### The value of a lowered expression, at the flag -/

/-- `ValOk` at the flag `vol`: if `ty` is a type of `sliceAt? vol`, a
value of its lowered type. -/
def ValOkAt (es : Array EnumInfo) (vo : Bool) (ty : QualType) (r : Option AExpr) : Prop :=
  ∀ τ, Slice.QualType.sliceAt? es vo ty = some τ → ∃ v, r = some v ∧ v.1 = sty τ

theorem valOkAt_false {es : Array EnumInfo} {ty : QualType} {r : Option AExpr} : ValOkAt es false ty r ↔ ValOk es ty r := Iff.rfl

/-- `ValOkAt true` is the stronger: `slice?` is a part of `sliceV?`. -/
theorem ValOkAt.valOk {es : Array EnumInfo} {vo : Bool} {ty : QualType} {r : Option AExpr} (h : ValOkAt es vo ty r) : ValOk es ty r :=
  fun τ hτ => h τ (sliceAt_of_slice hτ)

theorem valOkAt_some {es : Array EnumInfo} {vo : Bool} {ty : QualType} {v : AExpr}
    (h : ∀ τ, Slice.QualType.sliceAt? es vo ty = some τ → v.1 = sty τ) : ValOkAt es vo ty (some v) :=
  fun τ hτ => ⟨v, rfl, h τ hτ⟩

theorem valOkAt_none {es : Array EnumInfo} {vo : Bool} {ty : QualType} (h : Slice.QualType.sliceAt? es vo ty = none) : ValOkAt es vo ty none :=
  fun τ hτ => by rw [h] at hτ; cases hτ

theorem valOkAt_congr {es : Array EnumInfo} {vo : Bool} {ty ty' : QualType} {r : Option AExpr}
    (h : Slice.QualType.sliceAt? es vo ty' = Slice.QualType.sliceAt? es vo ty) (hr : ValOkAt es vo ty r) : ValOkAt es vo ty' r :=
  fun τ hτ => hr τ (h ▸ hτ)

theorem valOkAt_retag {es : Array EnumInfo} {vo : Bool} {ty : QualType} {t : Sty} {x y : Expr t} (h : ValOkAt es vo ty (some ⟨t, x⟩)) :
    ValOkAt es vo ty (some ⟨t, y⟩) :=
  valOkAt_some fun τ hτ => by obtain ⟨_, hv, ht⟩ := h τ hτ; cases hv; exact ht

theorem valOkAt_sty {es : Array EnumInfo} {vo : Bool} {ty : QualType} {τ : Ty} (hτ : Slice.QualType.sliceAt? es vo ty = some τ)
    (e : Expr (sty τ)) : ValOkAt es vo ty (some ⟨sty τ, e⟩) :=
  valOkAt_some fun τ' h' => by rw [hτ] at h'; cases h'; rfl

theorem valOkAt_styOf {es : Array EnumInfo} {vo : Bool} {ty : QualType} {t : Sty} (h : styOf? es Target.x86_64_linux ty.ty = some t)
    (x : Expr t) : ValOkAt es vo ty (some ⟨t, x⟩) :=
  valOkAt_some fun τ hτ => by rw [styOf?_sliceAt hτ] at h; cases h; rfl

theorem valOkAt_int {es : Array EnumInfo} {vo : Bool} {ty : QualType} (h : Typed.qIsInt es ty vo = true) (e : Expr .cint) :
    ValOkAt es vo ty (some ⟨.cint, e⟩) :=
  valOkAt_some fun τ hτ => by rw [sliceAt_int h] at hτ; cases hτ; rfl

theorem valOkAt_bool {es : Array EnumInfo} {vo : Bool} {ty : QualType} (h : Typed.qIsBool es ty vo = true) (e : Expr (.int .b8 false)) :
    ValOkAt es vo ty (some ⟨.int .b8 false, e⟩) :=
  valOkAt_some fun τ hτ => by rw [sliceAt_bool h] at hτ; cases hτ; rfl

theorem valOkAt_ptr {es : Array EnumInfo} {vo : Bool} {ty : QualType} (h : Typed.qIsPtr es ty vo = true) (e : Expr .ptr) :
    ValOkAt es vo ty (some ⟨.ptr, e⟩) :=
  valOkAt_some fun τ hτ => by
    obtain ⟨τ', h'⟩ := sliceAt_ptr h
    rw [h'] at hτ; cases hτ; rfl

/-- Any pointer slice type is lowered as a pointer. -/
theorem valOkAt_ptrTy {es : Array EnumInfo} {vo : Bool} {ty : QualType} (h : ∃ τ, Slice.QualType.sliceAt? es vo ty = some (.ptr τ))
    (e : Expr .ptr) : ValOkAt es vo ty (some ⟨.ptr, e⟩) :=
  valOkAt_some fun τ hτ => by
    obtain ⟨τ', h'⟩ := h
    rw [h'] at hτ; cases hτ; rfl

theorem valOkAt_fnPtr {es : Array EnumInfo} {vo : Bool} {ty : QualType} (h : Typed.qIsFnPtr es ty vo = true) (e : Expr .ptr) :
    ValOkAt es vo ty (some ⟨.ptr, e⟩) := by
  have h' : (Slice.QualType.sliceAt? es vo ty).any Slice.Ty.isFnPtr = true := by cases vo <;> exact h
  exact valOkAt_ptrTy (fnPtrTy_ptr h') e

theorem valOkAt_ptrFn {es : Array EnumInfo} {vo : Bool} {ty : QualType} (h : (Typed.qIsPtr es ty vo || Typed.qIsFnPtr es ty vo) = true)
    (e : Expr .ptr) : ValOkAt es vo ty (some ⟨.ptr, e⟩) :=
  (Bool.or_eq_true_iff.1 h).elim (fun h => valOkAt_ptr h e) (fun h => valOkAt_fnPtr h e)

/-- A pointer to `void` (`Typed.qIsVoidPtr`, of any qualifiers) is
lowered as a pointer, at either flag. -/
theorem valOkAt_voidPtr {es : Array EnumInfo} {vo : Bool} {ty : QualType} (h : Typed.qIsVoidPtr ty = true) (e : Expr .ptr) :
    ValOkAt es vo ty (some ⟨.ptr, e⟩) :=
  valOkAt_some fun τ hτ => by
    obtain ⟨t, qs, w, rfl, ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨q', τ', rfl, rfl⟩⟩ := sliceAt_shape hτ
    · simp [Typed.qIsVoidPtr, C.fromVoidPtr, QualType.ty] at h
    · simp [Typed.qIsVoidPtr, C.fromVoidPtr, QualType.ty] at h
    · rfl


/-! ### Typing predicates at the flag `vol` -/

/-- `ne_bool_of` at the flag `vol`. -/
theorem ne_bool_ofAt {es : Array EnumInfo} {vo : Bool} {q : QualType} {k : IntKind} (hi : Typed.qIsIntTy es q vo = true)
    (hb : Typed.qIsBool es q vo = false) (hq : q.ty = .int k) : k ≠ .bool := by
  rintro rfl
  obtain ⟨k', hk'⟩ := sliceAt_intTy hi
  obtain ⟨t, qs, w, rfl, ⟨k'', -, rfl | ⟨_, rfl, -⟩, h⟩ | ⟨_, _, rfl, h⟩⟩ := sliceAt_shape hk'
  · simp only [QualType.ty, CType.int.injEq] at hq; subst hq; cases h
    have : Typed.qIsBool es (QualType.mk (.int .bool) qs w) vo = true := by
      cases vo <;> simpa [Typed.qIsBool, Slice.QualType.sliceAt?] using hk'
    rw [this] at hb; cases hb
  · cases hq
  · cases hq

/-- `intTy_ty` at the flag `vol`: an integer type, or an enumerated
type of the slice (docs/design/ENUMS.md E3-i) of that compatible kind. -/
theorem intTy_tyAt {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.qIsIntTy es q vo = true) :
    ∃ k, q.ty = .int k ∨ ∃ e, q.ty = .enum e ∧ Slice.enumSliceKind? es e = some k := by
  obtain ⟨k, hk⟩ := sliceAt_intTy h
  obtain ⟨t, qs, w, rfl, ⟨k', -, rfl | ⟨e, rfl, he⟩, -⟩ | ⟨_, _, rfl, h'⟩⟩ := sliceAt_shape hk
  · exact ⟨k', .inl rfl⟩
  · exact ⟨k', .inr ⟨e, rfl, he⟩⟩
  · cases h'

/-- `ne_bool_arith`, at either flag `vol`. -/
theorem ne_bool_arithAt {es : Array EnumInfo} {vo : Bool} {k : ArithKind} {q : QualType} {kc : IntKind}
    (h : Typed.arithOk k (Slice.QualType.sliceAt? es vo q) = true) (hq : q.ty = .int kc) : kc ≠ .bool := by
  rintro rfl
  cases hs : Slice.QualType.sliceAt? es vo q with
  | none => rw [hs] at h; cases h
  | some τ =>
    rw [hs] at h
    obtain ⟨t, qs, w, rfl, ⟨k', -, h1 | ⟨_, h1, -⟩, rfl⟩ | ⟨_, _, h1, _⟩⟩ := sliceAt_shape hs
    · simp only [QualType.ty] at hq; subst hq; cases h1; exact arithOk_not_bool h rfl
    · simp only [QualType.ty] at hq; subst hq; cases h1
    · simp only [QualType.ty] at hq; subst hq; cases h1

/-- `styOf?_slice_fl` at the flag `vol`: a slice type has the same
lowered type with the floats flag (it is no floating type). -/
theorem styOf?_sliceAt_fl {es : Array EnumInfo} {T : Target} {vo : Bool} {q : QualType} {τ : Ty} (fl : Bool)
    (h : Slice.QualType.sliceAt? es vo q = some τ) : styOf? es T q.ty fl = styOf? es T q.ty := by
  cases fl
  · rfl
  · obtain ⟨t, qs, w, rfl, ⟨k, -, rfl | ⟨_, rfl, -⟩, -⟩ | ⟨q', τ', rfl, -⟩⟩ := sliceAt_shape h
    · cases k <;> rfl
    · rfl
    · rfl

/-- `sliceAt? vol` is a part of `sliceV?` at either flag. -/
theorem sliceV_of_sliceAt {es : Array EnumInfo} {vo : Bool} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceAt? es vo q = some τ) :
    Slice.QualType.sliceV? es q = some τ := by
  cases vo
  · exact sliceV?_of_slice? h
  · exact h

theorem sliceV_isSome_of_sliceAt {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : (Slice.QualType.sliceAt? es vo q).isSome = true) :
    (Slice.QualType.sliceV? es q).isSome = true := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
  rw [sliceV_of_sliceAt hτ]; rfl

/-- `ValOkAt true` of a type of `sliceAt? vol`, from `ValOkAt vol`: one
type of the slice at either flag is the one of `sliceV?`. -/
theorem ValOkAt.toTrue {es : Array EnumInfo} {vo : Bool} {ty : QualType} {r : Option AExpr} {τ : Ty}
    (hs : Slice.QualType.sliceAt? es vo ty = some τ) (h : ValOkAt es vo ty r) : ValOkAt es true ty r := by
  intro τ' hτ'
  change Slice.QualType.sliceV? es ty = some τ' at hτ'
  rw [sliceV_of_sliceAt hs] at hτ'; cases hτ'
  exact h τ hs

/-- A floating type has no slice type of `sliceV?`. -/
theorem sliceV_float {es : Array EnumInfo} {q : QualType} {k : FloatKind} (h : q.ty = .float k) : Slice.QualType.sliceV? es q = none := by
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.ty] at h; subst h
  simp only [Slice.QualType.sliceV?, Slice.CType.sliceV?]; split <;> rfl

/-- `ValOkAt true` from `ValOkAt vol`, of a type of `sliceAt? vol` or a
floating type. -/
theorem ValOkAt.toTrue' {es : Array EnumInfo} {vo : Bool} {ty : QualType} {r : Option AExpr}
    (h : ValOkAt es vo ty r) (hs : (∃ τ, Slice.QualType.sliceAt? es vo ty = some τ) ∨ ∃ k, ty.ty = .float k) :
    ValOkAt es true ty r := by
  rcases hs with ⟨τ, hτ⟩ | ⟨k, hk⟩
  · exact h.toTrue hτ
  · intro τ hτ; change Slice.QualType.sliceV? es ty = some τ at hτ; rw [sliceV_float hk] at hτ; cases hτ

/-! ### Pointers to functions, and the signature types, at either flag -/

theorem elemV_ne_fn {es : Array EnumInfo} {q : QualType} {r : Slice.Ty} {ps : Slice.TyList} : Slice.QualType.elemV? es q ≠ some (.fn r ps) := by
  intro h
  obtain ⟨t, qs, w⟩ := q
  unfold Slice.QualType.elemV? at h
  split at h
  · split at h <;> cases h
  · split at h
    · obtain ⟨σ, -, h⟩ := Option.map_eq_some_iff.1 h; cases h
    · cases h
  · split at h <;> cases h
  · split at h <;> cases h
  · split at h
    · rcases ctype_sliceV h with ⟨_, -, -, h'⟩ | ⟨_, _, -, h'⟩ <;> cases h'
    · cases h

theorem isFnPtr_sliceV {es : Array EnumInfo} {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.sliceV? es q = some τ) :
    isFnPtr q.ty = τ.isFnPtr := by
  obtain ⟨t, qs, w, rfl, ht⟩ := sliceV_ty h
  show isFnPtr t = _
  unfold Slice.CType.sliceV? at ht
  split at ht
  · split at ht <;> cases ht; rfl
  · obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 ht; rfl
  · split at ht <;> cases ht; rfl
  · split at ht <;> cases ht; rfl
  · split at ht
    · split at ht <;> cases ht; rfl
    · cases ht
  · rename_i q hc hv hf
    obtain ⟨σ, hσ, rfl⟩ := Option.map_eq_some_iff.1 ht
    obtain ⟨t', qs', w'⟩ := q
    cases σ with
    | fn r ps => exact absurd hσ elemV_ne_fn
    | _ => cases t' <;> first | rfl | (rename_i f; cases f; exact (hf _ _ _ _ _ _ rfl).elim)
  · cases ht

theorem isFnPtr_sliceAt {es : Array EnumInfo} {vo : Bool} {q : QualType} {τ : Slice.Ty} (h : Slice.QualType.sliceAt? es vo q = some τ) :
    isFnPtr q.ty = τ.isFnPtr := by
  cases vo
  · exact isFnPtr_slice h
  · exact isFnPtr_sliceV h

/-- A parameter or result type `Typed.sigTyOk` accepts at the flag `vol`
is a slice type at it. -/
theorem sigTyOk_sliceAt {es : Array EnumInfo} {vo : Bool} {q : QualType} (h : Typed.sigTyOk es q vo = true) :
    (Slice.QualType.sliceAt? es vo q).isSome = true := by
  simp only [Typed.sigTyOk, Bool.and_eq_true] at h
  cases vo <;> exact h.2


end VerifiedCC.Proof.Lower
