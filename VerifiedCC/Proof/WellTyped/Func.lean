/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.Stmt
import VerifiedCC.Proof.WellTyped.Locals
import VerifiedCC.Proof.WellTyped.Binders
import VerifiedCC.Proof.WellTyped.Program

/-!
# `Typed` from `WellTyped`: function definitions

`Typed.func` of each function definition of a well-typed unit of the
slice (`func_of`), and so `Typed` of the unit (`typed_of`):

* the objects' types, sizes and alignments are the slice's checks of
  them (`Slice.checkLocal`, `Slice.checkCompObj`; `local_ok`);
* a parameter's type is of the slice, with the pointers to volatile
  (`sliceV?`), and has its prototype's `sliceV?` and floating types, which
  the slice checks (`Slice.checkProtoParams`, `param_ok`: the two are
  compatible, C17 6.7.6.3p15, but since fn-ptr F3e a nested function type
  may have a prototype in one and none in the other; a pointer to
  volatile has no function type in it); for a K&R definition, which the slice keeps
  only when the promotions leave each parameter's type unchanged, the
  passed type is the declared one up to top-level qualifiers and
  typedef names (the slice compares their erased types:
  `static int f(x) const int x;` is passed an `int`, C17 6.7.6.3p15);
* the body's facts are `stmt_of`'s, `scoped_of`'s, `jumps_of`'s,
  `labelsOk_of`'s and `names_nodup`'s.

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Check VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty plainQuals isVoidTy)
open VerifiedCC.Proof.Lower.SliceCheck (rej_append isEmpty_append reject_ne reject_append_ne foldl_empty foldl_empty' object_size
  ty_size_pos)

/-! ### The objects -/

theorem slice_size_dvd {es : Array EnumInfo} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) : 16 % τ.size = 0 := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  rcases Lower.ctype_slice ht with ⟨k, hk, rfl | ⟨eId, rfl, hes⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · cases k <;> simp [Slice.intKindOk] at hk <;> decide
  · cases k <;> simp [Slice.intKindOk] at hk <;> decide
  · simp [Slice.Ty.size]

theorem good_of_slice {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? es q = some τ) :
    Good cs es q := by
  have hq := slice_quals h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  simp only [QualType.quals] at hq
  have hv := sliceQuals_vol hq
  rcases Lower.ctype_slice ht with ⟨k, -, rfl | ⟨eId, rfl, hes⟩, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  all_goals
    refine ⟨by simp [hasVolatile_eq, Slice.QualType.volatileHeld, Slice.CType.volatileElem, hv], ?_⟩
    intro c hc; cases hc

theorem good_array {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {e : QualType} {n : ArrayLen} {qs : Quals} {w : Option String}
    (hv : qs.volatile = false) (h : Good cs es e) : Good cs es ⟨.array e n, qs, w⟩ := by
  refine ⟨?_, fun c hc => h.2 c ((heldComp_ty e).symm.trans hc)⟩
  have := h.1
  rw [hasVolatile_eq] at this ⊢
  simp [Slice.QualType.volatileHeld, Slice.CType.volatileElem, this, hv]

/-- A floating type with the slice's qualifiers (`Slice.Ty.flt`'s, #869;
qualified since #870) is `Good`. -/
theorem good_float {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {k : FloatKind} {q : Quals} {w : Option String}
    (hp : Slice.sliceQuals q = true) : Good cs es ⟨.float k, q, w⟩ := by
  refine ⟨by simp [hasVolatile_eq, Slice.QualType.volatileHeld, Slice.CType.volatileElem, sliceQuals_vol hp], ?_⟩
  intro c hc; cases hc

theorem good_of_object {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {q : QualType} {τ : Ty} {n : Nat}
    (h : Slice.QualType.object? es q = some (τ, n)) : Good cs es q ∧ 16 % τ.size = 0 := by
  generalize hq : q = q' at h ⊢
  obtain ⟨t, qs, w⟩ := q'
  unfold Slice.QualType.object? at h
  split at h
  -- Arrays of `float` and of `double` (#869).
  iterate 2
    · rename_i heq
      cases heq
      split at h
      · rename_i hc
        simp only [Bool.and_eq_true] at hc
        cases h
        exact ⟨good_array (sliceQuals_vol hc.1.1) (good_float hc.1.2), by decide⟩
      · cases h
  · rename_i heq
    cases heq
    split at h
    · rename_i hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨⟨τ', m⟩, hτ, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      have ih := good_of_object (cs := cs) (es := es) hτ
      exact ⟨good_array (sliceQuals_vol hc.1) ih.1, ih.2⟩
    · cases h
  · obtain ⟨τ', hτ, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    exact ⟨good_of_slice hτ, slice_size_dvd hτ⟩
termination_by sizeOf q
decreasing_by all_goals (subst_vars; simp_wf; omega)

theorem good_of_comp {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {q : QualType} {c n : Nat}
    (hco : Slice.QualType.compObject? q = some (c, n)) (hok : Slice.compOk cs es c = true) : Good cs es q := by
  have reach : ∀ c', Reach cs c c' → ∃ d, cs[c']? = some d ∧ Slice.compShallowOk cs es d = true :=
    fun _ hr => deepAll_reach hok hr
  refine ⟨compObject_hasVolatile hco, ?_⟩
  intro c₀ h₀
  rw [Slice.compObject_heldComp hco] at h₀
  cases h₀; exact reach

theorem good_of_flt {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    Good cs es q := by
  obtain ⟨hq, hty, -⟩ := flt_parts h
  obtain ⟨t, qs, w⟩ := q
  simp only [QualType.quals, QualType.ty] at hq hty
  subst hty
  exact good_float hq

theorem fltAlign_ok {k : FloatKind} (hk : k ≠ .longDouble) : 0 < Slice.fltAlign k ∧ 16 % Slice.fltAlign k = 0 := by
  cases k
  · exact ⟨by decide, by decide⟩
  · exact ⟨by decide, by decide⟩
  · exact absurd rfl hk

/-! ### The parameters -/

/-- The facts of a local object the slice admits (`Slice.checkLocal`,
`Slice.checkCompObj`), at the invariant's object types. -/
theorem local_ok {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {fn : String} {loc : SrcPos} {what : String} {v : LocalVar}
    (h1 : (Slice.checkLocal es fn v true).rejections.isEmpty = true)
    (h2 : (Slice.checkCompObj cs es loc what v.type v.align).rejections.isEmpty = true) :
    ObjTyV es true v.type ∧
      Good cs es v.type ∧ (C.objSize Target.x86_64_linux cs es v.type.ty).any (0 < ·) = true ∧
      0 < v.align ∧ 16 % v.align = 0 := by
  unfold Slice.checkLocal at h1
  simp only [rej_append, isEmpty_append] at h1
  have hobj := h1.1.2
  have hal := h1.2
  split at hobj
  · simp [reject_append_ne] at hobj
  rename_i hvf
  unfold Slice.checkObjTy at hobj
  cases ho : Slice.QualType.object? es v.type with
  | some tn =>
    obtain ⟨t, n⟩ := tn
    obtain ⟨hg, hd⟩ := good_of_object (cs := cs) ho
    obtain ⟨hn, hs⟩ := object_size ho
    unfold Slice.checkAlign at hal
    simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hal
    rw [ho] at hal
    have hal := ite_ok hal
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hal
    have ht := ty_size_pos t
    refine ⟨.inl (.inl (by simp [ho])), hg, ?_, ?_⟩
    · rw [hs cs]
      simpa using Nat.mul_pos hn ht
    · rcases hal with h | ⟨-, h⟩ <;> rw [h]
      · exact ⟨ht, hd⟩
      · decide
  | none =>
    rw [ho] at hobj
    cases hco : Slice.QualType.compObject? v.type with
    | none =>
      rw [hco] at hobj
      simp only at hobj
      by_cases hsp : (Slice.QualType.sliceP? es v.type).isSome = true
      · -- A pointer to volatile or to a function of `sliceP?` alone.
        have hsc : ScalV es v.type := by
          rcases sliceP_cases (by rw [Lower.slicePG_eq]; exact hsp) with h | h
          · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
            rw [object_of_slice hτ] at ho; cases ho
          · exact h
        obtain ⟨p, hp⟩ := hsc.ptr
        obtain ⟨τ, hτ⟩ := hsc.sliceV
        unfold Slice.checkAlign at hal
        simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hal
        rw [ho] at hal
        simp only [← Lower.slicePG_eq, sliceP_of_scalV hsc, hτ] at hal
        have hal := ite_ok hal
        simp only [beq_iff_eq] at hal
        refine ⟨.inr (.inr ⟨rfl, hsc⟩), ⟨by simpa using hvf, fun c hc => ?_⟩, ?_, ?_⟩
        · rw [hp] at hc; cases hc
        · rw [hp]; simp [C.objSize, C.scalarSize]; decide
        · rw [hal]; simp [Slice.Ty.size]
      have hsp' : Slice.QualType.sliceP? es v.type = none := by simpa using hsp
      simp only [hsp, Bool.false_eq_true, ↓reduceIte] at hobj
      cases hfp : Slice.CType.fnTyOut es v.type.ty
      rotate_left
      · rw [hfp] at hobj; simp [reject_ne] at hobj
      rw [hfp] at hobj
      simp only [Bool.false_eq_true, ↓reduceIte] at hobj
      cases hfk : Slice.QualType.flt? v.type with
      | none => rw [hfk] at hobj; simp [reject_ne] at hobj
      | some k =>
        have hfs : (Slice.QualType.flt? v.type).isSome = true := by simp [hfk]
        obtain ⟨n, hn, hpos⟩ := flt_objSize (cs := cs) (es := es) hfs
        unfold Slice.checkAlign at hal
        simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hal
        rw [ho] at hal
        simp only [hsp'] at hal
        rw [hfk] at hal
        have hal := ite_ok hal
        simp only [beq_iff_eq] at hal
        refine ⟨.inl (.inr (.inr hfs)), good_of_flt hfk, by simp [hn, hpos], ?_⟩
        rw [hal]; exact fltAlign_ok (flt_parts hfk).2.2
    | some cn =>
      obtain ⟨c, n⟩ := cn
      unfold Slice.checkCompObj at h2
      rw [hco] at h2
      simp only at h2
      split at h2
      · rename_i hok
        obtain ⟨d, hd, hp⟩ := deepAll_root hok
        have hp' := hp
        simp only [Slice.compShallowOk, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hp'
        have hcomplete : d.complete = true := hp'.1.1.1.1.1.1
        have hapos : 0 < d.align := hp'.1.1.2
        have hadvd : 16 % d.align = 0 := hp'.1.2
        have hsz : C.compSize cs c = some d.size := by simp [C.compSize, hd, hcomplete]
        have hca : C.compAlign cs c = some d.align := by simp [C.compAlign, hd, hcomplete]
        rw [hca, hsz] at h2
        simp only at h2
        have hal := ite_ok h2
        simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hal
        have hle : d.align ≤ 16 := Nat.le_of_dvd (by decide) (Nat.dvd_of_mod_eq_zero hadvd)
        refine ⟨.inl (.inr (.inl (by simp [hco]))), good_of_comp hco hok, compObject_pos hco hsz hp'.1.1.1.1.1.2, ?_⟩
        rcases hal with h | ⟨-, h⟩ <;> rw [h]
        · exact ⟨hapos, hadvd⟩
        · rw [Nat.max_eq_right hle]; decide
      · simp [reject_ne] at h2

theorem not_compat_agg {T : Target} {P : Program} {a t : CType} (hc : Compatible T P a t)
    (ht : (Slice.CType.sliceV? P.enums t).isSome = true ∨ ∃ k, t = .float k)
    (ha : (∃ e n, a = .array e n) ∨ ∃ c, a = .composite c) : False := by
  rcases ht with ht | ⟨k, rfl⟩
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 ht
    rcases ha with ⟨e, n, rfl⟩ | ⟨c, rfl⟩ <;> rcases Lower.ctype_sliceV hτ with ⟨k, -, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨q, τ', rfl, -⟩ <;>
      cases hc <;> simp_all [CType.erase]
  · rcases ha with ⟨e, n, rfl⟩ | ⟨c, rfl⟩ <;> cases hc <;> simp_all [CType.erase]

/-- A value type of the invariant at `true`, not `void`, is of
`CType.sliceV?` or floating. -/
theorem ValTyV.ct {es : Array EnumInfo} {q : QualType} (h : ValTyV es true q) (hv : q.ty ≠ .void) :
    (Slice.CType.sliceV? es q.ty).isSome = true ∨ ∃ k, q.ty = .float k := by
  rcases h with (h | h | h) | ⟨-, h⟩
  · exact absurd (void_quals h).2 hv
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
    obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty hτ
    exact .inl (by simp [QualType.ty, Lower.ctype_sliceV_of ht])
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
    exact .inr ⟨k, (flt_parts hk).2.1⟩
  · obtain ⟨τ, hτ⟩ := h.sliceV
    obtain ⟨t, qs, w, rfl, ht⟩ := Lower.sliceV_ty hτ
    exact .inl (by simp [QualType.ty, ht])

/-- A type of `CType.sliceV?` or floating is `SigTy` up to typedef
names. -/
theorem sigTy_of_ct {es : Array EnumInfo} {a t : CType} (he : a.erase = t.erase)
    (hne : Slice.CType.enumHeld t = false)
    (h : (Slice.CType.sliceV? es t).isSome = true ∨ ∃ k, t = .float k) : SigTy es a := by
  refine ⟨by rw [← enumHeld_erase, he, enumHeld_erase]; exact hne, ?_⟩
  rcases h with h | ⟨k, rfl⟩
  · exact .inr (.inl (by rw [← ctype_sliceV_erase, he, ctype_sliceV_erase]; exact h))
  · exact .inr (.inr (.inr (.inr (.inr ⟨k, erase_float he⟩))))

/-- A type with no function type in it, through pointers and arrays. -/
def noFn : CType → Bool
  | .pointer ⟨t, _, _⟩ => noFn t
  | .array ⟨t, _, _⟩ _ => noFn t
  | .function _ => false
  | _ => true

theorem noFn_erase : ∀ (t : CType), noFn t.erase = noFn t
  | .pointer ⟨t, _, _⟩ => by simp only [CType.erase, QualType.erase, noFn, noFn_erase t]
  | .array ⟨t, _, _⟩ _ => by simp only [CType.erase, QualType.erase, noFn, noFn_erase t]
  | .function _ => rfl
  | .atomic .. => rfl
  | .void | .int _ | .enum _ | .float _ | .complex _ | .composite _ | .nullptr => rfl

theorem noFn_of_volObj : ∀ {q : QualType}, Slice.volObjTy q = true → noFn q.ty = true
  | .mk (.array e (.fixed n)) q _, h => by
    simp only [Slice.volObjTy, Bool.and_eq_true] at h
    have := noFn_of_volObj h.2
    obtain ⟨te, qe, we⟩ := e
    simpa [noFn, QualType.ty] using this
  | .mk (.int k) q _, _ => rfl
  | .mk (.array _ .incomplete) _ _, h | .mk (.array _ (.variable _)) _ _, h
  | .mk (.array _ .unspecified) _ _, h
  | .mk .void _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h | .mk (.complex _) _ _, h
  | .mk (.function _) _ _, h | .mk (.composite _) _ _, h | .mk .nullptr _ _, h
  | .mk (.pointer _) _ _, h | .mk (.atomic ..) _ _, h => by simp [Slice.volObjTy] at h

/-- A pointer to volatile has no function type in it. -/
theorem noFn_of_volPtrG : ∀ {q : QualType}, Lower.volPtrG q = true → noFn q.ty = true
  | .mk (.pointer (.mk .void _ _)) _ _, _ => rfl
  | .mk (.pointer (.mk (.pointer p) pq pw)) q _, h => by
    simp only [Lower.volPtrG, Slice.volObjTy, Bool.and_false, Bool.false_or, Bool.and_eq_true] at h
    have := noFn_of_volPtrG (q := .mk (.pointer p) pq pw) h.2
    simpa [noFn, QualType.ty] using this
  | .mk (.pointer (.mk (.int k) pq pw)) q _, _ => rfl
  | .mk (.pointer (.mk (.array e n) pq pw)) q _, h => by
    simp only [Lower.volPtrG, Bool.and_eq_true, Bool.or_eq_true] at h
    rcases h.2 with h' | h'
    · have := noFn_of_volObj h'.2
      simpa [noFn, QualType.ty] using this
    · simp at h'
  | .mk (.pointer (.mk (.function _) _ _)) _ _, h => by simp [Lower.volPtrG, Slice.volObjTy] at h
  | .mk (.pointer (.mk (.composite _) _ _)) _ _, _ | .mk (.pointer (.mk (.float _) _ _)) _ _, _
  | .mk (.pointer (.mk (.enum _) _ _)) _ _, _ | .mk (.pointer (.mk (.complex _) _ _)) _ _, _
  | .mk (.pointer (.mk .nullptr _ _)) _ _, _ | .mk (.pointer (.mk (.atomic ..) _ _)) _ _, _ => rfl
  | .mk .void _ _, h | .mk (.int _) _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h
  | .mk (.complex _) _ _, h | .mk (.array ..) _ _, h | .mk (.function _) _ _, h | .mk (.composite _) _ _, h
  | .mk .nullptr _ _, h | .mk (.atomic ..) _ _, h => by simp [Lower.volPtrG] at h

/-- **Compatible types of the slice's signatures with no function type
in one of them are the same up to typedef names** (`CType.erase`): only a
function type's prototype (fn-ptr F3e) lets compatible types of the
slice differ otherwise. -/
theorem compat_erase_nf {T : Target} {P : Program} (hP : NoLinked P) {a b : CType} (ga : SigTy P.enums a) (gb : SigTy P.enums b)
    (hn : noFn a = true ∨ noFn b = true) (h : Compatible T P a b) : a.erase = b.erase :=
  match a, b, ga, gb, hn, h with
  | _, _, _, _, _, .same h => h
  | .pointer ⟨ta, qa, wa⟩, .pointer ⟨tb, qb, wb⟩, ga, gb, hn, .pointer hq hc => by
    obtain ⟨qa', sa⟩ := ptr_sig (sigTy_ptr ga) ga.1
    obtain ⟨qb', sb⟩ := ptr_sig (sigTy_ptr gb) gb.1
    have e := compat_erase_nf hP sa sb (by simpa only [noFn, QualType.ty] using hn) hc
    simp only [QualType.ty, QualType.quals] at e qa' qb' hq
    have hqq := quals_eq_of_cvr qa' qb' hq
    simp [CType.erase, QualType.erase, e, hqq]
  | .array ⟨ta, qa, wa⟩ n, .array ⟨tb, qb, wb⟩ m, ga, gb, hn, .array hq hc hn' => by
    obtain ⟨⟨k, rfl⟩, qa', sa⟩ := sigTy_elem_of_array (sigTy_arr ga) ga.1
    obtain ⟨⟨k', rfl⟩, qb', sb⟩ := sigTy_elem_of_array (sigTy_arr gb) gb.1
    have e := compat_erase_nf hP sa sb (by simpa only [noFn, QualType.ty] using hn) hc
    simp only [QualType.ty, QualType.quals] at e qa' qb' hq
    have hqq := quals_eq_of_cvr qa' qb' hq
    have hkk : k = k' := by
      rcases hn' with h | h | h | h | h <;> simp_all [ArrayLen.nonConst]
    simp [CType.erase, QualType.erase, e, hqq, hkk]
  | _, _, _, _, hn, .funProto _ _ _ | _, _, _, _, hn, .funOld _ _ | _, _, _, _, hn, .funProtoOld _ _ _
  | _, _, _, _, hn, .funOldProto _ _ _ => by simp [noFn] at hn
  | _, _, _, gb, _, .intEnum _ => by simp [SigTy, Slice.CType.sliceV?, Slice.QualType.elemV?, Slice.CType.enumHeld] at gb
  | _, _, _, _, _, .linkedTag h' => absurd h' (by simp [hP _ _])
  | _, _, ga, _, _, .enumInt _ | _, _, ga, _, _, .atomic _ | _, _, ga, _, _, .atomicLinkedTag _ => by
    simp [SigTy, Slice.CType.sliceV?, Slice.QualType.elemV?, Slice.CType.enumHeld] at ga
  termination_by structural h

/-- A parameter object of the invariant at `true`, without a volatile
part, whose passed type is compatible with its prototype's, of `ParP`,
and is its declared type up to typedef names, and which the slice's
check of the two (`Slice.checkProtoParams`) admits, has its prototype's
`sliceV?` and floating types: an array or a structure or union is
compatible with no value type, a pointer to volatile has no function
type in it (`compat_erase_nf`), and the check compares the rest. -/
theorem param_ok {T : Target} {P : Program} {a : CType} {q v : QualType}
    (hc : Compatible T P a q.ty) (hq : ParP P.enums q) (he : a.erase = v.ty.erase) (hobj : ObjTyV P.enums true v)
    (hnv : C.hasVolatile v = false)
    (hz : (Slice.QualType.sliceV? P.enums v = Slice.QualType.sliceV? P.enums q ∧ Slice.QualType.flt? v = Slice.QualType.flt? q) ∨
      (Slice.QualType.sliceV? P.enums v = none ∧ Slice.QualType.flt? v = none) ∨
      (Slice.QualType.sliceV? P.enums q = none ∧ Slice.QualType.flt? q = none)) :
    Slice.QualType.sliceV? P.enums v = Slice.QualType.sliceV? P.enums q ∧ Slice.QualType.flt? v = Slice.QualType.flt? q := by
  have hqV := hq.valTyV
  have hqc := hqV.ct hq.not_void
  have hagg : ∀ e n, v.ty ≠ .array e n := fun e n hv => by
    rw [hv] at he
    obtain ⟨e', n', ha⟩ : ∃ e' n', a = .array e' n' := by
      cases a <;> first | exact ⟨_, _, rfl⟩ | simp [CType.erase] at he
    exact not_compat_agg hc hqc (.inl ⟨e', n', ha⟩)
  have hcomp : ∀ c, v.ty ≠ .composite c := fun c hv => by
    rw [hv] at he
    obtain ⟨c', ha⟩ : ∃ c', a = .composite c' := by
      cases a <;> first | exact ⟨_, rfl⟩ | simp [CType.erase] at he
    exact not_compat_agg hc hqc (.inr ⟨c', ha⟩)
  have hvV : ValTyV P.enums true v := by
    rcases hobj with (h | h | h) | ⟨-, h, -⟩ | ⟨-, h⟩
    · obtain ⟨tv, qv, wv⟩ := v
      simp only [QualType.ty] at hagg hcomp
      cases tv
      case array e n => exact absurd rfl (hagg e n)
      all_goals exact .inl (.inr (.inl (by simpa [Slice.QualType.object?] using h)))
    · obtain ⟨tv, qv, wv⟩ := v
      simp only [QualType.ty] at hagg hcomp
      cases tv
      case array e n => exact absurd rfl (hagg e n)
      case composite c => exact absurd rfl (hcomp c)
      all_goals simp [Slice.QualType.compObject?] at h
    · exact .inl (.inr (.inr h))
    · rw [hnv] at h; cases h
    · exact .inr ⟨rfl, h⟩
  have hvnv : v.ty ≠ .void := fun hv => by
    have : a = .void := erase_eq_void (by rw [he, hv]; rfl)
    subst this
    rcases hqc with h | ⟨k, h⟩
    · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
      rcases Lower.ctype_sliceV hτ with ⟨k, -, hk | ⟨_, hk, -⟩, -⟩ | ⟨p, τ', hp, -⟩
      · rw [hk] at hc; cases hc <;> simp_all [CType.erase]
      · rw [hk] at hc; cases hc <;> simp_all [CType.erase]
      · rw [hp] at hc; cases hc <;> simp_all [CType.erase]
    · rw [h] at hc; cases hc <;> simp_all [CType.erase]
  -- A value type of the invariant other than `void` has a `sliceV?` or a
  -- floating type, so the check compared it.
  have hval : ∀ {x : QualType}, ValTyV P.enums true x → x.ty ≠ .void →
      Slice.QualType.sliceV? P.enums x = none → Slice.QualType.flt? x = none → False := fun hx hxv h1 h2 => by
    rcases hx with (h' | h' | h') | ⟨-, h'⟩
    · exact hxv (void_quals h').2
    · obtain ⟨σ, hσ⟩ := Option.isSome_iff_exists.1 h'
      rw [Lower.sliceV?_of_slice? hσ] at h1; cases h1
    · rw [h2] at h'; cases h'
    · obtain ⟨σ, hσ⟩ := h'.sliceV; rw [hσ] at h1; cases h1
  rcases hz with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h
  · exact (hval hvV hvnv h1 h2).elim
  · exact (hval hqV hq.not_void h1 h2).elim


theorem map_eq_of_zip {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length → (∀ x ∈ l₁.zip l₂, f x.1 = g x.2) → l₁.map f = l₂.map g
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hl, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h (a, b) (by simp), map_eq_of_zip (by simpa using hl) fun x hx => h x (by simp [hx])⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- A type `Slice.enumSigReject` admits holds no enumerated type. -/
theorem enumSigReject_ok {es : Array EnumInfo} {loc : SrcPos} {what : String} {q : QualType}
    (h : (Slice.enumSigReject es loc what q).rejections.isEmpty = true) : Slice.CType.enumHeld q.ty = false := by
  unfold Slice.enumSigReject at h
  split at h
  · simp [Slice.reject] at h
  · rename_i hh; simpa using hh

/-- The parameters of a prototyped definition, whose declared types have
its type's parameters' `sliceV?` and floating types (`param_ok`), and
hold no enumerated type, are of
the slice's signatures as those are (`ParTy`). -/
theorem parTy_of_maps {es : Array EnumInfo} : ∀ {ps : List Param} {qs : List QualType},
    ps.map (fun pa => Slice.QualType.sliceV? es pa.var.type) = qs.map (Slice.QualType.sliceV? es) →
    ps.map (fun pa => Slice.QualType.flt? pa.var.type) = qs.map Slice.QualType.flt? →
    (∀ q ∈ qs, ParTy es q) → (∀ pa ∈ ps, Slice.CType.enumHeld pa.var.type.ty = false) → ∀ pa ∈ ps, ParTy es pa.var.type
  | [], _, _, _, _, _ => fun _ h => nomatch h
  | pa :: ps, q :: qs, h1, h2, hq, hne => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have := hq q (by simp)
      unfold ParTy Typed.sigTyOk at this ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this ⊢
      rw [h1.1, h2.1]
      rcases this with ⟨-, h⟩ | h
      · exact .inl ⟨hne x (by simp), h⟩
      · exact .inr h
    · exact parTy_of_maps h1.2 h2.2 (fun q' h => hq q' (by simp [h])) (fun pa' h => hne pa' (by simp [h])) x hx
  | _ :: _, [], h1, _, _, _ => by simp at h1

/-! ### Function definitions -/

/-- **`Typed.func` of a function definition of a well-typed unit of the
slice.** -/
theorem func_of {p : Program} (hw : Check.WellTyped Target.x86_64_linux p) (hs : Slice.InSlice p)
    {f : FunctionDecl} (hf : f ∈ p.functions.toList) {b : FunctionBody} (hb : f.body = some b) :
    Typed.func Target.x86_64_linux p f b true false true = true := by
  have hFW := (hw.functions f hf).body b hb
  have hcf := (Lower.SliceCheck.check_functionAt' (fl := true) hs hf (by simp [hb])).1
  -- `mr`: a definition whose structure result is returned in memory
  -- (`Slice.retMemDefOk`), whose result type `checkFunType` does not check.
  generalize hmr : Slice.retMemDefOk p f = mr at hcf
  have hcf₀ := hcf
  have hftm := funType_of_checkFunction hcf
  have hsp := checkFunType_params hftm
  have hspP := checkFunType_paramsP hftm
  unfold Slice.checkFunction at hcf
  simp only [rej_append, isEmpty_append, hb] at hcf
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hinl⟩, ⟨⟨⟨⟨⟨⟨hknr, -⟩, hunp⟩, hps⟩, hls⟩, hst⟩, -⟩⟩ := hcf
  have hknr := ite_not_ok hknr
  have hinl := ite_not_ok hinl
  rw [← Array.foldl_toList] at hps hls
  have hpa := foldl_empty' _ (fun acc pa => by simp [rej_append, Slice.ok, Array.append_assoc]) _ _ hps
  have hla := (foldl_empty _ (fun v => (Slice.checkLocal p.enums f.name v true).rejections)
    (fun acc v => rej_append _ _) _ _ hls).2
  -- The structures and unions of the definition (`Slice.compFunction`).
  have hcc := check_comps hs
  unfold Slice.checkComps at hcc
  rw [rej_append, isEmpty_append, rej_append, isEmpty_append] at hcc
  have hfs := hcc.1.2
  have hcomp := (foldl_empty _ (fun f => (Slice.compFunction p.composites p.enums p.functions f true).rejections)
    (fun acc f => rej_append _ _) _ _ hfs).2 f hf
  unfold Slice.compFunction at hcomp
  simp only [hb, rej_append, isEmpty_append] at hcomp
  obtain ⟨⟨hvo, -⟩, hcs⟩ := hcomp
  have hvo := (foldl_empty _ (fun v : LocalVar => (Slice.checkCompObj p.composites p.enums v.loc
      s!"'{v.name}' in '{f.name}'" v.type v.align).rejections) (fun acc v => rej_append _ _) _ _ hvo).2
  let vars := b.params.toList.map (·.var) ++ b.locals.toList
  have hloc : ∀ v ∈ vars, (Slice.checkLocal p.enums f.name v true).rejections.isEmpty = true := by
    intro v hv
    rcases List.mem_append.1 hv with h | h
    · obtain ⟨pa, hpa', rfl⟩ := List.mem_map.1 h
      have := hpa pa hpa'
      simp only [rej_append, isEmpty_append] at this
      exact this.1.1.1.1.2
    · exact hla v h
  have hok : ∀ v ∈ vars, _ := fun v hv => local_ok (hloc v hv) (hvo v hv)
  let X : Typed.Ctx := { T := Target.x86_64_linux, P := p, vars }
  have hS : Setting (Env.ofFunction Target.x86_64_linux p f b) X :=
    ⟨rfl, rfl, rfl, fun_symbols_nodup hw, fun d hd hu => Lower.SliceRefs.used_decl_checked (fl := true) hs hd hu,
      fun g hg hu => (global_checked hs hg (Bool.or_eq_true_iff.2 (.inr (List.contains_iff_mem.2 hu)))).1,
      Slice.InSlice.strings hs, noLinked_of (Lower.SliceCheck.check_linkedForwardAt hs)⟩
  have hO : Objs X f.type.ret mr :=
    { target := rfl
      nodup := hFW.namesUnique
      good := fun v hv => (hok v hv).2.1
      obj := fun v hv => (hok v hv).1
      nonvol := fun v hv => (hok v hv).2.1.1
      size := fun v hv => by
        have := (hok v hv).2.2.1
        cases h : C.objSize Target.x86_64_linux p.composites p.enums v.type.ty <;> simp_all
      ret := fun h0 => by
        subst h0
        exact (checkFunType_sigP hftm).2
      mem := fun h1 => by
        subst h1
        obtain ⟨c, hc, -, -, -, -, hr⟩ := Lower.SliceCheck.retMemDefOk_copyOk hmr
        exact ⟨hr, c, hc⟩ }
  have hrefs : ∀ x ∈ C.stmtRefs b.body, x ∈ C.usedSyms p := fun x hx =>
    List.mem_append_left _ (List.mem_flatMap.2 ⟨f, hf, by simp [hb, hx]⟩)
  have hpar := hFW.params
  -- The type the definition is entered at (`Slice.defType`): its own,
  -- or, without a prototype, its parameters' declared types.
  have hdef : b.params.toList.map (fun pa => Slice.QualType.sliceV? p.enums pa.var.type) =
        (Slice.defType f b).params.map (Slice.QualType.sliceV? p.enums) ∧
      b.params.toList.map (fun pa => Slice.QualType.flt? pa.var.type) =
        (Slice.defType f b).params.map Slice.QualType.flt? ∧
      (∀ pa ∈ b.params.toList, ParTy p.enums pa.var.type) ∧ ∀ q ∈ (Slice.defType f b).params, ParTy p.enums q := by
    by_cases hpro : f.type.prototyped = true
    · rw [Slice.defType_of_prototyped hpro]
      -- Its parameters' declared types have its type's slice types
      -- (`Slice.checkProtoParams`): compatible types (C17 6.7.6.3p15),
      -- which may differ in a nested function type's prototype (fn-ptr F3e).
      have hz₀ := Lower.SliceCheck.check_protoParamsAt (fl := true) hs hf hb hpro
      obtain ⟨hlen, hcompat⟩ := hpar.1 hpro
      have hk : b.knr = false := by simpa [hpro] using hknr
      -- Each declared type has its prototype's `sliceV?` and floating
      -- types (`param_ok`).
      have hz : ∀ x ∈ b.params.toList.zip f.type.params,
          Slice.QualType.sliceV? p.enums x.1.var.type = Slice.QualType.sliceV? p.enums x.2 ∧
          Slice.QualType.flt? x.1.var.type = Slice.QualType.flt? x.2 := by
        intro x hx
        have hpa := List.of_mem_zip hx
        have he : x.1.incoming.ty.erase = x.1.var.type.ty.erase := by
          have := (hpar.2 x.1 hpa.1).2; rw [hk] at this; exact this.1
        have ho := hok x.1.var (List.mem_append_left _ (List.mem_map_of_mem hpa.1))
        exact param_ok (hcompat x hx) (hspP x.2 hpa.2) he ho.1 ho.2.1.1 (hz₀ x hx)
      have hmap := map_eq_of_zip (f := fun pa : Param => Slice.QualType.sliceV? p.enums pa.var.type)
        (g := Slice.QualType.sliceV? p.enums) (by simpa using hlen) fun x hx => (hz x hx).1
      have hfmap := map_eq_of_zip (f := fun pa : Param => Slice.QualType.flt? pa.var.type)
        (g := Slice.QualType.flt?) (by simpa using hlen) fun x hx => (hz x hx).2
      have hne : ∀ pa ∈ b.params.toList, Slice.CType.enumHeld pa.var.type.ty = false := fun pa hpa' => by
        have := hpa pa hpa'
        simp only [rej_append, isEmpty_append] at this
        exact enumSigReject_ok (by simpa [hpro] using this.1.1.1.2)
      exact ⟨hmap, hfmap, parTy_of_maps hmap hfmap hsp hne, hsp⟩
    · have hd : Slice.defType f b = .mk f.type.ret (b.params.toList.map (·.var.type)) f.type.variadic true := by
        simp [Slice.defType, hpro]
      rw [hd]
      simp only [hpro, Bool.false_eq_true, ite_false] at hunp
      rw [← Array.foldl_toList] at hunp
      have hall := (foldl_empty _ (fun pa : Param =>
        (Slice.checkSigTy p.enums pa.var.loc s!"a parameter of '{f.name}'" pa.var.type true).rejections)
        (fun acc pa => rej_append _ _) _ _ hunp).2
      have hpt : ∀ pa ∈ b.params.toList, ParTy p.enums pa.var.type := fun pa hpa' => by
        unfold ParTy
        rw [Bool.or_eq_true]
        exact checkSigTy_okF (hall pa hpa')
      refine ⟨by
          show _ = List.map (Slice.QualType.sliceV? p.enums) (List.map (fun x => x.var.type) b.params.toList)
          rw [List.map_map]; rfl, by
          show _ = List.map Slice.QualType.flt? (List.map (fun x => x.var.type) b.params.toList)
          rw [List.map_map]; rfl, hpt, ?_⟩
      intro q hq
      obtain ⟨pa, hpa', rfl⟩ := List.mem_map.1 hq
      exact hpt pa hpa'
  obtain ⟨hmap, hfmap, hpty, hdpar⟩ := hdef
  unfold Typed.func
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hpty' : ∀ x ∈ b.params.toList,
      (Typed.sigTyOk p.enums x.var.type true || (Slice.QualType.flt? x.var.type).isSome) = true :=
    fun x hx => hpty x hx
  have hmap' : b.params.toList.map (fun pa => Slice.QualType.sliceAt? p.enums true pa.var.type) =
      (Slice.defType f b).params.map (Slice.QualType.sliceAt? p.enums true) := hmap
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, hFW.namesUnique⟩, ?_⟩, hpty'⟩, hmap'⟩, ?_⟩, ?_⟩, names_nodup hFW⟩, ?_⟩, ?_⟩, ?_⟩,
    labelsOk_of hFW⟩
  · intro pa h
    have := hpa pa h
    simp only [rej_append, isEmpty_append] at this
    exact notBool_of (ite_ok this.1.1.2)
  · intro v hv
    obtain ⟨-, -, hsz, hpos, hdvd⟩ := hok v hv
    cases h : C.objSize Target.x86_64_linux p.composites p.enums v.type.ty with
    | none => rw [h] at hsz; cases hsz
    | some n =>
      rw [h] at hsz
      simp only [Option.any_some, decide_eq_true_eq] at hsz
      simp [hpos, hdvd, hsz]
  · first | exact hfmap | (rw [hfmap]; exact beq_self_eq_true _)
  · cases mr
    · have hsig := funType_parts hftm
      simp only [Typed.sliceSig, Bool.and_eq_true, List.all_eq_true] at hsig
      refine ⟨Bool.or_eq_true_iff.2 (.inl ?_), variadicProto_of_checkFunction hb hcf₀⟩
      simp only [Typed.funTypeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Slice.namedType_variadic,
        Slice.namedType_prototyped, Slice.namedType_params, Slice.namedType_ret, Slice.defType_prototyped,
        Slice.defType_ret]
      exact ⟨⟨⟨rfl, trivial⟩, fun q hq => Bool.or_eq_true_iff.1 (hdpar q hq)⟩,
        by simpa only [Bool.or_eq_true] using hsig.2⟩
    · -- A structure result returned in memory (`Typed.defRetMemOk`).
      obtain ⟨-, -, -, -, hp, hv, hr⟩ := Lower.SliceCheck.retMemDefOk_copyOk hmr
      refine ⟨Bool.or_eq_true_iff.2 (.inr ?_), variadicProto_of_checkFunction hb hcf₀⟩
      simp only [Typed.defRetMemOk, Bool.and_eq_true, List.all_eq_true, hr, hp, hv, Bool.not_false]
      exact ⟨⟨⟨trivial, trivial⟩, trivial⟩, fun q hq => hdpar q hq⟩
  · have hva := Lower.SliceCheck.check_vaUsesAt (fl := true) hs hf (by simp [hb])
    simp only [Slice.checkVaUses, hb] at hva
    have hva₁ := (isEmpty_append.1 (rej_append _ _ ▸ hva)).1
    exact stmt_of hO b.body hS rfl hFW.body hst hcs hrefs (isEmpty_append.1 (rej_append _ _ ▸ hva₁)).1
  · exact scoped_of b.body hFW.body ⟨fun n h => (by cases h), (by simp [Env.ofFunction, hinl])⟩
      (fun x hx => hx) hst
  · exact jumps_of b.body hFW.body

/-- **`Typed`'s facts from `WellTyped` and the slice, at `vol := true`**:
a well-typed unit of the slice has the typing facts at `vol := true`
(`Typed.checkAt true p false true`), whose views admit the volatile
objects the slice admits (`Slice.volObjTy`) and pointers to them from
their decay (`VolPtrTy`). At `vol := false` they do not hold in general
once the slice admits volatile accesses: `volatile int v; int f(void) {
return v; }` is in the slice, but its read is not typed at `vol := false`
(a unit that declares `v` and never accesses it can still be). -/
theorem typedAt_of {p : Program} (hw : Check.WellTyped Target.x86_64_linux p) (hs : Slice.InSlice p) :
    Typed.checkAt true p false true = true :=
  typedAt_of_funcs hw hs fun _ hf _ hb => func_of hw hs hf hb

/-- **`Typed` from `WellTyped` and the slice**: a well-typed unit of the
slice is `Typed` (`typedAt_of`, at `vol := true` since c-2c's first
flip). -/
theorem typed_of {p : Program} (hw : Check.WellTyped Target.x86_64_linux p) (hs : Slice.InSlice p) : Typed p :=
  typedAt_of hw hs

/-- **A well-typed unit of the slice has the typing facts at `vol :=
true`** (`Typed.checkAt true p false true`: volatile part (c)'s view,
`Slice.QualType.sliceV?`, which admits `volatile` on integer and pointer
shapes; the floating views and function pointers' signatures stay
strict). -/
theorem typed_vol_of {p : Program} (hw : Check.WellTyped Target.x86_64_linux p) (hs : Slice.InSlice p) :
    Typed.checkAt true p false true = true :=
  typedAt_of hw hs

end VerifiedCC.Proof.WellTyped
