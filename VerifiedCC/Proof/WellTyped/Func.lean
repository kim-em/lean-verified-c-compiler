/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.Stmt
import VerifiedCC.Proof.WellTyped.Locals
import VerifiedCC.Proof.WellTyped.Binders
import VerifiedCC.Proof.WellTyped.Program
import VerifiedCC.Proof.WellTyped.EntryMark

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
  `labelsOk_of`'s, `names_nodup`'s and `stmt_noMark`'s (no expression of
  it carries the entry-only marker, `Typed.entryMark`: the frontend
  marks only a kind a cast performs, `CastFlagOK`).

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
`Slice.checkCompObj`), at the invariant's object types: with no volatile
part, a `Good` type; with one, an automatic volatile object of the slice
(`Slice.autoVolTy`, the third volatile flip). -/
theorem local_ok {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {fn : String} {loc : SrcPos} {what : String} {v : LocalVar}
    (h1 : (Slice.checkLocal es fn v true).rejections.isEmpty = true)
    (h2 : (Slice.checkCompObj cs es loc what v.type v.align).rejections.isEmpty = true) :
    ObjTyV es true v.type ∧
      (C.hasVolatile v.type = false → Good cs es v.type) ∧
      (C.hasVolatile v.type = true → Slice.autoVolTy v.type = true) ∧
      (C.objSize Target.x86_64_linux cs es v.type.ty).any (0 < ·) = true ∧
      0 < v.align ∧ 16 % v.align = 0 := by
  have hal := (Lower.SliceCheck.checkLocal_parts h1).2.2
  cases hvf : C.hasVolatile v.type
  case true =>
    have hA := Lower.SliceCheck.checkLocal_autoVol h1 hvf
    have hvo : Slice.volObjTy v.type = true := by
      simp only [Slice.autoVolTy, Bool.and_eq_true] at hA; exact hA.1.1
    obtain ⟨⟨t, n⟩, ho⟩ := object_unVol (es := es) hvo
    obtain ⟨-, hd⟩ := good_of_object (cs := cs) ho
    have ht := ty_size_pos t
    obtain ⟨m, hm, hmp⟩ := volObjTy_pos (cs := cs) (es := es) hvo
    unfold Slice.checkAlign at hal
    simp only [hvf, ↓reduceIte, ho] at hal
    have hal := ite_ok hal
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hal
    refine ⟨.inr (.inl ⟨rfl, hvf, hvo⟩), (fun h => nomatch h), fun _ => hA, by simp [hm, hmp], ?_⟩
    rcases hal with h | ⟨-, h⟩ <;> rw [h]
    · exact ⟨ht, hd⟩
    · decide
  have hobj := Lower.SliceCheck.checkLocal_noVol h1 hvf
  suffices ObjTyV es true v.type ∧ Good cs es v.type ∧ (C.objSize Target.x86_64_linux cs es v.type.ty).any (0 < ·) = true ∧
      0 < v.align ∧ 16 % v.align = 0 from
    ⟨this.1, fun _ => this.2.1, (fun h => nomatch h), this.2.2⟩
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

/-- A parameter object of the invariant at `true`, without a volatile
part, whose passed type is compatible with its prototype's, of `ParP`,
and is its declared type up to typedef names, and which the slice's
check of the two (`Slice.checkProtoParams`) admits, has its prototype's
`sliceV?` and floating types: an array or a structure or union is
compatible with no value type, and the check compares the rest. -/
theorem param_ok {T : Target} {P : Program} {a : CType} {q v : QualType}
    (hc : Compatible T P a q.ty) (hq : ParP P.enums q) (he : a.erase = v.ty.erase) (hobj : ObjTyV P.enums true v)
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
  -- A value type of the invariant, or a volatile parameter of the slice
  -- (a volatile integer, the third volatile flip), with a `sliceV?` type.
  have hvV : ValTyV P.enums true v ∨ (Slice.QualType.sliceV? P.enums v).isSome = true := by
    rcases hobj with (h | h | h) | ⟨-, -, hvo⟩ | ⟨-, h⟩
    · obtain ⟨tv, qv, wv⟩ := v
      simp only [QualType.ty] at hagg hcomp
      cases tv
      case array e n => exact absurd rfl (hagg e n)
      all_goals exact .inl (.inl (.inr (.inl (by simpa [Slice.QualType.object?] using h))))
    · obtain ⟨tv, qv, wv⟩ := v
      simp only [QualType.ty] at hagg hcomp
      cases tv
      case array e n => exact absurd rfl (hagg e n)
      case composite c => exact absurd rfl (hcomp c)
      all_goals simp [Slice.QualType.compObject?] at h
    · exact .inl (.inl (.inr (.inr h)))
    · obtain ⟨tv, qv, wv⟩ := v
      simp only [QualType.ty] at hagg
      cases tv
      case array e n => exact absurd rfl (hagg e n)
      case int k =>
        simp only [Slice.volObjTy, Bool.and_eq_true] at hvo
        exact .inr (by simp [Slice.QualType.sliceV?, Slice.volOkTy, hvo.1.1, Slice.CType.sliceV?, hvo.1.2])
      all_goals simp [Slice.volObjTy] at hvo
    · exact .inl (.inr ⟨rfl, h⟩)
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
  · rcases hvV with hvV | hvV
    · exact (hval hvV hvnv h1 h2).elim
    · rw [h1] at hvV; cases hvV
  · exact (hval hqV hq.not_void h1 h2).elim


theorem map_eq_of_zip {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length → (∀ x ∈ l₁.zip l₂, f x.1 = g x.2) → l₁.map f = l₂.map g
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hl, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h (a, b) (by simp), map_eq_of_zip (by simpa using hl) fun x hx => h x (by simp [hx])⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- The parameters of a prototyped definition, whose declared types have
its type's parameters' `sliceV?` and floating types (`param_ok`), are of
the slice's signatures as those are (`ParTy`). -/
theorem parTy_of_maps {es : Array EnumInfo} : ∀ {ps : List Param} {qs : List QualType},
    ps.map (fun pa => Slice.QualType.sliceV? es pa.var.type) = qs.map (Slice.QualType.sliceV? es) →
    ps.map (fun pa => Slice.QualType.flt? pa.var.type) = qs.map Slice.QualType.flt? →
    (∀ q ∈ qs, ParTy es q) → ∀ pa ∈ ps, ParTy es pa.var.type
  | [], _, _, _, _ => fun _ h => nomatch h
  | pa :: ps, q :: qs, h1, h2, hq => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have := hq q (by simp)
      unfold ParTy Typed.sigTyOk at this ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at this ⊢
      rw [h1.1, h2.1]
      exact this
    · exact parTy_of_maps h1.2 h2.2 (fun q' h => hq q' (by simp [h])) x hx
  | _ :: _, [], h1, _, _ => by simp at h1

/-! ### Function definitions -/

/-- `QualType.unVol` leaves a type with no volatile part unchanged. -/
theorem unVol_of_noVol : ∀ {q : QualType}, C.hasVolatile q = false → Slice.QualType.unVol q = q
  | .mk (.array e n) ⟨c, v, r, a, m⟩ w, h => by
    change (v || C.hasVolatile e) = false at h
    obtain ⟨h1, h2⟩ := Bool.or_eq_false_iff.1 h
    subst h1
    simp only [Slice.QualType.unVol, unVol_of_noVol h2]
  | .mk .void ⟨c, v, r, a, m⟩ _, h | .mk (.int _) ⟨c, v, r, a, m⟩ _, h | .mk (.enum _) ⟨c, v, r, a, m⟩ _, h
  | .mk (.float _) ⟨c, v, r, a, m⟩ _, h | .mk (.complex _) ⟨c, v, r, a, m⟩ _, h
  | .mk (.pointer _) ⟨c, v, r, a, m⟩ _, h | .mk (.function _) ⟨c, v, r, a, m⟩ _, h
  | .mk (.composite _) ⟨c, v, r, a, m⟩ _, h | .mk .nullptr ⟨c, v, r, a, m⟩ _, h
  | .mk (.atomic ..) ⟨c, v, r, a, m⟩ _, h => by
    change (v || false) = false at h
    rw [Bool.or_false] at h
    subst h; rfl

/-- A K&R parameter's declared type, checked without its volatile
qualifiers (`Slice.checkFunction`'s `checkSigTy` at `QualType.unVol`),
is a parameter type of the slice's signatures when one with a volatile
part is an automatic volatile object of the slice (`Slice.autoVolTy`, from
`checkLocal`): a volatile integer type (an array has no `ParTy`, with or
without `volatile`). -/
theorem parTy_of_unVol {es : Array EnumInfo} :
    ∀ {q : QualType}, (C.hasVolatile q = true → Slice.autoVolTy q = true) →
      ParTy es (Slice.QualType.unVol q) → ParTy es q
  | .mk (.int k) qs w, ha, h => by
    cases hv : C.hasVolatile (.mk (.int k) qs w)
    · rwa [unVol_of_noVol hv] at h
    · have ha := ha hv
      simp only [Slice.autoVolTy, Slice.volObjTy, Bool.and_eq_true] at ha
      obtain ⟨⟨⟨⟨hq, hk⟩, -⟩, -⟩, -⟩ := ha
      simp [ParTy, Typed.sigTyOk, Slice.QualType.sliceV?, Slice.volOkTy, hq, Slice.CType.sliceV?, hk]
  | .mk (.array e n) qs w, _, h => by
    simp [ParTy, Typed.sigTyOk, Slice.QualType.unVol, Slice.QualType.sliceV?, Slice.CType.sliceV?,
      Slice.QualType.flt?] at h
  | .mk .void qs w, ha, h | .mk (.enum _) qs w, ha, h | .mk (.float _) qs w, ha, h
  | .mk (.complex _) qs w, ha, h | .mk (.pointer _) qs w, ha, h | .mk (.function _) qs w, ha, h
  | .mk (.composite _) qs w, ha, h | .mk .nullptr qs w, ha, h | .mk (.atomic ..) qs w, ha, h => by
    cases hv : C.hasVolatile (.mk _ qs w)
    · rwa [unVol_of_noVol hv] at h
    · have := ha hv; simp [Slice.autoVolTy, Slice.volObjTy] at this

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
  obtain ⟨⟨⟨hvo, -⟩, -⟩, hcs⟩ := hcomp
  have hvo := (foldl_empty _ (fun v : LocalVar => (Slice.checkCompObj p.composites p.enums v.loc
      s!"'{v.name}' in '{f.name}'" v.type v.align).rejections) (fun acc v => rej_append _ _) _ _ hvo).2
  let vars := b.params.toList.map (·.var) ++ b.locals.toList
  have hloc : ∀ v ∈ vars, (Slice.checkLocal p.enums f.name v true).rejections.isEmpty = true := by
    intro v hv
    rcases List.mem_append.1 hv with h | h
    · obtain ⟨pa, hpa', rfl⟩ := List.mem_map.1 h
      have := hpa pa hpa'
      simp only [rej_append, isEmpty_append] at this
      exact this.1.1.1.2
    · exact hla v h
  have hok : ∀ v ∈ vars, _ := fun v hv => local_ok (hloc v hv) (hvo v hv)
  let X : Typed.Ctx := { T := Target.x86_64_linux, P := p, vars }
  have hS : Setting (Env.ofFunction Target.x86_64_linux p f b) X :=
    ⟨rfl, rfl, rfl, fun_symbols_nodup hw, fun d hd hu => Lower.SliceRefs.used_decl_checked (fl := true) hs hd hu,
      fun g hg hu => (global_checked hs hg (Bool.or_eq_true_iff.2 (.inr (List.contains_iff_mem.2 hu)))).1,
      Slice.InSlice.strings hs, noLinked_of (Lower.SliceCheck.check_linkedForwardAt hs)
        (Lower.SliceCheck.check_linkedCompatibleAt hs)⟩
  have hO : Objs X f.type.ret mr :=
    { target := rfl
      nodup := hFW.namesUnique
      good := fun v hv => (hok v hv).2.1
      obj := fun v hv => (hok v hv).1
      vol := fun v hv => (hok v hv).2.2.1
      size := fun v hv => by
        have := (hok v hv).2.2.2.1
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
        exact param_ok (hcompat x hx) (hspP x.2 hpa.2) he ho.1 (hz₀ x hx)
      have hmap := map_eq_of_zip (f := fun pa : Param => Slice.QualType.sliceV? p.enums pa.var.type)
        (g := Slice.QualType.sliceV? p.enums) (by simpa using hlen) fun x hx => (hz x hx).1
      have hfmap := map_eq_of_zip (f := fun pa : Param => Slice.QualType.flt? pa.var.type)
        (g := Slice.QualType.flt?) (by simpa using hlen) fun x hx => (hz x hx).2
      exact ⟨hmap, hfmap, parTy_of_maps hmap hfmap hsp, hsp⟩
    · have hd : Slice.defType f b = .mk f.type.ret (b.params.toList.map (·.var.type)) f.type.variadic true := by
        simp [Slice.defType, hpro]
      rw [hd]
      simp only [hpro, Bool.false_eq_true, ite_false] at hunp
      rw [← Array.foldl_toList] at hunp
      have hall := (foldl_empty _ (fun pa : Param =>
        (let c := fun q => Slice.checkSigTy p.enums pa.var.loc s!"a parameter of '{f.name}'" q true
          if b.knr && (c (Slice.QualType.unVol pa.var.type)).rejections.isEmpty then Slice.ok else c pa.var.type).rejections)
        (fun acc pa => rej_append _ _) _ _ hunp).2
      have hpt : ∀ pa ∈ b.params.toList, ParTy p.enums pa.var.type := fun pa hpa' => by
        have h := hall pa hpa'
        simp only at h
        split at h
        · rename_i hu
          refine parTy_of_unVol (Lower.SliceCheck.checkLocal_autoVol
            (hloc pa.var (List.mem_append_left _ (List.mem_map_of_mem hpa')))) ?_
          unfold ParTy
          rw [Bool.or_eq_true]
          exact checkSigTy_okF (Bool.and_eq_true_iff.1 hu).2
        · unfold ParTy
          rw [Bool.or_eq_true]
          exact checkSigTy_okF h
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
  have hmap' : b.params.toList.map (fun pa => Slice.QualType.sliceAt? p.enums true pa.var.type) =
      (Slice.defType f b).params.map (Slice.QualType.sliceAt? p.enums true) := hmap
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, hFW.namesUnique⟩, ?_⟩, hpty⟩, hmap'⟩, ?_⟩, ?_⟩, names_nodup hFW⟩, ?_⟩, ?_⟩, ?_⟩,
    labelsOk_of hFW, by simpa using stmt_noMark hFW.body⟩
  · intro pa h
    have := hpa pa h
    simp only [rej_append, isEmpty_append] at this
    exact notBool_of (ite_ok this.1.1.2)
  · intro v hv
    obtain ⟨-, -, -, hsz, hpos, hdvd⟩ := hok v hv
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
