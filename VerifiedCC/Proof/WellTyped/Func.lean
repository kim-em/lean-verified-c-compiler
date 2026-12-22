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
* a parameter's type is of the slice and is its prototype's, up to
  typedef names: the judgement makes the type the caller passes
  compatible with the prototype's and the declared type (`ParamsOK`;
  `param_slice`); for a K&R definition, which the slice keeps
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

theorem slice_size_dvd {q : QualType} {τ : Ty} (h : Slice.QualType.slice? q = some τ) : 16 % τ.size = 0 := by
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  rcases Lower.ctype_slice ht with ⟨k, hk, rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  · cases k <;> simp [Slice.intKindOk] at hk <;> decide
  · simp [Slice.Ty.size]

theorem good_of_slice {cs : Array Composite} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? q = some τ) :
    Good cs q := by
  have hq := slice_quals h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  simp only [QualType.quals] at hq
  have hv := sliceQuals_vol hq
  rcases Lower.ctype_slice ht with ⟨k, -, rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩
  all_goals
    refine ⟨by simp [hasVolatile_eq, Slice.QualType.volatileHeld, Slice.CType.volatileElem, hv], ?_⟩
    intro c hc; cases hc

theorem good_array {cs : Array Composite} {e : QualType} {n : ArrayLen} {qs : Quals} {w : Option String}
    (hv : qs.volatile = false) (h : Good cs e) : Good cs ⟨.array e n, qs, w⟩ := by
  refine ⟨?_, fun c hc => h.2 c ((heldComp_ty e).symm.trans hc)⟩
  have := h.1
  rw [hasVolatile_eq] at this ⊢
  simp [Slice.QualType.volatileHeld, Slice.CType.volatileElem, this, hv]

/-- A floating type with the slice's qualifiers (`Slice.Ty.flt`'s, #869;
qualified since #870) is `Good`. -/
theorem good_float {cs : Array Composite} {k : FloatKind} {q : Quals} {w : Option String}
    (hp : Slice.sliceQuals q = true) : Good cs ⟨.float k, q, w⟩ := by
  refine ⟨by simp [hasVolatile_eq, Slice.QualType.volatileHeld, Slice.CType.volatileElem, sliceQuals_vol hp], ?_⟩
  intro c hc; cases hc

theorem good_of_object {cs : Array Composite} {q : QualType} {τ : Ty} {n : Nat}
    (h : Slice.QualType.object? q = some (τ, n)) : Good cs q ∧ 16 % τ.size = 0 := by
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
      have ih := good_of_object (cs := cs) hτ
      exact ⟨good_array (sliceQuals_vol hc.1) ih.1, ih.2⟩
    · cases h
  · obtain ⟨τ', hτ, he⟩ := Option.map_eq_some_iff.1 h
    cases he
    exact ⟨good_of_slice hτ, slice_size_dvd hτ⟩
termination_by sizeOf q
decreasing_by all_goals (subst_vars; simp_wf; omega)

theorem good_of_comp {cs : Array Composite} {q : QualType} {c n : Nat}
    (hco : Slice.QualType.compObject? q = some (c, n)) (hok : Slice.compOk cs c = true) : Good cs q := by
  have reach : ∀ c', Reach cs c c' → ∃ d, cs[c']? = some d ∧ Slice.compShallowOk cs d = true :=
    fun _ hr => deepAll_reach hok hr
  obtain ⟨t, qs, w⟩ := q
  unfold Slice.QualType.compObject? at hco
  split at hco
  · rename_i c' qs' w' heq
    cases heq
    split at hco
    · rename_i hp
      cases hco
      refine ⟨by simp [hasVolatile_eq, Slice.QualType.volatileHeld, Slice.CType.volatileElem, sliceQuals_vol hp], ?_⟩
      intro c₀ h₀
      cases h₀; exact reach
    · cases hco
  · rename_i c' q' w' n' qs' w'' heq
    cases heq
    split at hco
    · rename_i hp
      cases hco
      simp only [Bool.and_eq_true] at hp
      refine ⟨by simp [hasVolatile_eq, Slice.QualType.volatileHeld, Slice.CType.volatileElem,
        sliceQuals_vol hp.1.1, sliceQuals_vol hp.1.2], ?_⟩
      intro c₀ h₀
      cases h₀; exact reach
    · cases hco
  · cases hco

theorem good_of_flt {cs : Array Composite} {q : QualType} {k : FloatKind} (h : Slice.QualType.flt? q = some k) :
    Good cs q := by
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

/-- **The facts of an object the slice checks** (`checkLocal`,
`checkCompObj`): an object type of the slice, `Good`, of a positive size,
and of a positive alignment dividing 16. -/
theorem local_ok {cs : Array Composite} {fn : String} {loc : SrcPos} {what : String} {v : LocalVar}
    (h1 : (Slice.checkLocal fn v true).rejections.isEmpty = true)
    (h2 : (Slice.checkCompObj cs loc what v.type v.align).rejections.isEmpty = true) :
    ObjTy v.type ∧
      Good cs v.type ∧ (C.objSize Target.x86_64_linux cs v.type.ty).any (0 < ·) = true ∧
      0 < v.align ∧ 16 % v.align = 0 := by
  unfold Slice.checkLocal at h1
  simp only [rej_append, isEmpty_append] at h1
  have hobj := h1.1.2
  have hal := h1.2
  split at hobj
  · simp [reject_append_ne] at hobj
  rename_i hvf
  unfold Slice.checkObjTy at hobj
  cases ho : Slice.QualType.object? v.type with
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
    refine ⟨.inl (by simp [ho]), hg, ?_, ?_⟩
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
      cases hfp : Slice.CType.fnTyOut v.type.ty
      rotate_left
      · rw [hfp] at hobj; simp [reject_ne] at hobj
      rw [hfp] at hobj
      simp only [Bool.false_eq_true, ↓reduceIte] at hobj
      cases hfk : Slice.QualType.flt? v.type with
      | none => rw [hfk] at hobj; simp [reject_ne] at hobj
      | some k =>
        have hfs : (Slice.QualType.flt? v.type).isSome = true := by simp [hfk]
        obtain ⟨n, hn, hpos⟩ := flt_objSize (cs := cs) hfs
        unfold Slice.checkAlign at hal
        simp only [hvf, Bool.false_eq_true, ↓reduceIte] at hal
        rw [ho] at hal
        simp only at hal
        rw [hfk] at hal
        have hal := ite_ok hal
        simp only [beq_iff_eq] at hal
        refine ⟨.inr (.inr hfs), good_of_flt hfk, by simp [hn, hpos], ?_⟩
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
        refine ⟨.inr (.inl (by simp [hco])), good_of_comp hco hok, compObject_pos hco hsz hp'.1.1.1.1.1.2, ?_⟩
        rcases hal with h | ⟨-, h⟩ <;> rw [h]
        · exact ⟨hapos, hadvd⟩
        · rw [Nat.max_eq_right hle]; decide
      · simp [reject_ne] at h2

/-! ### The parameters -/

theorem not_compat_agg {T : Target} {P : Program} {a t : CType} (hc : Compatible T P a t)
    (ht : (Slice.CType.slice? t).isSome = true) (ha : (∃ e n, a = .array e n) ∨ ∃ c, a = .composite c) : False := by
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 ht
  rcases ha with ⟨e, n, rfl⟩ | ⟨c, rfl⟩ <;> rcases Lower.ctype_slice hτ with ⟨k, -, rfl, -⟩ | ⟨q, τ', rfl, -⟩ <;>
    cases hc <;> simp_all [CType.erase]

/-- A parameter whose passed type is compatible with its prototype's, of
the slice, and is its declared object type, up to typedef names, has its
prototype's slice type. -/
theorem param_slice {T : Target} {P : Program} (hP : NoLinked P) {a : CType} {q v : QualType} (hc : Compatible T P a q.ty)
    (hq' : Typed.sigTyOk q = true) (he : a.erase = v.ty.erase)
    (hobj : (Slice.QualType.object? v).isSome = true ∨ (Slice.QualType.compObject? v).isSome = true) :
    Slice.QualType.slice? v = Slice.QualType.slice? q := by
  have hqs := sigTy_of_sig hq'
  have hq := Typed.sigTyOk_slice hq'
  have hqq := slice_quals' hq
  obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hq
  obtain ⟨tq, qsq, wq, rfl, -, htq⟩ := Lower.slice_ty hτ
  have htq' : (Slice.CType.slice? tq).isSome = true := by simp [htq]
  -- The declared type is a slice type: an array or a structure or union is
  -- compatible with no slice type.
  have hvs : (Slice.QualType.slice? v).isSome = true := by
    obtain ⟨tv, qv, wv⟩ := v
    simp only [QualType.ty] at he hc
    cases tv
    case array e len =>
      refine (not_compat_agg hc htq' ?_).elim
      cases a <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, rfl⟩ | simp [CType.erase] at he
    case composite c =>
      refine (not_compat_agg hc htq' ?_).elim
      cases a <;> first | exact .inl ⟨_, _, rfl⟩ | exact .inr ⟨_, rfl⟩ | simp [CType.erase] at he
    all_goals
      rcases hobj with h | h <;>
        first
        | (simp [Slice.QualType.object?, Slice.QualType.compObject?] at h; done)
        | simpa [Slice.QualType.object?, Slice.QualType.compObject?] using h
  have hva : (Slice.CType.slice? a).isSome = true := by
    rw [← ctype_slice_erase, he, ctype_slice_erase]
    obtain ⟨tv, qv, wv⟩ := v
    simp only [Slice.QualType.slice?] at hvs
    split at hvs
    · exact hvs
    · cases hvs
  have e := compat_erase hP (.inr (.inl hva)) hqs hc
  rw [he] at e
  exact slice_eq_of_erase (slice_quals' hvs) hqq e

theorem slice_of_float {r : QualType} {k : FloatKind} (hr : r.ty = .float k) : Slice.QualType.slice? r = none := by
  cases h : Slice.QualType.slice? r with
  | none => rfl
  | some τ => exact absurd hr (not_float_of_slice h k)

/-- A parameter of a floating prototype type has its prototype's floating
type: only a floating type is compatible with one. -/
theorem param_flt {T : Target} {P : Program} {a : CType} {q v : QualType} {k : FloatKind}
    (hc : Compatible T P a q.ty) (hk : Slice.QualType.flt? q = some k) (he : a.erase = v.ty.erase)
    (hobj : ObjTy v) :
    Slice.QualType.slice? v = Slice.QualType.slice? q ∧ Slice.QualType.flt? v = Slice.QualType.flt? q := by
  have hqt := (flt_parts hk).2.1
  rw [hqt] at hc
  have hae : a.erase = .float k := by cases hc with | same h => exact h
  have hve : v.ty.erase = q.ty.erase := by rw [← he, hae, hqt]; rfl
  have hvt : v.ty = .float k := erase_float (by rw [hve, hqt]; rfl)
  exact ⟨by rw [slice_of_float hvt, slice_of_float hqt],
    flt_eq_of_erase hobj.fltTy (fun k' h => by rw [hqt] at h; cases h; exact hk) hve⟩

/-- A parameter's facts (`param_slice`, `param_flt`) for a prototype type
of the slice or floating. -/
theorem param_ok {T : Target} {P : Program} (hP : NoLinked P) {a : CType} {q v : QualType} (hc : Compatible T P a q.ty)
    (hq : ParTy q) (he : a.erase = v.ty.erase) (hobj : ObjTy v) :
    Slice.QualType.slice? v = Slice.QualType.slice? q ∧ Slice.QualType.flt? v = Slice.QualType.flt? q := by
  unfold ParTy at hq
  rcases Bool.or_eq_true_iff.1 hq with hq | hq
  · have hobj' : (Slice.QualType.object? v).isSome = true ∨ (Slice.QualType.compObject? v).isSome = true := by
      rcases hobj with h | h | h
      · exact .inl h
      · exact .inr h
      · exfalso
        obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
        have hvt := (flt_parts hk).2.1
        have hat : a = .float k := erase_float (by rw [he, hvt]; rfl)
        subst hat
        cases hc with
        | same h =>
          obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (Typed.sigTyOk_slice hq)
          exact not_float_of_slice hτ k (erase_float h.symm)
    obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 (Typed.sigTyOk_slice hq)
    have hvs := param_slice hP hc hq he hobj'
    obtain ⟨τ', hτ'⟩ : ∃ τ', Slice.QualType.slice? v = some τ' := ⟨τ, hvs.trans hτ⟩
    exact ⟨hvs, by rw [flt_none (not_float_of_slice hτ'), flt_none (not_float_of_slice hτ)]⟩
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hq
    exact param_flt hc hk he hobj

theorem params_slice {T : Target} {P : Program} (hP : NoLinked P) :
    ∀ (ps : List Param) (qs : List QualType), ps.length = qs.length →
      (∀ pq ∈ ps.zip qs, Compatible T P pq.1.incoming.ty pq.2.ty) →
      (∀ pa ∈ ps, pa.incoming.ty.erase = pa.var.type.ty.erase) →
      (∀ pa ∈ ps, ObjTy pa.var.type) →
      (∀ q ∈ qs, ParTy q) →
      ps.map (fun pa => Slice.QualType.slice? pa.var.type) = qs.map Slice.QualType.slice? ∧
      ps.map (fun pa => Slice.QualType.flt? pa.var.type) = qs.map Slice.QualType.flt? ∧
      ∀ pa ∈ ps, ParTy pa.var.type
  | [], [], _, _, _, _, _ => ⟨rfl, rfl, fun _ h => by cases h⟩
  | pa :: ps, q :: qs, hl, hc, he, ho, hq => by
    simp only [List.map_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp]
    have h1 := param_ok hP (hc (pa, q) (by simp)) (hq q (by simp)) (he pa (by simp)) (ho pa (by simp))
    have ih := params_slice hP ps qs (by simpa using hl) (fun pq h => hc pq (by simp [h]))
      (fun pa h => he pa (by simp [h])) (fun pa h => ho pa (by simp [h])) (fun q h => hq q (by simp [h]))
    refine ⟨⟨h1.1, ih.1⟩, ⟨h1.2, ih.2.1⟩, ?_, ih.2.2⟩
    have := hq q (by simp)
    unfold ParTy Typed.sigTyOk at this ⊢
    rw [h1.1, h1.2]; exact this
  | [], _ :: _, hl, _, _, _, _ | _ :: _, [], hl, _, _, _, _ => by simp at hl

/-! ### Function definitions -/

/-- **`Typed.func` of a function definition of a well-typed unit of the
slice.** -/
theorem func_of {p : Program} (hw : Check.WellTyped Target.x86_64_linux p) (hs : Slice.InSlice p)
    {f : FunctionDecl} (hf : f ∈ p.functions.toList) {b : FunctionBody} (hb : f.body = some b) :
    Typed.func Target.x86_64_linux p f b true false true = true := by
  have hFW := (hw.functions f hf).body b hb
  have hcf := (Lower.SliceCheck.check_functionAt' (fl := true) hs hf (by simp [hb])).1
  have hcf₀ := hcf
  have hft := funType_parts (funType_of_checkFunction hcf)
  unfold Slice.checkFunction at hcf
  simp only [rej_append, isEmpty_append, hb] at hcf
  obtain ⟨⟨⟨⟨-, -⟩, -⟩, hinl⟩, ⟨⟨⟨⟨⟨⟨hknr, -⟩, hunp⟩, hps⟩, hls⟩, hst⟩, -⟩⟩ := hcf
  have hknr := ite_not_ok hknr
  have hinl := ite_not_ok hinl
  rw [← Array.foldl_toList] at hps hls
  have hpa := foldl_empty' _ (fun acc pa => by simp [rej_append, Slice.ok, Array.append_assoc]) _ _ hps
  have hla := (foldl_empty _ (fun v => (Slice.checkLocal f.name v true).rejections)
    (fun acc v => rej_append _ _) _ _ hls).2
  -- The structures and unions of the definition (`Slice.compFunction`).
  have hcc := check_comps hs
  unfold Slice.checkComps at hcc
  rw [rej_append, isEmpty_append, rej_append, isEmpty_append] at hcc
  have hfs := hcc.1.2
  have hcomp := (foldl_empty _ (fun f => (Slice.compFunction p.composites p.functions f true).rejections)
    (fun acc f => rej_append _ _) _ _ hfs).2 f hf
  unfold Slice.compFunction at hcomp
  simp only [hb, rej_append, isEmpty_append] at hcomp
  obtain ⟨⟨hvo, -⟩, hcs⟩ := hcomp
  have hvo := (foldl_empty _ (fun v : LocalVar => (Slice.checkCompObj p.composites v.loc
      s!"'{v.name}' in '{f.name}'" v.type v.align).rejections) (fun acc v => rej_append _ _) _ _ hvo).2
  let vars := b.params.toList.map (·.var) ++ b.locals.toList
  have hloc : ∀ v ∈ vars, (Slice.checkLocal f.name v true).rejections.isEmpty = true := by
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
      Slice.InSlice.strings hs, noLinked_of (Lower.SliceCheck.check_linkedForwardAt hs)⟩
  have hO : Objs X f.type.ret :=
    { target := rfl
      nodup := hFW.namesUnique
      good := fun v hv => (hok v hv).2.1
      obj := fun v hv => (hok v hv).1.objTyV
      nonvol := fun v hv => (hok v hv).1.hasVolatile
      size := fun v hv => by
        have := (hok v hv).2.2.1
        cases h : C.objSize Target.x86_64_linux p.composites v.type.ty <;> simp_all
      ret := by
        have := hft
        simp only [Typed.sliceSig, Bool.and_eq_true, Bool.or_eq_true] at this
        exact (or_assoc.1 this.2).imp_left Typed.sigTyOk_slice }
  have hrefs : ∀ x ∈ C.stmtRefs b.body, x ∈ C.usedSyms p := fun x hx =>
    List.mem_append_left _ (List.mem_flatMap.2 ⟨f, hf, by simp [hb, hx]⟩)
  have hpar := hFW.params
  have hsig := hft
  simp only [Typed.sliceSig, Bool.and_eq_true, List.all_eq_true] at hsig
  -- The type the definition is entered at (`Slice.defType`): its own,
  -- or, without a prototype, its parameters' declared types.
  have hdef : b.params.toList.map (fun pa => Slice.QualType.slice? pa.var.type) =
        (Slice.defType f b).params.map Slice.QualType.slice? ∧
      b.params.toList.map (fun pa => Slice.QualType.flt? pa.var.type) =
        (Slice.defType f b).params.map Slice.QualType.flt? ∧
      (∀ pa ∈ b.params.toList, ParTy pa.var.type) ∧ ∀ q ∈ (Slice.defType f b).params, ParTy q := by
    by_cases hpro : f.type.prototyped = true
    · rw [Slice.defType_of_prototyped hpro]
      have hk : b.knr = false := by simpa [hpro] using hknr
      obtain ⟨hlen, hcompat⟩ := hpar.1 hpro
      have herase : ∀ pa ∈ b.params.toList, pa.incoming.ty.erase = pa.var.type.ty.erase := fun pa h => by
        have := (hpar.2 pa h).2; rw [hk] at this; exact this.1
      obtain ⟨hmap, hfmap, hpty⟩ := params_slice hS.noLinked b.params.toList f.type.params (by simpa using hlen) hcompat herase
        (fun pa h => (hok pa.var (List.mem_append_left _ (List.mem_map_of_mem h))).1) hsig.1
      exact ⟨hmap, hfmap, hpty, hsig.1⟩
    · have hd : Slice.defType f b = .mk f.type.ret (b.params.toList.map (·.var.type)) f.type.variadic true := by
        simp [Slice.defType, hpro]
      rw [hd]
      simp only [hpro, Bool.false_eq_true, ite_false] at hunp
      rw [← Array.foldl_toList] at hunp
      have hall := (foldl_empty _ (fun pa : Param =>
        (Slice.checkSigTy pa.var.loc s!"a parameter of '{f.name}'" pa.var.type true).rejections)
        (fun acc pa => rej_append _ _) _ _ hunp).2
      have hpt : ∀ pa ∈ b.params.toList, ParTy pa.var.type := fun pa hpa' => by
        unfold ParTy
        rw [Bool.or_eq_true]
        exact checkSigTy_okF (hall pa hpa')
      refine ⟨by
          show _ = List.map Slice.QualType.slice? (List.map (fun x => x.var.type) b.params.toList)
          rw [List.map_map]; rfl, by
          show _ = List.map Slice.QualType.flt? (List.map (fun x => x.var.type) b.params.toList)
          rw [List.map_map]; rfl, hpt, ?_⟩
      intro q hq
      obtain ⟨pa, hpa', rfl⟩ := List.mem_map.1 hq
      exact hpt pa hpa'
  obtain ⟨hmap, hfmap, hpty, hdpar⟩ := hdef
  -- The flags agree on the parameters' and the result's types.
  have hpag : ∀ pa ∈ b.params.toList, Slice.QualType.sliceV? pa.var.type = Slice.QualType.slice? pa.var.type :=
    fun pa h => (hpty pa h).valTy.sliceV
  have hdag : ∀ q ∈ (Slice.defType f b).params, Slice.QualType.sliceV? q = Slice.QualType.slice? q :=
    fun q h => (hdpar q h).valTy.sliceV
  have hrag : Slice.QualType.sliceV? f.type.ret = Slice.QualType.slice? f.type.ret :=
    ValTy.sliceV (hO.ret.elim (fun h => .inr (.inl h)) fun h => h.elim (fun h => .inr (.inr h)) .inl)
  unfold Typed.func
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq, beq_iff_eq]
  have hpty' : ∀ x ∈ b.params.toList,
      ((Slice.QualType.sliceAt? true x.var.type).isSome || (Slice.QualType.flt? x.var.type).isSome) = true :=
    fun x hx => by
      rw [sliceAt_eq (hpag x hx)]
      exact (Bool.or_eq_true_iff.1 (hpty x hx)).elim (fun h => by simp [Typed.sigTyOk_slice h])
        (fun h => by simp [h])
  have hmap' : b.params.toList.map (fun pa => Slice.QualType.sliceAt? true pa.var.type) =
      (Slice.defType f b).params.map (Slice.QualType.sliceAt? true) := by
    rw [List.map_congr_left (fun pa h => sliceAt_eq (hpag pa h)),
      List.map_congr_left (fun q h => sliceAt_eq (hdag q h))]
    exact hmap
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, hFW.namesUnique⟩, ?_⟩, hpty'⟩, hmap'⟩, ?_⟩, ?_⟩, names_nodup hFW⟩, ?_⟩, ?_⟩, ?_⟩,
    labelsOk_of hFW⟩
  · intro pa h
    have := hpa pa h
    simp only [rej_append, isEmpty_append] at this
    exact notBool_of (ite_ok this.1.1.2)
  · intro v hv
    obtain ⟨-, -, hsz, hpos, hdvd⟩ := hok v hv
    cases h : C.objSize Target.x86_64_linux p.composites v.type.ty with
    | none => rw [h] at hsz; cases hsz
    | some n =>
      rw [h] at hsz
      simp only [Option.any_some, decide_eq_true_eq] at hsz
      simp [hpos, hdvd, hsz]
  · first | exact hfmap | (rw [hfmap]; exact beq_self_eq_true _)
  · refine ⟨?_, variadicProto_of_checkFunction hb hcf₀⟩
    rw [funTypeOk_vo (by simpa only [Slice.namedType_params] using hdag)
      (by simpa only [Slice.namedType_ret, Slice.defType_ret] using hrag)]
    simp only [Typed.funTypeOk, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, Slice.namedType_variadic,
      Slice.namedType_prototyped, Slice.namedType_params, Slice.namedType_ret, Slice.defType_prototyped,
      Slice.defType_ret]
    exact ⟨⟨⟨rfl, trivial⟩, fun q hq => Bool.or_eq_true_iff.1 (hdpar q hq)⟩,
      by simpa only [Bool.or_eq_true] using hsig.2⟩
  · exact stmt_of hO b.body hS rfl hFW.body hst hcs hrefs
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
