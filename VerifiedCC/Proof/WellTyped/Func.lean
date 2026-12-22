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
  `param_ok`); for a K&R definition, which the slice keeps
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
-- refusal of pointers to volatile: generalised by #1190 (a)-2
theorem local_okS {cs : Array Composite} {fn : String} {loc : SrcPos} {what : String} {v : LocalVar}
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

/-- `local_okS` at the invariant's object types. -/
-- interface of #1190 (a)-2: re-proved there, statement unchanged
theorem local_ok {cs : Array Composite} {fn : String} {loc : SrcPos} {what : String} {v : LocalVar}
    (h1 : (Slice.checkLocal fn v true).rejections.isEmpty = true)
    (h2 : (Slice.checkCompObj cs loc what v.type v.align).rejections.isEmpty = true) :
    ObjTyV true v.type ∧
      Good cs v.type ∧ (C.objSize Target.x86_64_linux cs v.type.ty).any (0 < ·) = true ∧
      0 < v.align ∧ 16 % v.align = 0 :=
  let h := local_okS h1 h2
  ⟨.inl h.1, h.2⟩

theorem not_compat_agg {T : Target} {P : Program} {a t : CType} (hc : Compatible T P a t)
    (ht : (Slice.CType.sliceV? t).isSome = true ∨ ∃ k, t = .float k)
    (ha : (∃ e n, a = .array e n) ∨ ∃ c, a = .composite c) : False := by
  rcases ht with ht | ⟨k, rfl⟩
  · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 ht
    rcases ha with ⟨e, n, rfl⟩ | ⟨c, rfl⟩ <;> rcases Lower.ctype_sliceV hτ with ⟨k, -, rfl, -⟩ | ⟨q, τ', rfl, -⟩ <;>
      cases hc <;> simp_all [CType.erase]
  · rcases ha with ⟨e, n, rfl⟩ | ⟨c, rfl⟩ <;> cases hc <;> simp_all [CType.erase]

/-- A value type of the invariant at `true`, not `void`, is of
`CType.sliceV?` or floating. -/
theorem ValTyV.ct {q : QualType} (h : ValTyV true q) (hv : q.ty ≠ .void) :
    (Slice.CType.sliceV? q.ty).isSome = true ∨ ∃ k, q.ty = .float k := by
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
theorem sigTy_of_ct {a t : CType} (he : a.erase = t.erase)
    (h : (Slice.CType.sliceV? t).isSome = true ∨ ∃ k, t = .float k) : SigTy a := by
  rcases h with h | ⟨k, rfl⟩
  · exact .inr (.inl (by rw [← ctype_sliceV_erase, he, ctype_sliceV_erase]; exact h))
  · exact .inr (.inr (.inr (.inr (.inr ⟨k, erase_float he⟩))))

/-- A parameter object of the invariant at `true`, without a volatile
part, whose passed type is compatible with its prototype's, of `ParP`,
and is its declared type up to typedef names, has its prototype's
`sliceV?` and floating types: an array or a structure or union is
compatible with no value type. -/
theorem param_ok {T : Target} {P : Program} (hP : NoLinked P) {a : CType} {q v : QualType} (hc : Compatible T P a q.ty)
    (hq : ParP q) (he : a.erase = v.ty.erase) (hobj : ObjTyV true v) (hnv : C.hasVolatile v = false) :
    Slice.QualType.sliceV? v = Slice.QualType.sliceV? q ∧ Slice.QualType.flt? v = Slice.QualType.flt? q := by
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
  have hvV : ValTyV true v := by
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
      rcases Lower.ctype_sliceV hτ with ⟨k, -, hk, -⟩ | ⟨p, τ', hp, -⟩
      · rw [hk] at hc; cases hc <;> simp_all [CType.erase]
      · rw [hp] at hc; cases hc <;> simp_all [CType.erase]
    · rw [h] at hc; cases hc <;> simp_all [CType.erase]
  have e := compat_erase hP (sigTy_of_ct he (hvV.ct hvnv)) (sigTy_of_ct rfl hqc) hc
  rw [he] at e
  have hsm := hvV.same hqV e
  exact ⟨hsm.1, hsm.2.1⟩

theorem params_slice {T : Target} {P : Program} (hP : NoLinked P) :
    ∀ (ps : List Param) (qs : List QualType), ps.length = qs.length →
      (∀ pq ∈ ps.zip qs, Compatible T P pq.1.incoming.ty pq.2.ty) →
      (∀ pa ∈ ps, pa.incoming.ty.erase = pa.var.type.ty.erase) →
      (∀ pa ∈ ps, ObjTyV true pa.var.type ∧ C.hasVolatile pa.var.type = false) →
      (∀ q ∈ qs, ParP q) →
      ps.map (fun pa => Slice.QualType.sliceV? pa.var.type) = qs.map Slice.QualType.sliceV? ∧
      ps.map (fun pa => Slice.QualType.flt? pa.var.type) = qs.map Slice.QualType.flt? ∧
      ∀ pa ∈ ps, ParTy pa.var.type
  | [], [], _, _, _, _, _ => ⟨rfl, rfl, fun _ h => by cases h⟩
  | pa :: ps, q :: qs, hl, hc, he, ho, hq => by
    simp only [List.map_cons, List.cons.injEq, List.mem_cons, forall_eq_or_imp]
    have h1 := param_ok hP (hc (pa, q) (by simp)) (hq q (by simp)) (he pa (by simp)) (ho pa (by simp)).1
      (ho pa (by simp)).2
    have ih := params_slice hP ps qs (by simpa using hl) (fun pq h => hc pq (by simp [h]))
      (fun pa h => he pa (by simp [h])) (fun pa h => ho pa (by simp [h])) (fun q h => hq q (by simp [h]))
    refine ⟨⟨h1.1, ih.1⟩, ⟨h1.2, ih.2.1⟩, ?_, ih.2.2⟩
    have := (hq q (by simp)).parTy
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
  have hfP := checkFunType_sigP (funType_of_checkFunction hcf)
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
      obj := fun v hv => (hok v hv).1
      nonvol := fun v hv => (hok v hv).2.1.1
      size := fun v hv => by
        have := (hok v hv).2.2.1
        cases h : C.objSize Target.x86_64_linux p.composites v.type.ty <;> simp_all
      ret := hfP.2.elim (fun h => .inl (.inl h)) fun h => h.elim (fun h => .inl (.inr h)) .inr }
  have hrefs : ∀ x ∈ C.stmtRefs b.body, x ∈ C.usedSyms p := fun x hx =>
    List.mem_append_left _ (List.mem_flatMap.2 ⟨f, hf, by simp [hb, hx]⟩)
  have hpar := hFW.params
  have hsig := hft
  simp only [Typed.sliceSig, Bool.and_eq_true, List.all_eq_true] at hsig
  -- The type the definition is entered at (`Slice.defType`): its own,
  -- or, without a prototype, its parameters' declared types.
  have hdef : b.params.toList.map (fun pa => Slice.QualType.sliceV? pa.var.type) =
        (Slice.defType f b).params.map Slice.QualType.sliceV? ∧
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
        (fun pa h => have ho := hok pa.var (List.mem_append_left _ (List.mem_map_of_mem h)); ⟨ho.1, ho.2.1.1⟩)
        hfP.1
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
          show _ = List.map Slice.QualType.sliceV? (List.map (fun x => x.var.type) b.params.toList)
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
      ((Slice.QualType.sliceAt? true x.var.type).isSome || (Slice.QualType.flt? x.var.type).isSome) = true :=
    fun x hx => hpty x hx
  have hmap' : b.params.toList.map (fun pa => Slice.QualType.sliceAt? true pa.var.type) =
      (Slice.defType f b).params.map (Slice.QualType.sliceAt? true) := hmap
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
