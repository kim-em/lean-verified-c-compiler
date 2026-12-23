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
* a parameter's type is of the slice and has its prototype's slice and
  floating types, which the slice checks (`Slice.checkProtoParams`,
  `parTy_of_maps`: the two are compatible, C17 6.7.6.3p15, but since
  fn-ptr F3e a nested function type may have a prototype in one and
  none in the other); for a K&R definition, which the slice keeps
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

theorem good_of_slice {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {q : QualType} {τ : Ty} (h : Slice.QualType.slice? q = some τ) :
    Good cs es q := by
  have hq := slice_quals h
  obtain ⟨t, qs, w, rfl, -, ht⟩ := Lower.slice_ty h
  simp only [QualType.quals] at hq
  have hv := sliceQuals_vol hq
  rcases Lower.ctype_slice ht with ⟨k, -, rfl, rfl⟩ | ⟨q', τ', rfl, rfl⟩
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
    (h : Slice.QualType.object? q = some (τ, n)) : Good cs es q ∧ 16 % τ.size = 0 := by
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

/-- **The facts of an object the slice checks** (`checkLocal`,
`checkCompObj`): an object type of the slice, `Good`, of a positive size,
and of a positive alignment dividing 16. -/
theorem local_ok {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {fn : String} {loc : SrcPos} {what : String} {v : LocalVar}
    (h1 : (Slice.checkLocal fn v true).rejections.isEmpty = true)
    (h2 : (Slice.checkCompObj cs es loc what v.type v.align).rejections.isEmpty = true) :
    ObjTy v.type ∧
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
        obtain ⟨n, hn, hpos⟩ := flt_objSize (cs := cs) (es := es) hfs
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

/-- A parameter whose passed type is compatible with its prototype's, a
type of the slice's signatures, and is its declared object type up to
typedef names, has a declared type that is a slice type or a floating one
(so `Slice.checkProtoParams` compares it with its prototype's). -/
theorem param_sig {T : Target} {P : Program} {a : CType} {q v : QualType} (hc : Compatible T P a q.ty)
    (hq : ParTy q) (he : a.erase = v.ty.erase) (hobj : ObjTy v) :
    (Slice.QualType.slice? v).isSome = true ∨ (Slice.QualType.flt? v).isSome = true := by
  unfold ParTy at hq
  rcases Bool.or_eq_true_iff.1 hq with hq | hq
  · rcases hobj with h | h | h
    rotate_left 2
    · exact .inr h
    all_goals
      refine .inl ?_
      have hq' := Typed.sigTyOk_slice hq
      obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hq'
      obtain ⟨tq, qsq, wq, rfl, -, htq⟩ := Lower.slice_ty hτ
      have htq' : (Slice.CType.slice? tq).isSome = true := by simp [htq]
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
        first
        | (simp [Slice.QualType.object?, Slice.QualType.compObject?] at h; done)
        | simpa [Slice.QualType.object?, Slice.QualType.compObject?] using h
  · obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 hq
    have hqt := (flt_parts hk).2.1
    rw [hqt] at hc
    have hae : a.erase = .float k := by cases hc with | same h => exact h
    have hve : v.ty.erase = q.ty.erase := by rw [← he, hae, hqt]; rfl
    refine .inr ?_
    rw [flt_eq_of_erase hobj.fltTy (fun k' h => by rw [hqt] at h; cases h; exact hk) hve, hk]
    rfl

theorem map_eq_of_zip {α β γ : Type} {f : α → γ} {g : β → γ} :
    ∀ {l₁ : List α} {l₂ : List β}, l₁.length = l₂.length → (∀ x ∈ l₁.zip l₂, f x.1 = g x.2) → l₁.map f = l₂.map g
  | [], [], _, _ => rfl
  | a :: as, b :: bs, hl, h => by
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨h (a, b) (by simp), map_eq_of_zip (by simpa using hl) fun x hx => h x (by simp [hx])⟩
  | [], _ :: _, hl, _ | _ :: _, [], hl, _ => by simp at hl

/-- The parameters of a prototyped definition, whose declared types have
its type's parameters' slice and floating types (`Slice.checkProtoParams`,
fn-ptr F3e), are of the slice's signatures as those are (`ParTy`). -/
theorem parTy_of_maps : ∀ {ps : List Param} {qs : List QualType},
    ps.map (fun pa => Slice.QualType.slice? pa.var.type) = qs.map Slice.QualType.slice? →
    ps.map (fun pa => Slice.QualType.flt? pa.var.type) = qs.map Slice.QualType.flt? →
    (∀ q ∈ qs, ParTy q) → ∀ pa ∈ ps, ParTy pa.var.type
  | [], _, _, _, _ => fun _ h => nomatch h
  | pa :: ps, q :: qs, h1, h2, hq => by
    simp only [List.map_cons, List.cons.injEq] at h1 h2
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · have := hq q (by simp)
      unfold ParTy Typed.sigTyOk at this ⊢
      rw [h1.1, h2.1]; exact this
    · exact parTy_of_maps h1.2 h2.2 (fun q' h => hq q' (by simp [h])) x hx
  | _ :: _, [], h1, _, _ => by simp at h1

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
  have hcomp := (foldl_empty _ (fun f => (Slice.compFunction p.composites p.enums p.functions f true).rejections)
    (fun acc f => rej_append _ _) _ _ hfs).2 f hf
  unfold Slice.compFunction at hcomp
  simp only [hb, rej_append, isEmpty_append] at hcomp
  obtain ⟨⟨hvo, -⟩, hcs⟩ := hcomp
  have hvo := (foldl_empty _ (fun v : LocalVar => (Slice.checkCompObj p.composites p.enums v.loc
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
        cases h : C.objSize Target.x86_64_linux p.composites p.enums v.type.ty <;> simp_all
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
      -- Its parameters' declared types have its type's slice types
      -- (`Slice.checkProtoParams`): compatible types (C17 6.7.6.3p15),
      -- which may differ in a nested function type's prototype (fn-ptr F3e).
      have hz₀ := Lower.SliceCheck.check_protoParamsAt (fl := true) hs hf hb hpro
      obtain ⟨hlen, hcompat⟩ := hpar.1 hpro
      have hk : b.knr = false := by simpa [hpro] using hknr
      -- Each declared type is a slice type or a floating one
      -- (`param_sig`), so the check compared it with its prototype's.
      have hz : ∀ x ∈ b.params.toList.zip f.type.params, Slice.QualType.slice? x.1.var.type = Slice.QualType.slice? x.2 ∧
          Slice.QualType.flt? x.1.var.type = Slice.QualType.flt? x.2 := by
        intro x hx
        rcases hz₀ x hx with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h
        rotate_left
        · -- The prototype's parameter is a type of the slice's
          -- signatures (`ParTy`), so a slice or floating one.
          have hq := (hsig.1 x.2 (List.of_mem_zip hx).2)
          unfold ParTy at hq
          rcases Bool.or_eq_true_iff.1 hq with hq | hq
          · have := Typed.sigTyOk_slice hq; rw [h1] at this; cases this
          · rw [h2] at hq; cases hq
        · have hpa := List.of_mem_zip hx
          have he : x.1.incoming.ty.erase = x.1.var.type.ty.erase := by
            have := (hpar.2 x.1 hpa.1).2; rw [hk] at this; exact this.1
          rcases param_sig (hcompat x hx) (hsig.1 x.2 hpa.2) he
            (hok x.1.var (List.mem_append_left _ (List.mem_map_of_mem hpa.1))).1 with h | h
          · rw [h1] at h; cases h
          · rw [h2] at h; cases h
      have hmap := map_eq_of_zip (f := fun pa : Param => Slice.QualType.slice? pa.var.type)
        (g := Slice.QualType.slice?) (by simpa using hlen) fun x hx => (hz x hx).1
      have hfmap := map_eq_of_zip (f := fun pa : Param => Slice.QualType.flt? pa.var.type)
        (g := Slice.QualType.flt?) (by simpa using hlen) fun x hx => (hz x hx).2
      exact ⟨hmap, hfmap, parTy_of_maps hmap hfmap hsig.1, hsig.1⟩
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
    cases h : C.objSize Target.x86_64_linux p.composites p.enums v.type.ty with
    | none => rw [h] at hsz; cases hsz
    | some n =>
      rw [h] at hsz
      simp only [Option.any_some, decide_eq_true_eq] at hsz
      simp [hpos, hdvd, hsz]
  · first | exact hfmap | (rw [hfmap]; exact beq_self_eq_true _)
  · refine ⟨Bool.or_eq_true_iff.2 (.inl ?_), variadicProto_of_checkFunction hb hcf₀⟩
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
