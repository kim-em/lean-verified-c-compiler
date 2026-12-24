/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SliceRefs
import VerifiedCC.Proof.CStep.Size
import VerifiedCC.Proof.WellTyped.Types
import LeanCFrontend.Check.WellTyped

/-!
# `Typed` from `WellTyped`: the unit's facts

Issue #28: totality against the frontend's judgement
(`TotalWTStatement`) owes `WellTyped ∧ InSlice ∧ Bounds ∧ Names → Typed ∧
Scoped`. This file proves the conjuncts of `Typed.checkAt true p false
true` about the unit as a whole (`typedAt_of_funcs`; `typed_of_funcs`,
`Typed`), leaving the facts of each function
definition (`Typed.func`, which `func_of` proves) as the premise:

* the functions have distinct symbols (`WellTyped.symbolsUnique`);
* every object the unit defines, or declares and uses, has a type of
  positive size (`global_pos`, from the slice's checks of the object);
* every function the unit uses and does not define is prototyped, with a
  signature of the slice (`Typed.usedDeclsOk`).

The last two use the notion of "used" of `Typed` and the lowering,
`C.usedSyms` (issue #28, part 2). The slice checks the declarations its
own references name, and those include `C.usedSyms`
(`SliceRefs.used_refs`). The coverage is one way: a reference the
flattening of a static initializer drops (`_Bool b = &g;` is the byte
`1`) is checked by the slice although `C.usedSyms` does not contain it.

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Frontend.Slice
open VerifiedCC.Proof.Lower.SliceCheck (rej_append isEmpty_append foldl_empty reject_ne reject_append_ne object_size)
open VerifiedCC.Proof.Lower.SliceRefs

/-! ### Symbols -/

/-- The functions of a well-typed unit have distinct symbols. -/
theorem fun_symbols_nodup {t : Target} {p : Program} (hw : Check.WellTyped t p) :
    (p.functions.toList.map (·.symbol)).Nodup := by
  have h := hw.symbolsUnique
  unfold Check.allSymbols at h
  exact List.Nodup.sublist ((List.sublist_append_right _ _).trans (List.sublist_append_left _ _)) h

theorem filterMap_symbol_sublist : ∀ l : List FunctionDecl,
    (l.filterMap fun f => if f.body.isSome then some f.symbol else none).Sublist (l.map (·.symbol))
  | [] => List.Sublist.slnil
  | f :: l => by
    rw [List.filterMap_cons, List.map_cons]
    split
    · exact (filterMap_symbol_sublist l).cons _
    · split at *
      · rename_i h; cases h; exact (filterMap_symbol_sublist l).cons₂ _
      · rename_i h; cases h

/-! ### The parts of `Slice.check` -/

/-- The structure and union part of `Slice.check`. -/
theorem check_comps {p : Program} (h : InSlice p) :
    (checkComps p (fun s => (defsOf true p).refs.toList.contains s) true).rejections.isEmpty = true := by
  unfold InSlice check checkAt at h
  simp only [isEmpty_append] at h
  exact h.1.1.1.1.1.2

/-- An object the unit defines, or declares and uses, passes the slice's
checks of objects: `checkGlobal` (by the definitions' part, or by the
declarations' part, which the definitions' references reach,
`used_refs`) and `compGlobal`. -/
theorem global_checked {p : Program} (h : InSlice p) {g : GlobalVar} (hg : g ∈ p.globals.toList)
    (hc : (g.status != .declaration || (C.usedSyms p).contains g.symbol) = true) :
    (checkGlobal p.enums g true).rejections.isEmpty = true ∧ (compGlobal p.composites p.enums p.functions g).rejections.isEmpty = true := by
  obtain ⟨hd, hdc⟩ := check_parts (fl := true) h
  have hused : (g.status == .declaration) = true → (defsOf true p).refs.toList.contains g.symbol = true := by
    intro hdecl
    have hu : g.symbol ∈ C.usedSyms p := by
      simp only [Bool.or_eq_true, List.contains_iff_mem] at hc
      rcases hc with hc | hc
      · simp [bne, hdecl] at hc
      · exact hc
    exact List.contains_iff_mem.2 (Array.mem_toList_iff.2 (used_refs (fl := true) h _ hu))
  constructor
  · by_cases hdecl : (g.status == .declaration) = true
    · unfold declsOf at hdc
      rw [rej_append, isEmpty_append] at hdc
      have hgs := hdc.1
      have := (foldl_empty _ (fun g => if g.status == .declaration && (defsOf true p).refs.toList.contains g.symbol
        then (checkGlobal p.enums g true ++ checkGlobalEnumStr p.composites p.enums g).rejections else #[])
        (fun acc g => by split <;> simp [rej_append, Array.append_assoc]) _ _ hgs).2 g hg
      have hm : g.symbol ∈ (defsOf true p).refs := by simpa using hused hdecl
      rw [if_pos (by simp [hdecl, hm]), rej_append, isEmpty_append] at this
      exact this.1
    · unfold defsOf defs₀Of at hd
      rw [rej_append, isEmpty_append, rej_append, isEmpty_append] at hd
      have hgs := hd.1.1
      have := (foldl_empty _ (fun g => if g.status == .declaration then #[] else
          (checkGlobal p.enums g true ++ checkGlobalEnumStr p.composites p.enums g).rejections)
        (fun acc g => by split <;> simp [rej_append, Array.append_assoc]) _ _ hgs).2 g hg
      simp only [hdecl, Bool.false_eq_true, ite_false, rej_append, isEmpty_append] at this
      exact this.1
  · have hcc := check_comps h
    unfold checkComps at hcc
    rw [rej_append, isEmpty_append, rej_append, isEmpty_append] at hcc
    have hgs := hcc.1.1
    have := (foldl_empty _ (fun g => if g.status != .declaration || (defsOf true p).refs.toList.contains g.symbol
      then (compGlobal p.composites p.enums p.functions g).rejections else #[]) (fun acc g => by split <;> simp [rej_append]) _ _ hgs).2 g hg
    have hc' : (g.status != .declaration || (defsOf true p).refs.toList.contains g.symbol) = true := by
      by_cases hdecl : (g.status == .declaration) = true
      · have hm : g.symbol ∈ (defsOf true p).refs := by simpa using hused hdecl
        simp [hm]
      · have : (g.status != .declaration) = true := by simpa [bne] using hdecl
        simp [this]
    rw [if_pos hc'] at this
    exact this

/-! ### Sizes of objects -/

/-- `deepAll` holds of its root entry, which exists. -/
theorem deepAll_root {cs : Array Composite} {P : Composite → Bool} {c : Nat} (h : deepAll cs P c = true) :
    ∃ d, cs[c]? = some d ∧ P d = true := by
  unfold deepAll at h
  rw [deepAllGo] at h
  cases hc : cs[c]? with
  | none => rw [hc] at h; cases h
  | some d =>
    rw [hc] at h
    have hseen : ((Array.replicate cs.size false)[c]?.getD false) = false := by
      rw [Array.getElem?_replicate]; split <;> rfl
    simp only [hseen, Bool.false_eq_true, if_false, Bool.and_eq_true] at h
    exact ⟨d, rfl, h.1⟩

/-- A structure or union of the slice (`compOk`) has a positive size. -/
theorem compOk_size {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {c : Nat} (h : compOk cs es c = true) :
    ∃ sz, C.compSize cs c = some sz ∧ 0 < sz := by
  obtain ⟨d, hd, hp⟩ := deepAll_root h
  simp only [compShallowOk, Bool.and_eq_true, decide_eq_true_eq] at hp
  refine ⟨d.size, ?_, hp.1.1.1.1.1.2⟩
  simp [C.compSize, hd, hp.1.1.1.1.1.1]

/-- A structure or union object, or an array of them to any depth, has
the size of its entry times the number of structures or unions. -/
theorem compObject_objSize {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} : ∀ {q : QualType} {c n sz : Nat},
    QualType.compObject? q = some (c, n) → C.compSize cs c = some sz →
    C.objSize Target.x86_64_linux cs es q.ty = some (n * sz)
  | .mk t qs w, c, n, sz, hco, hsz => by
    rcases compObject_cases hco with ⟨h1, -, rfl⟩ | ⟨⟨et, eq, ew⟩, k, m, h1, -, -, he, rfl⟩
    · simp only [QualType.ty] at h1; subst h1; simp [QualType.ty, C.objSize, hsz]
    · simp only [QualType.ty] at h1; subst h1
      have := compObject_objSize (es := es) he hsz
      simp only [QualType.ty] at this
      simp [QualType.ty, C.objSize, this, Nat.mul_assoc]
termination_by q => sizeOf q
decreasing_by all_goals (subst_vars; simp_wf; omega)

/-- A structure or union object, or an array of them, of an entry of
positive size has a positive size. -/
theorem compObject_pos {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {q : QualType} {c n sz : Nat}
    (hco : QualType.compObject? q = some (c, n)) (hsz : C.compSize cs c = some sz) (hpos : 0 < sz) :
    (C.objSize Target.x86_64_linux cs es q.ty).any (0 < ·) = true := by
  have hn : 0 < n := compObject_count_pos hco
  simp [compObject_objSize hco hsz, Nat.mul_pos hn hpos]

/-- A floating object has a positive size. -/
theorem flt_objSize {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {q : QualType} (h : (QualType.flt? q).isSome = true) :
    ∃ n, C.objSize Target.x86_64_linux cs es q.ty = some n ∧ 0 < n := by
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨-, ht, hk'⟩ := flt_parts hk
  rw [ht]
  cases k
  · exact ⟨(Target.x86_64_linux.floatLayout .float).size,
      by simp [C.objSize, C.scalarSize]; exact ⟨_, rfl⟩, by decide⟩
  · exact ⟨(Target.x86_64_linux.floatLayout .double).size,
      by simp [C.objSize, C.scalarSize]; exact ⟨_, rfl⟩, by decide⟩
  · exact absurd rfl hk'

/-- A pointer object has a positive size. -/
theorem ptr_objSize {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {q : QualType} (h : ∃ p, q.ty = .pointer p) :
    ∃ n, C.objSize Target.x86_64_linux cs es q.ty = some n ∧ 0 < n := by
  obtain ⟨p, hp⟩ := h
  rw [hp]
  exact ⟨Target.x86_64_linux.pointer.size, by simp [C.objSize, C.scalarSize], by decide⟩

/-- An object of a type of `sliceV?` (an integer or a pointer) has a
positive size. -/
theorem sliceV_objSize {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {q : QualType} {τ : Ty} (h : Slice.QualType.sliceV? es q = some τ) :
    ∃ n, C.objSize Target.x86_64_linux cs es q.ty = some n ∧ 0 < n := by
  obtain ⟨t, qs, w, rfl, ht⟩ := Lower.sliceV_ty h
  rcases Lower.ctype_sliceV ht with ⟨k, hk, rfl | ⟨eId, rfl, hes⟩, -⟩ | ⟨p, -, rfl, -⟩
  · refine ⟨(Target.x86_64_linux.intLayout k).size, by simp [QualType.ty, C.objSize, C.scalarSize], ?_⟩
    cases k <;> first | decide | simp [Slice.intKindOk] at hk
  · refine ⟨(Target.x86_64_linux.intLayout k).size, by
      simp [QualType.ty, C.objSize, C.scalarSize, Frontend.Slice.enumSliceKind?_enumKind hes], ?_⟩
    cases k <;> first | decide | simp [Slice.intKindOk] at hk
  · exact ptr_objSize ⟨p, rfl⟩

/-- A volatile object of the slice (`Slice.volObjTy`) has a positive size. -/
theorem volObjTy_pos {cs : Array Composite} {es : Array LeanCFrontend.Ast.EnumInfo} : ∀ {q : QualType}, Slice.volObjTy q = true →
    ∃ n, C.objSize Target.x86_64_linux cs es q.ty = some n ∧ 0 < n
  | .mk (.array e (.fixed n)) _ _, h => by
    simp only [Slice.volObjTy, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨m, hm, hp⟩ := volObjTy_pos (cs := cs) (es := es) h.2
    obtain ⟨t, _, _⟩ := e
    exact ⟨n * m, by simp_all [QualType.ty, C.objSize], Nat.mul_pos h.1.2 hp⟩
  | .mk (.int k) _ _, h => by
    simp only [Slice.volObjTy, Bool.and_eq_true] at h
    cases k <;> simp_all [intKindOk, QualType.ty, C.objSize, C.scalarSize] <;> decide
  | .mk (.array _ .incomplete) _ _, h | .mk (.array _ (.variable _)) _ _, h
  | .mk (.array _ .unspecified) _ _, h
  | .mk .void _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h | .mk (.complex _) _ _, h
  | .mk (.function _) _ _, h | .mk (.composite _) _ _, h | .mk .nullptr _ _, h
  | .mk (.pointer _) _ _, h | .mk (.atomic ..) _ _, h => by simp [Slice.volObjTy] at h

/-- **An object the slice checks has a type of positive size.** -/
theorem global_pos {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {fs : Array FunctionDecl} {g : GlobalVar} (h1 : (checkGlobal es g true).rejections.isEmpty = true)
    (h2 : (compGlobal cs es fs g).rejections.isEmpty = true) :
    (C.objSize Target.x86_64_linux cs es g.type.ty).any (0 < ·) = true := by
  unfold checkGlobal at h1
  simp only [rej_append, isEmpty_append] at h1
  have hobj := h1.1.1.1.1.1
  unfold checkObjTyV at hobj
  split at hobj
  · split at hobj
    · obtain ⟨n, hn, hpos⟩ := volObjTy_pos (cs := cs) (es := es) ‹_›
      simp [hn, hpos]
    · simp [reject_append_ne] at hobj
  unfold checkObjTy at hobj
  cases ho : QualType.object? es g.type with
  | some tn =>
    obtain ⟨t, n⟩ := tn
    obtain ⟨hn, hs⟩ := object_size ho
    rw [hs cs]
    simpa using Nat.mul_pos hn (Lower.SliceCheck.ty_size_pos t)
  | none =>
    rw [ho] at hobj
    cases hco : QualType.compObject? g.type with
    | none =>
      rw [hco] at hobj
      simp only at hobj
      cases hfp : Slice.CType.fnTyOut es g.type.ty
      rotate_left
      · by_cases hp : (QualType.sliceP? es g.type).isSome = true
        · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hp
          obtain ⟨n, hn, hpos⟩ := sliceV_objSize (cs := cs) (es := es) (Lower.sliceV_of_sliceP hτ)
          simp [hn, hpos]
        rw [hfp] at hobj; simp [hp, reject_ne] at hobj
      by_cases hp : (QualType.sliceP? es g.type).isSome = true
      · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 hp
        obtain ⟨n, hn, hpos⟩ := sliceV_objSize (cs := cs) (es := es) (Lower.sliceV_of_sliceP hτ)
        simp [hn, hpos]
      rw [hfp] at hobj
      simp only [hp, Bool.false_eq_true, ↓reduceIte] at hobj
      split at hobj
      · rename_i hf
        obtain ⟨n, hn, hpos⟩ := flt_objSize (cs := cs) (es := es) hf
        simp [hn, hpos]
      · simp [reject_ne] at hobj
    | some cn =>
      obtain ⟨c, n⟩ := cn
      unfold compGlobal at h2
      rw [rej_append, isEmpty_append] at h2
      have hc := h2.1
      unfold checkCompObj at hc
      rw [hco] at hc
      simp only at hc
      split at hc
      · rename_i hok
        obtain ⟨sz, hsz, hpos⟩ := compOk_size hok
        exact compObject_pos hco hsz hpos
      · simp [reject_ne] at hc

/-! ### Declarations the unit uses -/

/-- The refusal of an enumerated parameter, result or argument
(`enumSigReject`) before a check `r`: a type it passes is not enumerated,
and passes `r`. -/
theorem enumIf_ok {es : Array EnumInfo} {loc : SrcPos} {w : String} {q : QualType} {r : Result}
    (h : (if Slice.CType.enumHeld q.ty then enumSigReject es loc w q else r).rejections.isEmpty = true) :
    Slice.CType.enumHeld q.ty = false ∧ r.rejections.isEmpty = true := by
  split at h
  · rename_i he
    exfalso
    simp [enumSigReject, he, reject_ne] at h
  · rename_i he
    exact ⟨by simpa using he, h⟩

/-- A checked parameter or result type that is not enumerated is one of
`Typed.sigTyOk` at `vol := true` (with its pointers to volatile, #1190
(a)). -/
theorem checkTy_sig {es : Array EnumInfo} {loc : SrcPos} {w : String} {q : QualType}
    (h : (checkTy es loc w q).rejections.isEmpty = true) (hne : Slice.CType.enumHeld q.ty = false) :
    Typed.sigTyOk es q true = true := by
  unfold checkTy at h
  split at h
  · rename_i t ht
    simp [Typed.sigTyOk, hne, Lower.sliceV_of_sliceP ht]
  · split at h <;> simp [reject_ne] at h

/-- A checked parameter or result type of the floats slice is one of
`Typed.sigTyOk` or a floating type. -/
theorem checkTy_sigF {es : Array EnumInfo} {loc : SrcPos} {w : String} {q : QualType}
    (h : (checkTy es loc w q true).rejections.isEmpty = true) (hne : Slice.CType.enumHeld q.ty = false) :
    Typed.sigTyOk es q true = true ∨ (Slice.QualType.flt? q).isSome = true := by
  unfold checkTy at h
  split at h
  · rename_i t ht
    refine .inl ?_
    simp [Typed.sigTyOk, hne, Lower.sliceV_of_sliceP ht]
  · split at h
    · simp [reject_ne] at h
    · simp only at h
      split at h
      · exact .inr ‹_›
      · simp [reject_ne] at h

/-- A parameter type of a function without a prototype, checked
(`checkSigTy`, which refuses one holding a pointer to a function before
`checkTy`'s check), is one of `Typed.sigTyOk` or a floating type. -/
theorem checkSigTy_okF {es : Array EnumInfo} {loc : SrcPos} {w : String} {q : QualType}
    (h : (checkSigTy es loc w q true).rejections.isEmpty = true) :
    Typed.sigTyOk es q true = true ∨ (Slice.QualType.flt? q).isSome = true := by
  obtain ⟨hne, h⟩ := enumIf_ok (by unfold checkSigTy at h; exact h)
  split at h
  · simp [reject_ne] at h
  · exact checkTy_sigF h hne

/-- A checked function type has a signature of the slice. -/
theorem checkFunType_sliceSig {es : Array EnumInfo} {loc : SrcPos} {name : String} {f : FunType}
    (h : (checkFunType es loc name f true).rejections.isEmpty = true) : Typed.sliceSig es f true true = true := by
  unfold checkFunType at h
  simp only [rej_append, isEmpty_append] at h
  obtain ⟨hr, hps⟩ := h
  simp only [Typed.sliceSig, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true]
  constructor
  · rw [← List.foldl_toArray] at hps
    intro q hq
    have := (foldl_empty _ (fun q => (if Slice.CType.enumHeld q.ty then enumSigReject es loc s!"a parameter of '{name}'" q
        else checkTy es loc s!"a parameter of '{name}'" q true).rejections)
      (fun acc q => rfl) _ _ (by simpa using hps)).2 q hq
    obtain ⟨hne, h⟩ := enumIf_ok this
    exact checkTy_sigF h hne
  · split at hr
    · rename_i hv; exact Or.inr (by simpa using hv)
    · obtain ⟨hne, h⟩ := enumIf_ok hr
      exact Or.inl (checkTy_sigF h hne)

/-- The parameters of a checked function type, with or without its
result (`memRes`), are of the slice's signatures. -/
theorem checkFunType_params {es : Array EnumInfo} {loc : SrcPos} {name : String} {f : FunType} {mr : Bool}
    (h : (checkFunType es loc name f true mr).rejections.isEmpty = true) :
    ∀ q ∈ f.params, (Typed.sigTyOk es q true || (Slice.QualType.flt? q).isSome) = true := by
  unfold checkFunType at h
  simp only [rej_append, isEmpty_append] at h
  have hps := h.2
  rw [← List.foldl_toArray] at hps
  intro q hq
  have := (foldl_empty _ (fun q => (if Slice.CType.enumHeld q.ty then enumSigReject es loc s!"a parameter of '{name}'" q
      else checkTy es loc s!"a parameter of '{name}'" q true).rejections)
    (fun acc q => rfl) _ _ (by simpa using hps)).2 q hq
  obtain ⟨hne, h⟩ := enumIf_ok this
  exact Bool.or_eq_true_iff.2 (checkTy_sigF h hne)

/-- A checked parameter or result type of the floats slice, as the proofs
have it (`Lower.slicePG`, with its pointers to volatile and the pointers
to functions over them), or a floating type. -/
theorem checkTy_sigP {es : Array EnumInfo} {loc : SrcPos} {w : String} {q : QualType}
    (h : (checkTy es loc w q true).rejections.isEmpty = true) :
    (Lower.slicePG es q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true := by
  unfold checkTy at h
  split at h
  · rename_i t ht; exact .inl (by rw [Lower.slicePG_eq, ht]; rfl)
  · split at h
    · simp [reject_ne] at h
    · simp only at h
      split at h
      · exact .inr ‹_›
      · simp [reject_ne] at h

theorem checkSigTy_okP {es : Array EnumInfo} {loc : SrcPos} {w : String} {q : QualType}
    (h : (checkSigTy es loc w q true).rejections.isEmpty = true) :
    (Lower.slicePG es q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true := by
  obtain ⟨-, h⟩ := enumIf_ok (by unfold checkSigTy at h; exact h)
  split at h
  · simp [reject_ne] at h
  · exact checkTy_sigP h

/-- The parameters of a checked function type, with or without its
result (`memRes`), as the slice has them (`checkTy_sigP`), none holding an enumerated type. -/
theorem checkFunType_paramsP {es : Array EnumInfo} {loc : SrcPos} {name : String} {f : FunType} {mr : Bool}
    (h : (checkFunType es loc name f true mr).rejections.isEmpty = true) :
    ∀ q ∈ f.params, ((Lower.slicePG es q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true) ∧
      Slice.CType.enumHeld q.ty = false := by
  unfold checkFunType at h
  simp only [rej_append, isEmpty_append] at h
  have hps := h.2
  rw [← List.foldl_toArray] at hps
  intro q hq
  have := (foldl_empty _ (fun q => (if Slice.CType.enumHeld q.ty then enumSigReject es loc s!"a parameter of '{name}'" q
      else checkTy es loc s!"a parameter of '{name}'" q true).rejections)
    (fun acc q => rfl) _ _ (by simpa using hps)).2 q hq
  exact ⟨checkTy_sigP (enumIf_ok this).2, (enumIf_ok this).1⟩

/-- A checked function type's parameters and result, as the slice has
them (`checkTy_sigP`). -/
theorem checkFunType_sigP {es : Array EnumInfo} {loc : SrcPos} {name : String} {f : FunType}
    (h : (checkFunType es loc name f true).rejections.isEmpty = true) :
    (∀ q ∈ f.params, ((Lower.slicePG es q).isSome = true ∨ (Slice.QualType.flt? q).isSome = true) ∧
        Slice.CType.enumHeld q.ty = false) ∧
      ((((Lower.slicePG es f.ret).isSome = true ∨ (Slice.QualType.flt? f.ret).isSome = true) ∧
        Slice.CType.enumHeld f.ret.ty = false) ∨ isVoidTy f.ret = true) := by
  unfold checkFunType at h
  simp only [rej_append, isEmpty_append] at h
  obtain ⟨hr, hps⟩ := h
  constructor
  · rw [← List.foldl_toArray] at hps
    intro q hq
    have := (foldl_empty _ (fun q => (if Slice.CType.enumHeld q.ty then enumSigReject es loc s!"a parameter of '{name}'" q
        else checkTy es loc s!"a parameter of '{name}'" q true).rejections)
      (fun acc q => rfl) _ _ (by simpa using hps)).2 q hq
    exact ⟨checkTy_sigP (enumIf_ok this).2, (enumIf_ok this).1⟩
  · split at hr
    · rename_i hv; exact .inr (by simpa using hv)
    · exact .inl ⟨checkTy_sigP (enumIf_ok hr).2, (enumIf_ok hr).1⟩

/-- **Every function the unit uses and does not define has a signature of
the slice** (`Typed.usedDeclsOk`), at `vol := true`. -/
theorem usedDeclsOk {p : Program} (h : InSlice p) : Typed.usedDeclsOk p true true = true := by
  simp only [Typed.usedDeclsOk, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  intro f hf
  by_cases hb : f.body.isSome = true
  · exact Or.inl (Or.inl hb)
  by_cases hu : (C.usedSyms p).contains f.symbol = true
  · right
    have hc := used_decl_checked (fl := true) h hf (List.contains_iff_mem.1 hu)
    rw [show retMemDefOk p f = false by simp [retMemDefOk, Bool.eq_false_iff.2 hb]] at hc
    unfold checkFunction at hc
    simp only [rej_append, isEmpty_append] at hc
    exact checkFunType_sliceSig hc.1.1.1.1.1.1
  · exact Or.inl (Or.inr (by simpa using hu))

/-! ### The unit -/

/-- **`Typed` from `WellTyped` and the slice, but for each definition's
facts**, at `vol := true` (`Typed.checkAt true p false true`): a
well-typed unit of the slice whose function definitions each have the
facts of `Typed.func` at `true` has `Typed`'s facts at `true`. -/
theorem typedAt_of_funcs {p : Program} (hw : Check.WellTyped Target.x86_64_linux p) (hs : InSlice p)
    (hf : ∀ f ∈ p.functions.toList, ∀ b, f.body = some b → Typed.func Target.x86_64_linux p f b true false true = true) :
    Typed.checkAt true p false true = true := by
  have hnd := fun_symbols_nodup hw
  unfold Typed.checkAt
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_false, Bool.and_true]
  refine ⟨⟨⟨⟨(filterMap_symbol_sublist _).nodup hnd, hnd⟩, ?_⟩, ?_⟩, usedDeclsOk hs⟩
  · intro g hg
    obtain ⟨hg, hc⟩ := List.mem_filter.1 hg
    obtain ⟨h1, h2⟩ := global_checked hs hg hc
    exact global_pos h1 h2
  · intro f hmem
    cases hb : f.body with
    | some b => exact hf f hmem b hb
    | none =>
      by_cases hu : (C.usedSyms p).contains f.symbol = true
      · have hu' := List.contains_iff_mem.1 hu
        rcases used_decl_prototyped (fl := true) hs hmem hu' hb with hp | ⟨hn, hv⟩
        · simp [hp]
        · simp [hn, hv]
      · have hu' : ¬ f.symbol ∈ C.usedSyms p := by simpa using hu
        simp [hu']

/-- `typedAt_of_funcs` at `vol := true` (`Typed.check`'s flag since
c-2c's first flip): `Typed`. -/
theorem typed_of_funcs {p : Program} (hw : Check.WellTyped Target.x86_64_linux p) (hs : InSlice p)
    (hf : ∀ f ∈ p.functions.toList, ∀ b, f.body = some b → Typed.func Target.x86_64_linux p f b true false true = true) :
    Typed p :=
  typedAt_of_funcs hw hs hf

end VerifiedCC.Proof.WellTyped
