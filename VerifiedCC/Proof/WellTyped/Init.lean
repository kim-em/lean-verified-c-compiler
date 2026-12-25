/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.WellTyped.VolAbove
import VerifiedCC.Proof.WellTyped.Expr

/-!
# `Typed` from `WellTyped`: initialisation steps

`Typed.initStep` of the steps of an object of the slice: the subobject a
step names (`C.subobject`) is the one the judgement types (`pathType`,
`subobject_pathType`), it has no volatile part (`subobject_good`: the
object's type has none, nor have the members of the slice's structures
and unions, at any depth, `deepAll_reach`), and the slice's checks give
the rest (`Slice.compInitStep`).

Owner: lane T (totality).
-/

namespace VerifiedCC.Proof.WellTyped

open LeanCFrontend LeanCFrontend.Ast LeanCFrontend.Check VerifiedCC.Frontend
open VerifiedCC.Frontend.Slice (Ty plainQuals isVoidTy checkExpr compExpr)
open VerifiedCC.Proof.Lower.SliceCheck (rej_append isEmpty_append reject_ne)

theorem hasVolatile_eq : ∀ q : QualType, C.hasVolatile q = Slice.QualType.volatileHeld q
  | ⟨.array e _, _, _⟩ => by
    simp only [C.hasVolatile, Slice.QualType.volatileHeld, Slice.CType.volatileElem]; rw [hasVolatile_eq e]
  | ⟨.void, _, _⟩ | ⟨.int _, _, _⟩ | ⟨.enum _, _, _⟩ | ⟨.float _, _, _⟩ | ⟨.complex _, _, _⟩
  | ⟨.pointer _, _, _⟩ | ⟨.function _, _, _⟩ | ⟨.composite _, _, _⟩ | ⟨.nullptr, _, _⟩
  | ⟨.atomic .., _, _⟩ => by simp [C.hasVolatile, Slice.QualType.volatileHeld, Slice.CType.volatileElem]

/-- A type with no volatile part whose structures and unions, and those
they hold at any depth, are of the slice (`compShallowOk`). -/
def Good (cs : Array Composite) (es : Array EnumInfo) (q : QualType) : Prop :=
  C.hasVolatile q = false ∧ ∀ c, Slice.CType.heldComp? q.ty = some c →
    ∀ c', Reach cs c c' → ∃ d, cs[c']? = some d ∧ Slice.compShallowOk cs es d = true

theorem Reach.trans {cs : Array Composite} {a b c : Nat} (h : Reach cs a b) (h' : Reach cs b c) : Reach cs a c := by
  induction h with
  | refl => exact h'
  | step e _ ih => exact .step e (ih h')

theorem heldComp_ty (q : QualType) : Slice.QualType.heldComp? q = Slice.CType.heldComp? q.ty := by
  cases q; rfl

/-- **A subobject of an object of a `Good` type is `Good`.** -/
theorem subobject_good {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} :
    ∀ (path : List SubobjectStep) (ty : QualType) {off : Nat} {sty : QualType}, Good cs es ty →
      C.subobject Target.x86_64_linux cs es ty path = some (off, sty) → Good cs es sty
  | [], ty, _, _, hg, h => by simp only [C.subobject, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hg
  | .element i :: rest, ⟨t, qs, w⟩, _, _, hg, h => by
    cases t
    case array q len =>
      cases len
      case fixed n =>
        simp only [C.subobject] at h
        split at h
        · split at h
          · rename_i sz o t' _ hsub
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            refine subobject_good rest q ?_ hsub
            obtain ⟨hv, hc⟩ := hg
            refine ⟨?_, fun c hc' => hc c (by
              obtain ⟨qt, qq, qw⟩ := q
              simpa [QualType.ty, Slice.CType.heldComp?, Slice.QualType.heldComp?] using hc')⟩
            simp only [C.hasVolatile, Bool.or_eq_false_iff] at hv; exact hv.2
          · cases h
        · cases h
      all_goals simp [C.subobject] at h
    all_goals simp [C.subobject] at h
  | .member c' i :: rest, ⟨t, qs, w⟩, _, _, hg, h => by
    cases t
    case composite c =>
      simp only [C.subobject] at h
      split at h
      · rename_i hcc
        subst hcc
        split at h
        · rename_i mb hmb
          split at h
          · obtain ⟨⟨o, t'⟩, hsub, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq] at he
            obtain ⟨-, rfl⟩ := he
            refine subobject_good rest mb.type ?_ hsub
            obtain ⟨d, hd, hok⟩ := hg.2 c' rfl c' (.refl _)
            have hmem : mb ∈ d.members.toList := by
              simp only [C.memberOf, hd] at hmb
              exact Array.mem_toList_iff.2 (Array.mem_of_getElem? hmb)
            simp only [Slice.compShallowOk, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at hok
            have hmo := hok.2 mb (Array.mem_toList_iff.1 hmem)
            simp only [Slice.memberOk, Bool.and_eq_true, Bool.not_eq_true'] at hmo
            refine ⟨by rw [hasVolatile_eq]; exact hmo.1.1.1.1.2, fun c'' hc'' c''' hr => ?_⟩
            have he : Edge cs c' c'' := ⟨d, hd, mb, hmem, by rw [heldComp_ty]; exact hc''⟩
            exact hg.2 c' rfl c''' (.step he hr)
          · cases h
        · cases h
      · cases h
    all_goals simp [C.subobject] at h

/-! ### The volatile checks of a zero step (`Typed.initStep`), of a `Good` object -/

/-- The structures and unions a `Good` type holds have members with no
volatile part (`NoVolM`). -/
theorem Good.noVolM {cs : Array Composite} {es : Array EnumInfo} {t : QualType} (h : Good cs es t) : NoVolM cs t := by
  intro c hc c' hr
  obtain ⟨d, hd, hok⟩ := h.2 c (by rw [← heldComp_ty]; exact hc) c' hr
  refine ⟨d, hd, fun m hm => ?_⟩
  simp only [Slice.compShallowOk, Bool.and_eq_true, Array.all_eq_true_iff_forall_mem] at hok
  have hmo := hok.2 m (Array.mem_toList_iff.1 hm)
  simp only [Slice.memberOk, Bool.and_eq_true, Bool.not_eq_true'] at hmo
  rw [hasVolatile_eq]; exact hmo.1.1.1.1.2

theorem volAbove_good {cs : Array Composite} {es : Array EnumInfo} {ty : QualType} (h : Good cs es ty)
    (path : List SubobjectStep) : C.volAbove cs ty path = false :=
  volAbove_noVolM path ty h.1 h.noVolM

/-- **The subobject a step names is the one the judgement types.** -/
theorem subobject_pathType {P : Program} :
    ∀ (path : List SubobjectStep) (ty : QualType) {off : Nat} {sty : QualType} {S : CType},
      C.subobject Target.x86_64_linux P.composites P.enums ty path = some (off, sty) →
      pathType P ty.ty path = some S → S = sty.ty
  | [], ty, _, _, _, h, h' => by
    simp only [C.subobject, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨-, rfl⟩ := h
    simp only [pathType, Option.some.injEq] at h'; exact h'.symm
  | .element i :: rest, ⟨t, qs, w⟩, _, _, _, h, h' => by
    cases t
    case array q len =>
      cases len
      case fixed n =>
        simp only [C.subobject] at h
        simp only [pathType, QualType.ty] at h'
        split at h
        · rename_i hi
          rw [ite_eq_left hi] at h'
          split at h
          · rename_i sz o t' _ hsub
            simp only [Option.some.injEq, Prod.mk.injEq] at h
            obtain ⟨-, rfl⟩ := h
            exact subobject_pathType rest q hsub h'
          · cases h
        · cases h
      all_goals simp [C.subobject] at h
    all_goals simp [C.subobject] at h
  | .member c' i :: rest, ⟨t, qs, w⟩, _, _, _, h, h' => by
    cases t
    case composite c =>
      simp only [C.subobject] at h
      simp only [pathType, QualType.ty, CType.nonAtomic] at h'
      split at h
      · rename_i hcc
        subst hcc
        rw [ite_eq_left rfl] at h'
        split at h
        · rename_i mb hmb
          split at h
          · obtain ⟨⟨o, t'⟩, hsub, he⟩ := Option.map_eq_some_iff.1 h
            simp only [Prod.mk.injEq] at he
            obtain ⟨-, rfl⟩ := he
            simp only [C.memberOf] at hmb
            unfold memberOf at h'
            cases hd : P.composites[c']? with
            | none => rw [hd] at hmb; cases hmb
            | some d =>
              rw [hd] at hmb h'
              simp only [hmb, Option.map_some] at h'
              split at h'
              · exact subobject_pathType rest mb.type hsub h'
              · cases h'
          · cases h
        · cases h
      · cases h
    all_goals simp [C.subobject] at h

variable {Γ : Env} {X : Typed.Ctx}

/-- **A floating object's only subobject is itself.** -/
theorem subobject_flt {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {cs : Array Composite} {ty sty : QualType} {k : FloatKind}
    {path : List SubobjectStep} {off : Nat} (hty : ty.ty = .float k)
    (h : C.subobject T cs es ty path = some (off, sty)) : off = 0 ∧ sty = ty := by
  cases path with
  | nil => simp only [C.subobject, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
  | cons s rest =>
    obtain ⟨t, qs, w⟩ := ty
    simp only [QualType.ty] at hty; subst hty
    cases s <;> simp [C.subobject] at h

/-- A pointer object has no subobject but itself. -/
theorem subobject_ptr {T : Target} {cs : Array Composite} {es : Array LeanCFrontend.Ast.EnumInfo} {ty sty : QualType} {p : QualType}
    {path : List SubobjectStep} {off : Nat} (hty : ty.ty = .pointer p)
    (h : C.subobject T cs es ty path = some (off, sty)) : off = 0 ∧ sty = ty := by
  cases path with
  | nil => simp only [C.subobject, Option.some.injEq, Prod.mk.injEq] at h; exact ⟨h.1.symm, h.2.symm⟩
  | cons s rest =>
    obtain ⟨t, qs, w⟩ := ty
    simp only [QualType.ty] at hty; subst hty
    cases s <;> simp [C.subobject] at h

theorem fits_of (hT : X.T = Target.x86_64_linux) {ty sty : QualType} {off : Nat}
    (h : Slice.initFits X.P.composites X.P.enums ty off sty = true) : Typed.fits X ty off sty = true := by
  unfold Typed.fits; rw [hT]; exact h

/-- `Slice.checkVaUses`'s check of an initialisation step: of its value. -/
def stepVa (cs : Array Composite) (en : Array EnumInfo) : InitStep → Slice.Result
  | .store _ v => Slice.checkVaFull cs en false v
  | _ => Slice.ok

/-- **`Typed.initStep` of a well-typed initialisation step of the slice**
of an object of a `Good` type of the slice, or of a pointer to volatile
or to a function of the invariant at `true` (`ScalV`). -/
theorem initStep_of (hS : Setting Γ X) (hT : X.T = Target.x86_64_linux) {loc loc' : SrcPos} {ty : QualType}
    (hg : Good X.P.composites X.P.enums ty)
    (hobj : ObjTy X.P.enums ty ∨ ScalV X.P.enums ty)
    {st : InitStep} (hw : InitStepWT Γ ty.ty st) (hc : (Slice.checkInitStep X.P.enums loc st true).rejections.isEmpty = true)
    (hm : (Slice.compInitStep X.P.composites X.P.enums X.P.functions loc' ty st true).rejections.isEmpty = true)
    (hva : (stepVa X.P.composites X.P.enums st).rejections.isEmpty = true)
    (hr : ∀ s ∈ C.stepListRefs [st], s ∈ C.usedSyms X.P) : Typed.initStep X ty st true false true = true := by
  have hnv : C.hasVolatile ty = false := hg.1
  simp only [Slice.compInitStep, hnv, Bool.false_eq_true, ↓reduceIte] at hm
  cases st with
  | store path v =>
    simp only [Slice.compInitStepNV, rej_append, isEmpty_append] at hm
    simp only [Slice.checkInitStep, rej_append, isEmpty_append] at hc
    obtain ⟨hm1, hm2⟩ := hm
    have hrow : Slice.rowsOnPath X.P.composites ty path.toList = false := by
      cases h : Slice.rowsOnPath X.P.composites ty path.toList
      · rfl
      · rw [h] at hm1; simp [reject_ne] at hm1
    rw [hrow] at hm1; simp only [Bool.false_eq_true, ↓reduceIte] at hm1
    cases hsub : C.subobject Target.x86_64_linux X.P.composites X.P.enums ty path.toList with
    | none => rw [hsub] at hm1; simp [reject_ne] at hm1
    | some os =>
      obtain ⟨off, sty⟩ := os
      rw [hsub] at hm1
      simp only at hm1
      have hcond := ite_ok hm1
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.true_and] at hcond
      have hcond : (((Slice.QualType.sliceV? X.P.enums sty).isSome = true ∨ (Slice.QualType.flt? sty).isSome = true) ∧
          ValTyV X.P.enums true sty) ∧ Typed.fits X ty off sty = true := by
        rcases hcond with ⟨h, hf⟩ | ⟨h1, h2⟩
        · refine ⟨?_, fits_of hT hf⟩
          rcases h with h | h
          · rcases sliceP_cases (by rw [Lower.slicePG_eq]; exact h) with h | hsc
            · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 h
              exact ⟨.inl (by simp [Lower.sliceV?_of_slice? hτ]), .inl (.inr (.inl h))⟩
            · obtain ⟨τ, hτ⟩ := hsc.sliceV
              exact ⟨.inl (by simp [hτ]), .inr ⟨rfl, hsc⟩⟩
          · exact ⟨.inr h, .inl (.inr (.inr h))⟩
        rcases hobj with hobj | hsc
        · rcases hobj with h | h | h
          · rw [Option.isNone_iff_eq_none.1 h1] at h; cases h
          · rw [Option.isNone_iff_eq_none.1 h2] at h; cases h
          · -- A floating object has no subobject but itself.
            obtain ⟨k, hk⟩ := Option.isSome_iff_exists.1 h
            obtain ⟨hoff, hsty⟩ := subobject_flt (flt_parts hk).2.1 hsub
            subst hoff hsty
            obtain ⟨n, hn, -⟩ := flt_objSize (cs := X.P.composites) (es := X.P.enums) h
            exact ⟨⟨.inr h, .inl (.inr (.inr h))⟩, fits_of hT (by simp [Slice.initFits, hn])⟩
        · -- A pointer object of `ScalV` has no subobject but itself.
          obtain ⟨p, hp⟩ := hsc.ptr
          obtain ⟨hoff, hsty⟩ := subobject_ptr hp hsub
          subst hoff hsty
          obtain ⟨τ, hτ⟩ := hsc.sliceV
          refine ⟨⟨.inl (by simp [hτ]), .inr ⟨rfl, hsc⟩⟩, ?_⟩
          unfold Typed.fits; rw [hT, hp]; simp [C.objSize, C.scalarSize]
      cases hw with
      | store hok hv =>
        unfold StoreOK at hok
        cases hpt : pathType Γ.prog ty.ty path.toList with
        | none => rw [hpt] at hok; exact hok.elim
        | some S =>
          rw [hpt] at hok
          obtain ⟨hcat, hte, -, -⟩ := hok
          rw [hS.prog] at hpt
          have hS' := subobject_pathType path.toList ty hsub hpt
          subst hS'
          obtain ⟨hve, hvv⟩ := (res_expr hS v hv ⟨⟨_, hc.2⟩, hm2, fun s h => hr s (by simp [C.stepListRefs, h]), ⟨false, hva⟩⟩).1 hcat
          have hpv := hcond.1.2
          rw [nonAtomic_valV hpv] at hte
          have hsm := hvv.same hpv hte
          have hsv : Typed.sameVal X.P.enums v.ty sty true = true := by
            simp only [Typed.sameVal, hsm.1, hsm.2.1, beq_self_eq_true, Bool.and_self]
          simp only [Typed.initStep, hT, hsub, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
          exact ⟨⟨⟨⟨hcond.1.1, hve⟩, hsv⟩, hcond.2⟩, by simp [C.inheritsVol, volAbove_good hg]⟩
  | zero path =>
    simp only [Slice.compInitStepNV] at hm
    have hrow : Slice.rowsOnPath X.P.composites ty path.toList = false := by
      cases h : Slice.rowsOnPath X.P.composites ty path.toList
      · rfl
      · rw [h] at hm; simp [reject_ne] at hm
    rw [hrow] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
    cases hsub : C.subobject Target.x86_64_linux X.P.composites X.P.enums ty path.toList with
    | none => rw [hsub] at hm; simp [reject_ne] at hm
    | some os =>
      obtain ⟨off, sty⟩ := os
      rw [hsub] at hm
      simp only at hm
      have hf := ite_ok hm
      have hgs := subobject_good path.toList ty hg hsub
      vo_simp [Typed.initStep, hT, hsub, Bool.and_eq_true, Bool.not_eq_true']
      exact ⟨⟨fits_of hT hf, hgs.1⟩, volAbove_good hg _⟩
  | string path units count =>
    simp only [Slice.compInitStepNV] at hm
    cases hsub : C.subobject Target.x86_64_linux X.P.composites X.P.enums ty path.toList with
    | none => rw [hsub] at hm; simp [reject_ne] at hm
    | some os =>
      obtain ⟨off, sty⟩ := os
      rw [hsub] at hm
      simp only at hm
      cases h : Slice.rowsOnPath X.P.composites ty path.toList
      · rw [h] at hm; simp only [Bool.false_eq_true, ↓reduceIte] at hm
        have hf := ite_ok hm
        simp only [Bool.and_eq_true] at hf
        vo_simp [Typed.initStep, hT, hsub, Bool.and_eq_true]
        exact ⟨fits_of hT hf.1, hf.2⟩
      · rw [h] at hm; simp [reject_ne] at hm

/-! ### Automatic volatile objects (the third volatile flip)

The steps of an automatic volatile object of the slice (`Slice.autoVolTy`):
the slice checks its `.store` steps at its type without its volatile
qualifiers (`Slice.QualType.unVol`, `Slice.compInitStep`), which keeps
the subobjects, their offsets and sizes (`subobject_unVol`,
`objSize_unVol`), and refuses its `.zero` and `.string` steps. -/

/-- `QualType.unVol` keeps the size. -/
theorem objSize_unVol {T : Target} {cs : Array Composite} {es : Array EnumInfo} :
    ∀ q : QualType, C.objSize T cs es (Slice.QualType.unVol q).ty = C.objSize T cs es q.ty
  | .mk (.array e n) _ _ => by
    have ih := objSize_unVol (T := T) (cs := cs) (es := es) e
    obtain ⟨et, eq, ew⟩ := e
    rcases hu : Slice.QualType.unVol (.mk et eq ew) with ⟨ut, uq, uw⟩
    rw [hu] at ih
    cases n <;> simp_all [Slice.QualType.unVol, QualType.ty, C.objSize, C.scalarSize]
  | .mk .void _ _ | .mk (.int _) _ _ | .mk (.enum _) _ _ | .mk (.float _) _ _ | .mk (.complex _) _ _
  | .mk (.pointer _) _ _ | .mk (.function _) _ _ | .mk (.composite _) _ _ | .mk .nullptr _ _
  | .mk (.atomic ..) _ _ => rfl

/-- Without its volatile qualifiers, a volatile object of the slice has
the same subobjects, at the same offsets, without theirs. -/
theorem subobject_unVol {T : Target} {cs : Array Composite} {es : Array EnumInfo} :
    ∀ (path : List SubobjectStep) (q : QualType), Slice.volObjTy q = true →
      C.subobject T cs es (Slice.QualType.unVol q) path =
        (C.subobject T cs es q path).map fun (o, t) => (o, Slice.QualType.unVol t)
  | [], q, _ => by simp [C.subobject]
  | s :: rest, .mk t qs w, h => by
    cases t
    case array e n =>
      cases n
      case fixed n =>
        cases s
        case element i =>
          simp only [Slice.volObjTy, Bool.and_eq_true] at h
          have ih := subobject_unVol (T := T) (cs := cs) (es := es) rest e h.2
          simp only [Slice.QualType.unVol, C.subobject, objSize_unVol, ih]
          split
          · cases C.objSize T cs es e.ty <;> cases C.subobject T cs es e rest <;> simp
          · simp
        case member c i => rfl
      all_goals (cases s <;> rfl)
    all_goals (cases s <;> first | rfl | simp_all [Slice.volObjTy])

/-- A subobject of a volatile object of the slice is one, with the same
innermost qualifiers. -/
theorem subobject_volObj {T : Target} {cs : Array Composite} {es : Array EnumInfo} :
    ∀ (path : List SubobjectStep) (q : QualType) {off : Nat} {sty : QualType}, Slice.volObjTy q = true →
      C.subobject T cs es q path = some (off, sty) →
        Slice.volObjTy sty = true ∧ Slice.leafQuals sty = Slice.leafQuals q
  | [], q, _, _, h, hs => by simp only [C.subobject, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨-, rfl⟩ := hs; exact ⟨h, rfl⟩
  | s :: rest, .mk t qs w, off, sty, h, hs => by
    cases t
    case array e n =>
      cases n
      case fixed n =>
        cases s
        case element i =>
          simp only [Slice.volObjTy, Bool.and_eq_true] at h
          simp only [C.subobject] at hs
          split at hs
          · split at hs
            · rename_i sz o t' _ hsub
              simp only [Option.some.injEq, Prod.mk.injEq] at hs
              obtain ⟨-, rfl⟩ := hs
              have := subobject_volObj rest e h.2 hsub
              exact ⟨this.1, by rw [this.2]; rfl⟩
            · cases hs
          · cases hs
        case member c i => cases hs
      all_goals (cases s <;> cases hs)
    all_goals (cases s <;> first | cases hs | simp_all [Slice.volObjTy])

/-- A volatile object of the slice (`Slice.volObjTy`) without its
volatile qualifiers (`Slice.QualType.unVol`) is an object type of the
first slice. -/
theorem object_unVol {es : Array LeanCFrontend.Ast.EnumInfo} : ∀ {q : QualType}, Slice.volObjTy q = true →
    ∃ tn, Slice.QualType.object? es (Slice.QualType.unVol q) = some tn
  | .mk (.array e (.fixed n)) qs w, h => by
    simp only [Slice.volObjTy, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hq, hn⟩, he⟩ := h
    obtain ⟨⟨t, m⟩, ih⟩ := object_unVol (es := es) he
    have hnf : ∀ k q' w', Slice.QualType.unVol e ≠ .mk (.float k) q' w' := by
      intro k q' w' heq
      obtain ⟨et, eq, ew⟩ := e
      cases et <;> simp [Slice.QualType.unVol] at heq <;> simp [Slice.volObjTy] at he
      all_goals (subst heq; simp [Slice.volObjTy] at he)
    refine ⟨(t, n * m), ?_⟩
    simp only [Slice.QualType.unVol]
    rw [Slice.QualType.object?.eq_3 es _ n _ w (fun _ _ h => hnf _ _ _ h) (fun _ _ h => hnf _ _ _ h), ih]
    simp only [Slice.sliceQualsAt, Bool.true_or, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at hq
    simp [Slice.sliceQuals, hq, hn]
  | .mk (.int k) qs w, h => by
    simp only [Slice.volObjTy, Bool.and_eq_true] at h
    obtain ⟨⟨hq, hk⟩, -⟩ := h
    simp only [Slice.sliceQualsAt, Bool.true_or, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
      Bool.not_eq_true'] at hq
    exact ⟨(.int k, 1), by simp [Slice.QualType.unVol, Slice.QualType.object?, Slice.QualType.slice?, Slice.sliceQuals,
      hq, Slice.CType.slice?, hk]⟩
  | .mk (.array _ .incomplete) _ _, h | .mk (.array _ (.variable _)) _ _, h
  | .mk (.array _ .unspecified) _ _, h
  | .mk .void _ _, h | .mk (.enum _) _ _, h | .mk (.float _) _ _, h | .mk (.complex _) _ _, h
  | .mk (.function _) _ _, h | .mk (.composite _) _ _, h | .mk .nullptr _ _, h
  | .mk (.pointer _) _ _, h | .mk (.atomic ..) _ _, h => by simp [Slice.volObjTy] at h

/-- **`Typed.initStep` of an initialisation step of an automatic volatile
object of the slice** (`Slice.autoVolTy`, the third volatile flip): the
slice admits only its `.store` steps, checked at the type without its
volatile qualifiers (`Slice.compInitStep`), and the step's subobject is
a volatile integer, stored at its own type. -/
theorem initStep_of_vol (hS : Setting Γ X) (hT : X.T = Target.x86_64_linux) {loc loc' : SrcPos} {ty : QualType}
    (hA : Slice.autoVolTy ty = true) (hnv : C.hasVolatile ty = true)
    {st : InitStep} (hw : InitStepWT Γ ty.ty st) (hc : (Slice.checkInitStep X.P.enums loc st true).rejections.isEmpty = true)
    (hm : (Slice.compInitStep X.P.composites X.P.enums X.P.functions loc' ty st true).rejections.isEmpty = true)
    (hva : (stepVa X.P.composites X.P.enums st).rejections.isEmpty = true)
    (hr : ∀ s ∈ C.stepListRefs [st], s ∈ C.usedSyms X.P) : Typed.initStep X ty st true false true = true := by
  have hvo : Slice.volObjTy ty = true := by simp only [Slice.autoVolTy, Bool.and_eq_true] at hA; exact hA.1.1
  have hleaf : (Slice.leafQuals ty).volatile = true := by simp only [Slice.autoVolTy, Bool.and_eq_true] at hA; exact hA.2
  simp only [Slice.compInitStep, hnv, ↓reduceIte] at hm
  cases st with
  | zero path => simp only [rej_append, isEmpty_append] at hm; exact absurd hm.1 (by simp [reject_ne])
  | string path units count => simp only [rej_append, isEmpty_append] at hm; exact absurd hm.1 (by simp [reject_ne])
  | store path v =>
    simp only [hA, ↓reduceIte] at hm
    simp only [Slice.compInitStepNV, rej_append, isEmpty_append] at hm
    simp only [Slice.checkInitStep, rej_append, isEmpty_append] at hc
    obtain ⟨hm1, hm2⟩ := hm
    cases hrow : Slice.rowsOnPath X.P.composites (Slice.QualType.unVol ty) path.toList
    case true => rw [hrow] at hm1; simp [reject_ne] at hm1
    rw [hrow] at hm1; simp only [Bool.false_eq_true, ↓reduceIte] at hm1
    rw [subobject_unVol _ _ hvo] at hm1
    cases hsub : C.subobject Target.x86_64_linux X.P.composites X.P.enums ty path.toList with
    | none => rw [hsub] at hm1; simp [reject_ne] at hm1
    | some os =>
      obtain ⟨off, sty⟩ := os
      rw [hsub] at hm1
      simp only [Option.map] at hm1
      have hcond := ite_ok hm1
      obtain ⟨u, hu⟩ := object_unVol (es := X.P.enums) hvo
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.true_and] at hcond
      obtain ⟨hsl, hf⟩ : _ ∧ _ := hcond.resolve_right fun h => by simp [hu] at h
      obtain ⟨hsv, hsl'⟩ := subobject_volObj path.toList ty hvo hsub
      obtain ⟨st', sq, sw⟩ := sty
      cases st' with
      | int k =>
        simp only [Slice.leafQuals] at hsl'
        have hsq : sq.volatile = true := by rw [hsl']; exact hleaf
        simp only [Slice.volObjTy, Bool.and_eq_true] at hsv
        obtain ⟨⟨hqa, hk⟩, hkb⟩ := hsv
        have hU : Slice.QualType.slice? X.P.enums (Slice.QualType.unVol (.mk (.int k) sq sw)) = some (.int k) := by
          simp only [Slice.sliceQualsAt, Bool.true_or, Bool.true_and, Bool.and_eq_true, beq_iff_eq,
            Bool.not_eq_true'] at hqa
          simp [Slice.QualType.unVol, Slice.QualType.slice?, Slice.sliceQuals, hqa, Slice.CType.slice?, hk]
        have hpv : ValTyV X.P.enums true (Slice.QualType.unVol (.mk (.int k) sq sw)) := .inl (.inr (.inl (by simp [hU])))
        have hsV : Slice.QualType.sliceV? X.P.enums (.mk (.int k) sq sw) =
            Slice.QualType.sliceV? X.P.enums (Slice.QualType.unVol (.mk (.int k) sq sw)) := by
          simp [Slice.QualType.unVol, Slice.QualType.sliceV?, Slice.sliceQualsAt, Slice.volOkTy]
        have hsF : Slice.QualType.flt? (.mk (.int k) sq sw) = Slice.QualType.flt? (Slice.QualType.unVol (.mk (.int k) sq sw)) := by
          simp [Slice.QualType.unVol, Slice.QualType.flt?]
        have hfits : Typed.fits X ty off (.mk (.int k) sq sw) = true := by
          unfold Typed.fits; rw [hT]
          unfold Slice.initFits at hf
          rw [objSize_unVol, objSize_unVol] at hf
          exact hf
        cases hw with
        | store hok hv =>
          unfold StoreOK at hok
          cases hpt : pathType Γ.prog ty.ty path.toList with
          | none => rw [hpt] at hok; exact hok.elim
          | some S =>
            rw [hpt] at hok
            obtain ⟨hcat, hte, -, -⟩ := hok
            rw [hS.prog] at hpt
            have hS' := subobject_pathType path.toList ty hsub hpt
            subst hS'
            obtain ⟨hve, hvv⟩ := (res_expr hS v hv ⟨⟨_, hc.2⟩, hm2, fun s h => hr s (by simp [C.stepListRefs, h]),
              ⟨false, hva⟩⟩).1 hcat
            have hsm := hvv.same hpv (by rw [hte]; rfl)
            have hsv : Typed.sameVal X.P.enums v.ty (.mk (.int k) sq sw) true = true := by
              simp only [Typed.sameVal, hsm.1, hsm.2.1, hsV, hsF, beq_self_eq_true, Bool.and_self]
            simp only [Typed.initStep, hT, hsub, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
            refine ⟨⟨⟨⟨.inl ?_, hve⟩, ?_⟩, hfits⟩, by simp [C.inheritsVol, QualType.quals, hsq]⟩
            · rw [Typed.atomView]; simp [hsV, hU, Lower.sliceV?_of_slice? hU]
            · simpa [Typed.atomView] using hsv
      | array e n =>
        exfalso
        rcases hsl with h | h <;>
          simp [Slice.QualType.unVol, Slice.QualType.sliceP?, Slice.volPtrTy, Slice.CType.isFnPtr, QualType.ty,
            Slice.QualType.slice?, Slice.CType.slice?, Slice.QualType.flt?] at h
      | _ => simp [Slice.volObjTy] at hsv
end VerifiedCC.Proof.WellTyped
