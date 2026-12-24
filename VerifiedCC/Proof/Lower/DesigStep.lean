/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Rel
import VerifiedCC.Proof.Lower.DesigState
import VerifiedCC.Proof.Lower.PathTypedStep

/-!
# The designation invariant's memory facts along every C step

The memory grows by blocks with no volatile bit along every C step
(`memGrow_step`), so D1 (`VolDeclOK`), the symbols' block types
(`GlobalTys`) and the scopes' and activations' blocks (`StateLocals`)
hold along it (`volDeclOK_step`, `globalTys_step`, `volSyms_step`, `stateLocals_step`).
`InvAt.step` (`SimEnv.lean`) builds `InvAt`'s fields `vdecl`,
`globalTys` and `locals` from them.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

/-- **The objects of the units' definitions have no volatile bit** (a
fact of the intake, `objsNoVol_of_lower`): the declared types of the
parameters and automatic objects of every definition (`TyNoVol`), so that allocating them adds no volatile bit
(`allocLocals_grow`, `bindParams_grow`), nor has any subobject of them
a `volatile` qualifier (`auto`); and their bodies have
`PathTyped`'s facts (`BodiesPT`, from `Admit.paths`), so that C's steps
keep `InvAt.paths` (`statePT_step`). -/
structure ObjsNoVol (ps : List Program) [Profiles ps] : Prop where
  objs : ∀ u sym d body, (srcL ps).funDefIn u sym = some (d, body) →
    ∀ v ∈ body.params.toList.map (·.var) ++ body.locals.toList, C.TyNoVol ((srcL ps).comps u) v.type
  paths : BodiesPT (srcL ps)
  /-- No subobject of a parameter or an automatic object is volatile
  (`Progress.AutoNoVol`, `autoNoVol_of_lower`), for the initialisation
  of an automatic object (`Progress.GoodCAt.init_notVol`). -/
  auto : ∀ P ∈ (srcL ps).units, Progress.AutoNoVol (srcL ps).target P

theorem ObjsNoVol.locals {ps : List Program} [Profiles ps] (h : ObjsNoVol ps) {a : C.Act} (ha : ActIn (srcL ps) a) :
    ∀ x lv, a.localVar x = some lv → C.TyNoVol ((srcL ps).comps a.unit) lv.type := by
  intro x lv hlv
  obtain ⟨sym, hd⟩ := ha
  exact h.objs _ _ _ _ hd lv (List.mem_of_find?_eq_some hlv)

theorem ObjsNoVol.params {ps : List Program} [Profiles ps] (h : ObjsNoVol ps) {u sym d body}
    (hd : (srcL ps).funDefIn u sym = some (d, body)) :
    ∀ p ∈ body.params.toList, C.TyNoVol ((srcL ps).comps u) p.var.type :=
  fun p hp => h.objs _ _ _ _ hd p.var (List.mem_append_left _ (List.mem_map_of_mem hp))

/-- **The objects of the units' definitions are free of volatile bits or
automatic volatile objects** (c-2a-iii-2d-2b, in place of `ObjsNoVol`; a
fact of the intake, `VolFree.objsVolOK_objs_of_lower` and
`VolFree.autoVolOK_of_lower`): the declared type of every parameter and
automatic object of every definition has no volatile bit (`TyNoVol`) or
is an automatic volatile object (`AutoVolTy`), so that allocating it adds
volatile bits only of that shape; their bodies have `PathTyped`'s facts
(`paths`); the units' definitions have `AutoVolOK` (`auto`); and a
definition's objects have distinct names (`names`, from the typing,
`Progress.func_facts`), so an activation's object by a name is the one
`C.Act.localVar` finds. -/
structure ObjsVolOK (ps : List Program) [Profiles ps] : Prop where
  objs : ∀ u sym d body, (srcL ps).funDefIn u sym = some (d, body) →
    ∀ v ∈ bodyVars body, C.TyNoVol ((srcL ps).comps u) v.type ∨ AutoVolTy v.type
  paths : BodiesPT (srcL ps)
  auto : ∀ P ∈ (srcL ps).units, AutoVolOK (srcL ps).target P
  names : ∀ u sym d body, (srcL ps).funDefIn u sym = some (d, body) → ((bodyVars body).map (·.name)).Nodup

/-- The objects of a typed unit's definitions have distinct names. -/
theorem bodyVars_nodup {fl vo : Bool} {L : C.Linked} (hU : Progress.UnitsAt fl vo L) {u sym d body}
    (hd : L.funDefIn u sym = some (d, body)) : ((bodyVars body).map (·.name)).Nodup := by
  obtain ⟨P, hP⟩ := Progress.funDefIn_unit hd
  have hPm : P ∈ L.units := List.mem_of_getElem? hP
  obtain ⟨hmem, hb⟩ := Progress.funDefIn_mem hP hd
  exact (Progress.func_facts (Progress.defFacts (hU.typed P hPm) (hU.scope P hPm) hmem hb).func).1

variable {ps : List Program} [Profiles ps] {E : C.EnvSpec} {log : List C.Event} {vo : Bool}

/-- A call in's arguments keep the memory invariant. -/
theorem inArgs_pres {L : C.Linked} {m m' : C.Mem} {u d body args vs dest} (h : C.InArgs L m u d body args m' vs dest) :
    CStep.Pres m m' := by
  cases h with
  | scalar _ h => exact CStep.ofAbiList_pres h
  | mem _ ha _ _ _ _ _ _ h => exact (CStep.ofAbi_pres ha).trans (CStep.ofAbiList_pres h)

/-- The memory invariant of a state's memory, from the progress invariant. -/
theorem minv_of_sinv {fl vo : Bool} {L : C.Linked} : ∀ {s : C.State} {m : C.Mem}, Progress.SInvAt fl vo L s → memOf s = some m → C.MInv m
  | .stmt .., _, h, hm | .expr .., _, h, hm | .ret .., _, h, hm => by cases hm; exact h.1.1
  | .wait .., _, h, hm => by cases hm; exact h.1
  | .emit _ s, _, h, hm => minv_of_sinv (s := s) h hm
  | .wrong, _, _, hm | .envWrong, _, _, hm | .halted, _, _, hm | .trapped, _, _, hm => by cases hm

/-- **A variadic entry's two areas** (`CallStep.internalVa`): allocating
the register save area and the overflow area, untyped, and installing a
layout in them grow the memory by blocks with no volatile bit. -/
theorem vaEntry_grow {m : C.Mem} {osz : Nat} {R O : C.BlockId} {lay : List C.VaSlot} (hw : C.MInv m)
    (hc : ∃ pl, C.Mem.Consistent ((m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16
      .untyped (.object true) .unit false).1 pl) :
    TyGrow m (((m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped (.object true)
        .unit false).1.vaInstall R O lay) ∧
      NVBack m (((m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped
        (.object true) .unit false).1.vaInstall R O lay) ∧
      LocalNoVol (((m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped
        (.object true) .unit false).1.vaInstall R O lay) (m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).2 ∧
      LocalNoVol (((m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped
        (.object true) .unit false).1.vaInstall R O lay)
        ((m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped (.object true) .unit
          false).2 := by
  obtain ⟨pl, hpl⟩ := hc
  have hn₁ : (m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.blocks (m.next + 1) = none := by
    simp only [alloc_blocks, Nat.succ_ne_self, ↓reduceIte]; exact hw.bounded _ (Nat.le_succ _)
  have hw₁ := (alloc_pres ⟨pl, consistent_alloc_back hn₁ hpl⟩ hw).1
  have hk := TyKeep.vaInstall R O lay
    ((m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped (.object true) .unit false).1
  have hb₂ := nvBack_alloc (m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1 (n := osz) (al := 16)
    (t := .untyped) (.object true) .unit false trivial
  exact ⟨(tyGrow_alloc hw _ _ _ _ _ _).trans ((tyGrow_alloc hw₁ _ _ _ _ _ _).trans hk.grow),
    (nvBack_alloc m (t := .untyped) _ _ _ trivial).trans (hb₂.trans hk.nvBack),
    ((localNoVol_alloc m (t := .untyped) _ _ _ trivial).back hb₂).back hk.nvBack,
    (localNoVol_alloc _ (t := .untyped) _ _ _ trivial).back hk.nvBack⟩

theorem localNoVolAt_append_pair {m : C.Mem} {bs : List C.BlockId} {R O : C.BlockId} (h : LocalNoVolAt m bs)
    (hR : LocalNoVol m R) (hO : LocalNoVol m O) : LocalNoVolAt m (bs ++ [R, O]) := fun b hb => by
  rcases List.mem_append.1 hb with hb | hb
  · exact h b hb
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl
    · exact hR
    · exact hO

/-- **Every step of the C semantics grows the memory by blocks with no
volatile bit** (`TyGrow`, `NVBack`, DesigMem.lean):
the other operations keep each block's declared type and size. -/
theorem memGrow_step (hV : ObjsNoVol ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt fl vo ps s) :
    ∀ m', memOf s' = some m' → ∃ m, memOf s = some m ∧ TyGrow m m' ∧ NVBack m m' := by
  have hw : ∀ m, memOf s = some m → C.MInv m := fun _ hm => minv_of_sinv hinv.sinv hm
  have kp : ∀ {m m'}, memOf s = some m → TyKeep m m' → ∃ m, memOf s = some m ∧ TyGrow m m' ∧ NVBack m m' :=
    fun hm hk => ⟨_, hm, hk.grow, hk.nvBack⟩
  intro m' hm'
  cases h with
  | nullEnd => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | block hal =>
    cases hm'; obtain ⟨h₁, h₂, -⟩ := allocLocals_grow hal (hV.locals hinv.acts.1) (hw _ rfl); exact ⟨_, rfl, h₁, h₂⟩
  | initZero _ _ _ hb => cases hm'; exact kp rfl (TyKeep.setBytes hb _ _)
  | initString _ _ _ _ _ _ _ hb => cases hm'; exact kp rfl (TyKeep.setBytes hb _ _)
  | initZeroBF _ _ hw' => cases hm'; exact kp rfl (TyKeep.bfWrite hw')
  | initBFV _ _ hw' => cases hm'; exact kp rfl (TyKeep.bfWrite hw')
  | initBFIndet _ _ _ hw' => cases hm'; exact kp rfl (TyKeep.bfWrite hw')
  | initZeroVol _ _ _ _ hb _ _ _ hr => cases hm'; exact kp rfl ((TyKeep.setBytes hb _ _).trans (TyKeep.reveal hr))
  | initAgg _ _ _ _ _ hb => cases hm'; exact kp rfl (TyKeep.setBytes hb _ _)
  | breakS => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | continueS => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | exprStep _ _ hr => cases hm'; exact kp rfl (TyKeep.red hr)
  | vol _ _ hv => cases hm'; exact kp rfl (TyKeep.volStep hv)
  | volRMW _ hpl hv =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl.plug he).1.not_volRMW hv).elim
    · exact ((sePre_pos hp hpl.plug).no_volRMW hv).elim
  | atomic _ hpl _ ha =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl.plug.choose_spec.1 he).1.not_atomicStep ha).elim
    · exact ((sePre_pos hp hpl.plug.choose_spec.1).no_atomic ha).elim
  | atomicVol _ hpl hv =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact ((Progress.plug_GR hpl.plug.choose_spec.1 he).1.not_atomicVolStep hv).elim
    · exact ((sePre_pos hp hpl.plug.choose_spec.1).no_atomicVol hv).elim
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ hb =>
      cases hm'; obtain ⟨h₁, h₂, -⟩ := bindParams_grow hb (hV.params hdef) (hw _ rfl); exact ⟨_, rfl, h₁, h₂⟩
    | internalVa _ _ _ _ _ _ _ hdef _ _ _ _ _ hb _ _ hc =>
      cases hm'
      obtain ⟨h₁, h₂, -, hw'⟩ := bindParams_grow hb (hV.params hdef) (hw _ rfl)
      obtain ⟨h₃, h₄, -, -⟩ := vaEntry_grow hw' hc
      exact ⟨_, rfl, h₁.trans h₃, h₂.trans h₄⟩
    | external _ _ _ _ _ _ _ _ _ _ _ ht _ hx hrs =>
      cases hm'
      exact kp rfl ((((TyKeep.toAbiList ht).trans (TyKeep.exposeClosure hx)).trans (TyKeep.revealShared hrs)).trans
        (TyKeep.of_blocks rfl))
    | placeRefused => cases hm'
    | externalMem hpl _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr | placeMemRefused hpl _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
      obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
      · exact absurd hr (by rw [C.retInMem_call_false (Progress.plug_GR hpl he).1.call_retNotComp]; decide)
      · exact absurd rfl (sePre_pos hp hpl).not_call
  | initV _ _ hi => cases hm'; exact kp rfl (TyKeep.initialise hi)
  | initNullptr _ _ _ hi => cases hm'; exact kp rfl (TyKeep.initialise hi)
  | initIndet _ _ _ hb => cases hm'; exact kp rfl (TyKeep.setBytes hb _ _)
  | initAggV _ _ _ _ _ hi => cases hm'; exact kp rfl (TyKeep.initAgg hi)
  -- vol := false: generalised by c-2a-iii-2d
  | initVol _ hv =>
    obtain ⟨_, hact, P, _, hP, _, _, _, hc, _⟩ := hinv.sinv
    rw [(hc.resolve_right (fun h => nomatch h.1)).init_notVol (hV.auto P (List.mem_of_getElem? hP)) hact hP] at hv; cases hv
  | retInternal => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | retOutMem _ _ _ _ _ _ hst hef hto hx hrs =>
    cases hm'
    exact kp rfl ((((((TyKeep.storeAgg hst).trans (TyKeep.exposeFrags hef)).trans (TyKeep.toAbi hto)).trans
      (TyKeep.freeAll _ _)).trans ((TyKeep.exposeClosure hx).trans (TyKeep.revealShared hrs))).trans (TyKeep.of_blocks rfl))
  | retOutMemMissing _ _ hx hrs =>
    cases hm'
    exact kp rfl ((((TyKeep.freeAll _ _).trans (TyKeep.exposeClosure hx)).trans (TyKeep.revealShared hrs)).trans
      (TyKeep.of_blocks rfl))
  | retOutMemRefused | retOutMemMissingRefused => cases hm'
  | retOut _ _ hr hx hrs =>
    cases hm'
    exact kp rfl (((((TyKeep.toAbiRet hr).trans (TyKeep.freeAll _ _)).trans (TyKeep.exposeClosure hx)).trans
      (TyKeep.revealShared hrs)).trans (TyKeep.of_blocks rfl))
  | retOutRefused => cases hm'
  | extRet _ hops hv _ =>
    cases hm'
    obtain ⟨h₁, h₂⟩ := envOps_grow hops (hw _ rfl)
    have hv := hv.ofAbiRet_of_outDest (hinv.sinv.2.2 _ (List.mem_cons_self ..)).1.outDest
    exact ⟨_, rfl, h₁.trans (TyKeep.ofAbiRet hv).grow, h₂.trans (TyKeep.ofAbiRet hv).nvBack⟩
  | callIn _ ht _ hops hv _ hb | callInVol _ ht _ hops hv _ hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    cases hm'
    obtain ⟨h₁, h₂⟩ := envOps_grow hops (hw _ rfl)
    have hk := TyKeep.inArgs hv
    obtain ⟨h₃, h₄, -⟩ := bindParams_grow hb (hV.params hdef)
      (inArgs_pres hv ((envOps_pres hops) (hw _ rfl)).1).1
    exact ⟨_, rfl, (h₁.trans hk.grow).trans h₃, (h₂.trans hk.nvBack).trans h₄⟩
  | envStep _ hops => cases hm'; obtain ⟨h₁, h₂⟩ := envOps_grow hops (hw _ rfl); exact ⟨_, rfl, h₁, h₂⟩
  | emitCons | emitNil => exact kp hm' (TyKeep.refl _)
  | gotoLeave => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | vlaFreeS =>
    obtain ⟨-, -, P, B, -, hg, -⟩ := hinv.sinv
    simp [Progress.GoodSAt, Frontend.Typed.stmt] at hg
  | vlaBoundV | vlaAllocV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim (fun h => h.elim) (fun h => nomatch h.1)
  | alloca _ hb _ hpl =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact (Progress.not_GR_alloca hb (Progress.plugRet_GR hpl he).1).elim
    · exact absurd rfl (plugRet_pos (fun h => sePre_pos hp h) hpl).not_builtinOp
  | gotoS _ _ _ hen | switchV _ hen | gotoInS _ _ _ hen =>
    cases hm'
    obtain ⟨h₁, h₂, -⟩ := enter_grow hen (hV.locals hinv.acts.1) (hw _ rfl)
    exact ⟨_, rfl, h₁, h₂⟩
  | stmtExprS _ _ hal =>
    cases hm'; obtain ⟨h₁, h₂, -⟩ := allocLocals_grow hal (hV.locals hinv.acts.1) (hw _ rfl); exact ⟨_, rfl, h₁, h₂⟩
  | stmtExprVal | stmtExprLoc | stmtExprVoid | gotoInLeave => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | asmEnter | asmS0 | asmRet | asmStep =>
    have hs := hinv.sinv
    first
      | (simp [Progress.SInvAt, Progress.GoodSAt, VerifiedCC.Frontend.Typed.stmt] at hs; done)
      | (simp [Progress.SInvAt, Progress.GoodCAt, Progress.RetMemAt] at hs; done)
      | (simp [Progress.SInvAt, Progress.MemOKAt, Progress.FrameOKAt] at hs; done)
  | _ => first | (cases hm'; done) | (cases hm'; exact kp rfl (TyKeep.refl _)) |
    (split at hm' <;> (cases hm'; exact kp rfl (TyKeep.refl _)))

/-- **D1 along every C step.** -/
theorem volDeclOK_step (hV : ObjsNoVol ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt fl vo ps s)
    (hd : ∀ m, memOf s = some m → VolDeclOK m) : ∀ m, memOf s' = some m → VolDeclOK m := fun _ hm' => by
  obtain ⟨m, hm, -, hk⟩ := memGrow_step hV h hinv _ hm'
  exact (hd m hm).back hk

/-- **The symbols' blocks' types along every C step.** -/
theorem globalTys_step (hV : ObjsNoVol ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt fl vo ps s)
    (hg : ∀ m, memOf s = some m → GlobalTys (srcL ps) m) : ∀ m, memOf s' = some m → GlobalTys (srcL ps) m := fun _ hm' => by
  obtain ⟨m, hm, hk, -⟩ := memGrow_step hV h hinv _ hm'
  exact (hg m hm).grow hk

/-- **`VolSyms` along every C step** (c-2a-ii settled item 30). -/
theorem volSyms_step (hV : ObjsNoVol ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt fl vo ps s)
    (hg : ∀ m, memOf s = some m → VolSyms (srcL ps) m) : ∀ m, memOf s' = some m → VolSyms (srcL ps) m := fun _ hm' => by
  obtain ⟨m, hm, -, hk⟩ := memGrow_step hV h hinv _ hm'
  exact (hg m hm).back hk

/-- **The activations' result objects along every C step**
(`ResDests`), under the Lower hypotheses `ObjsNoVol` and `InvAt` (a raw
C step can allocate a volatile local; `memGrow_step` uses them to
exclude it): the memory grows by blocks with no volatile bit
(`memGrow_step`, `ResDests.back`), the activations keep their result
objects, units and definitions, and the one a call in starts finds none
at the potential positions of its result pointer
(`resDestOK_startIn`). -/
theorem resDests_step (hV : ObjsNoVol ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt fl vo ps s) :
    ∀ m', memOf s' = some m' → ResDests (srcL ps) m' s' := by
  intro m' hm'
  obtain ⟨m, hm, -, hk⟩ := memGrow_step hV h hinv _ hm'
  have hs := (hinv.resDests m hm).back hk
  clear hk
  cases h with
  | block hal => exact ⟨hs.1.allocLocals hal, hs.2⟩
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ hb =>
      refine ⟨resDestOK_start.bindParams hb, fun f hf => ?_⟩
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hs.1
      · exact hs.2 f hf
    | internalVa _ _ _ _ _ _ _ hdef _ _ _ _ _ hb =>
      have ha := ResDestOK.bindParams hb (resDestOK_start (m := m'))
      refine ⟨ha, fun f hf => ?_⟩
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hs.1
      · exact hs.2 f hf
    | placeRefused | placeMemRefused => cases hm'
    | external | externalMem =>
      intro f hf
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hs.1
      · exact hs.2 f hf
  | retInternal => exact ⟨hs.2 _ (List.mem_cons_self ..), fun f hf => hs.2 f (List.mem_cons_of_mem _ hf)⟩
  | retOut => exact resDests_recordEv hs.2 _
  | vol => exact ⟨hs.1, resDests_recordEv hs.2 _⟩
  | volRMW => exact ⟨hs.1, resDests_recordEvs hs.2 _⟩
  | atomicVol => exact ⟨hs.1, resDests_recordEv hs.2 _⟩
  | initZeroVol | initVol => exact ⟨hs.1, resDests_recordEv hs.2 _⟩
  | extRet => exact ⟨hs _ (List.mem_cons_self ..), fun f hf => hs f (List.mem_cons_of_mem _ hf)⟩
  | callIn _ ht _ hops hv _ hb | callInVol _ ht _ hops hv _ hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    cases hm'
    have hw : C.MInv _ := minv_of_sinv hinv.sinv rfl
    obtain ⟨-, h₄, -⟩ := bindParams_grow hb (hV.params hdef) (inArgs_pres hv ((envOps_pres hops) hw).1).1
    exact ⟨(resDestOK_startIn hv h₄).bindParams hb, resDests_recordEv hs _⟩
  | @envStep f₀ args hist rt e c k a stk m ops m₁ =>
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hs (.pending f₀ args hist rt e c k a) List.mem_cons_self
    · exact hs f (List.mem_cons_of_mem _ hf)
  | gotoS _ _ _ hen => exact ⟨hs.1.enter hen, hs.2⟩
  | switchV _ hen => exact ⟨hs.1.enter hen, hs.2⟩
  | stmtExprS _ _ hal => exact ⟨hs.1.allocLocals hal, hs.2⟩
  | gotoInS _ _ _ hen => exact ⟨hs.1.enter hen, hs.2⟩
  | asmEnter | asmS0 =>
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hs.1
    · exact resDests_recordEv hs.2 _ f hf
  | asmRet => exact ⟨hs _ (List.mem_cons_self ..), resDests_recordEv (fun f hf => hs f (List.mem_cons_of_mem _ hf)) _⟩
  | @asmStep info ins hist rs ds k a stk m ops m₁ =>
    intro f hf
    simp only [List.mem_cons] at hf
    rcases hf with rfl | hf
    · exact hs (.asm info ins hist rs ds k a) List.mem_cons_self
    · exact hs f (List.mem_cons_of_mem _ hf)
  | retOutMem | retOutMemMissing => exact resDests_recordEv hs.2 _
  | _ => first | trivial | exact hs | (split <;> exact hs) | (simp [memOf] at hm'; done)

/-! ### The scopes and activations along every step (`StateLocals`) -/

/-- The blocks `StateLocals` lists of a state. -/
def stLocals : C.State → List C.BlockId
  | .stmt _ k _ stk _ | .ret _ k _ stk _ => k.scopes ++ contInits k ++ stkLocals stk
  | .expr _ c k _ stk _ => ecInits c ++ k.scopes ++ contInits k ++ stkLocals stk
  | .wait stk _ => stkLocals stk
  | .emit _ s => stLocals s
  | _ => []

/-- The activations of a state. -/
def stActs : C.State → List C.Act
  | .stmt _ _ a stk _ | .ret _ _ a stk _ | .expr _ _ _ a stk _ => a :: stk.map frameAct
  | .wait stk _ => stk.map frameAct
  | .emit _ s => stActs s
  | _ => []

/-- A block `StateLocals` covers: listed, or named by an activation. -/
def Known (s : C.State) (b : C.BlockId) : Prop := b ∈ stLocals s ∨ ∃ a ∈ stActs s, ∃ x, a.locals x = some b

set_option linter.unusedSimpArgs false in
theorem stateLocals_iff : ∀ {s : C.State},
    StateLocals s ↔ ∀ m, memOf s = some m → ∀ b, Known s b → LocalNoVol m b
  | .stmt .. | .ret .. | .expr .. | .wait .. => by
    simp only [StateLocals, memOf, Known, stLocals, stActs, LocalNoVolAt, ActNoVol, Option.some.injEq, forall_eq',
      List.mem_cons, List.mem_map, forall_eq_or_imp, forall_exists_index, and_imp]
    constructor
    · rintro ⟨h₁, h₂⟩ b (hb | ⟨a, ha, x, hx⟩)
      · exact h₁ b hb
      · first
          | (rcases ha with rfl | ⟨f, hf, rfl⟩
             · exact h₂.1 x b hx
             · exact h₂.2 f hf x b hx)
          | (obtain ⟨f, hf, rfl⟩ := ha; exact h₂ f hf x b hx)
    · intro h
      first
        | exact ⟨fun b hb => h b (.inl hb), fun x b hx => h b (.inr ⟨_, .inl rfl, x, hx⟩),
            fun f hf x b hx => h b (.inr ⟨_, .inr ⟨f, hf, rfl⟩, x, hx⟩)⟩
        | exact ⟨fun b hb => h b (.inl hb), fun f hf x b hx => h b (.inr ⟨_, ⟨f, hf, rfl⟩, x, hx⟩)⟩
  | .emit _ s => by simpa [StateLocals, memOf, Known, stLocals, stActs] using stateLocals_iff (s := s)
  | .wrong | .envWrong | .halted | .trapped | .refused => by simp [StateLocals, memOf]

/-- A step's blocks are covered: each listed block of `s'`, and each
block an activation of `s'` names, is listed in `s`, named by an
activation of `s`, or one of the blocks `new` with no volatile bit. -/
theorem known_of {s s' : C.State} {m' : C.Mem} {new : List C.BlockId} (hn : LocalNoVolAt m' new)
    (h1 : ∀ b ∈ stLocals s', b ∈ stLocals s ∨ b ∈ new ∨ ∃ a ∈ stActs s, ∃ x, a.locals x = some b)
    (h2 : ∀ a ∈ stActs s', ∀ x b, a.locals x = some b →
      (∃ a ∈ stActs s, ∃ y, a.locals y = some b) ∨ b ∈ new ∨ b ∈ stLocals s) :
    ∀ b, Known s' b → Known s b ∨ LocalNoVol m' b := by
  rintro b (hb | ⟨a, ha, x, hx⟩)
  · rcases h1 b hb with h | h | h
    · exact .inl (.inl h)
    · exact .inr (hn b h)
    · exact .inl (.inr h)
  · rcases h2 a ha x b hx with h | h | h
    · exact .inl (.inr h)
    · exact .inr (hn b h)
    · exact .inl (.inl h)

/-- The new top activation `a'` extends `a` (of `s`), and the others are
`s`'s. -/
theorem acts_ext {s s' : C.State} {a a' : C.Act} {rest : List C.Act} {new : List C.BlockId}
    (hs' : stActs s' = a' :: rest) (ha : a ∈ stActs s) (hr : ∀ a ∈ rest, a ∈ stActs s)
    (hl : ∀ x b, a'.locals x = some b → a.locals x = some b ∨ b ∈ new ∨ b ∈ stLocals s) :
    ∀ a₀ ∈ stActs s', ∀ x b, a₀.locals x = some b →
      (∃ a ∈ stActs s, ∃ y, a.locals y = some b) ∨ b ∈ new ∨ b ∈ stLocals s := by
  rw [hs']
  intro a₀ ha₀ x b hx
  rcases List.mem_cons.1 ha₀ with rfl | ha₀
  · rcases hl x b hx with h | h
    · exact .inl ⟨a, ha, x, h⟩
    · exact .inr h
  · exact .inl ⟨a₀, hr a₀ ha₀, x, hx⟩

/-- The activations of `s'` are `s`'s. -/
theorem acts_sub {s s' : C.State} {new : List C.BlockId} (h : ∀ a ∈ stActs s', a ∈ stActs s) :
    ∀ a₀ ∈ stActs s', ∀ x b, a₀.locals x = some b →
      (∃ a ∈ stActs s, ∃ y, a.locals y = some b) ∨ b ∈ new ∨ b ∈ stLocals s :=
  fun a ha x _ hx => .inl ⟨a, h a ha, x, hx⟩

/-- **The scopes and activations' blocks have no volatile bit along
every C step** (settled item 14): the memory gains no volatile bit
outside the blocks it had (`memGrow_step`, `NVBack`), and every block a
step adds to the scopes, the objects being initialised or an
activation is listed or named before it, or is one the step allocates
with no volatile bit (`allocLocals_grow`, `bindParams_grow`,
`enter_grow`). -/
theorem stateLocals_step (hV : ObjsNoVol ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt fl vo ps s)
    (hl : StateLocals s) : StateLocals s' := by
  set_option linter.unusedSimpArgs false in
  refine stateLocals_iff.2 fun m' hm' => ?_
  obtain ⟨m, hm, -, hk⟩ := memGrow_step hV h hinv _ hm'
  have hw : C.MInv m := minv_of_sinv hinv.sinv hm
  have key : ∀ b, Known s b → LocalNoVol m' b := fun b hb => (stateLocals_iff.1 hl m hm b hb).back hk
  suffices hb : ∀ b, Known s' b → Known s b ∨ LocalNoVol m' b from fun b h' => (hb b h').elim (key b) id
  cases h with
  | block hal | stmtExprS _ _ hal =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    obtain ⟨-, -, hn, -⟩ := allocLocals_grow hal (hV.locals hinv.acts.1) hw
    refine known_of hn (fun b hb => ?_) (acts_ext rfl (List.mem_cons_self ..) (fun _ h => List.mem_cons_of_mem _ h)
      fun x b h => (allocLocals_locals hal x b h).imp_right .inl)
    simp only [stLocals, contInits, C.Cont.scopes, List.mem_append] at hb ⊢
    grind
  | breakS hb' | continueS hb' =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    first
      | (have h₁ := breakOut_scopes hb'; have h₂ := breakOut_inits hb')
      | (have h₁ := continueAt_scopes hb'; have h₂ := continueAt_inits hb')
    refine known_of (new := []) (fun _ h => by cases h) (fun b hb => .inl ?_) (acts_sub fun a h => h)
    simp only [stLocals, List.mem_append] at hb ⊢
    rw [h₁]; grind
  | gotoLeave _ hkp _ =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    have h₁ := goto_kept hkp
    have h₂ := congrArg (fun p => contInits p.1) hkp
    simp only [keptPart_inits, base_inits] at h₂
    refine known_of (new := []) (fun _ h => by cases h) (fun b hb => .inl ?_) (acts_sub fun a h => h)
    simp only [stLocals, List.mem_append, ← h₂, List.not_mem_nil, false_or, or_false] at hb ⊢
    grind
  | gotoInLeave hf hkp _ =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    have h₁ := gotoIn_kept hf hkp
    have h₂ := seekIn_inits hf
    have h₃ := congrArg (fun p => contInits p.1) hkp
    simp only [keptPart_inits] at h₃
    refine known_of (new := []) (fun _ h => by cases h) (fun b hb => .inl ?_) (acts_sub fun a h => h)
    simp only [stLocals, List.mem_append, ← h₃] at hb ⊢
    grind
  | @gotoS l k a stk m fs t k₁ rest a' m' k' _ hkp _ hen =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    have hK := goto_kept hkp
    have h₂ := congrArg (fun p => contInits p.1) hkp
    simp only [keptPart_inits, base_inits] at h₂
    have hI : ∀ b ∈ contInits k₁, b ∈ contInits k := fun b hb => by rw [← h₂] at hb; cases hb
    obtain ⟨-, -, new, hsc, hn⟩ := enter_grow hen (hV.locals hinv.acts.1) hw
    obtain ⟨hi, -, hl⟩ := enter_locals hen
    refine known_of hn (fun b hb => ?_) (acts_ext rfl (List.mem_cons_self ..) (fun _ h => List.mem_cons_of_mem _ h)
      fun x b h => ?_)
    · simp only [stLocals, List.mem_append, hsc, hi, ecInits, List.not_mem_nil, false_or] at hb ⊢
      rcases hb with (hb | hb) | hb
      · rcases hb with hb | hb
        · exact .inr (.inl hb)
        · exact .inl (by have := hK b hb; grind)
      · exact .inl (by have := hI b hb; grind)
      · exact .inl (by grind)
    · rcases hl x b h with h | h
      · exact .inl h
      · rw [hsc] at h
        rcases List.mem_append.1 h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (by have := hK b h; simp only [stLocals, List.mem_append]; grind))
  | @gotoInS l k a stk m fs t f k₁ rest a' m' k' hf hkp _ hen =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    have hK := gotoIn_kept hf hkp
    have h₃ := congrArg (fun p => contInits p.1) hkp
    simp only [keptPart_inits] at h₃
    have hI : ∀ b ∈ contInits k₁, b ∈ contInits k := fun b hb => seekIn_inits hf b (by rw [h₃]; exact hb)
    obtain ⟨-, -, new, hsc, hn⟩ := enter_grow hen (hV.locals hinv.acts.1) hw
    obtain ⟨hi, -, hl⟩ := enter_locals hen
    refine known_of hn (fun b hb => ?_) (acts_ext rfl (List.mem_cons_self ..) (fun _ h => List.mem_cons_of_mem _ h)
      fun x b h => ?_)
    · simp only [stLocals, List.mem_append, hsc, hi, ecInits, List.not_mem_nil, false_or] at hb ⊢
      rcases hb with (hb | hb) | hb
      · rcases hb with hb | hb
        · exact .inr (.inl hb)
        · exact .inl (by have := hK b hb; grind)
      · exact .inl (by have := hI b hb; grind)
      · exact .inl (by grind)
    · rcases hl x b h with h | h
      · exact .inl h
      · rw [hsc] at h
        rcases List.mem_append.1 h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (by have := hK b h; simp only [stLocals, List.mem_append]; grind))
  | @switchV n fp body k a stk m fs t a' m' k' _ hen =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    have hK : ∀ b ∈ (C.Cont.endSwitch k).scopes, b ∈ k.scopes := fun b hb => hb
    have hI : ∀ b ∈ contInits (C.Cont.endSwitch k), b ∈ contInits k := fun b hb => hb
    obtain ⟨-, -, new, hsc, hn⟩ := enter_grow hen (hV.locals hinv.acts.1) hw
    obtain ⟨hi, -, hl⟩ := enter_locals hen
    refine known_of hn (fun b hb => ?_) (acts_ext rfl (List.mem_cons_self ..) (fun _ h => List.mem_cons_of_mem _ h)
      fun x b h => ?_)
    · simp only [stLocals, List.mem_append, hsc, hi, ecInits, List.not_mem_nil, false_or] at hb ⊢
      rcases hb with (hb | hb) | hb
      · rcases hb with hb | hb
        · exact .inr (.inl hb)
        · exact .inl (by have := hK b hb; grind)
      · exact .inl (by have := hI b hb; grind)
      · exact .inl (by grind)
    · rcases hl x b h with h | h
      · exact .inl h
      · rw [hsc] at h
        rcases List.mem_append.1 h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (by have := hK b h; simp only [stLocals, List.mem_append]; grind))
  | vlaExitS hbs _ =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    refine known_of (new := []) (fun _ h => by cases h) (fun b hb => ?_) (acts_sub fun a h => h)
    simp only [stLocals, contInits, C.Cont.scopes, List.mem_append] at hb
    rcases hb with ((hb | hb) | hb) | hb
    · obtain ⟨x, -, hx⟩ := CStep.mapM_some_mem hbs b hb
      exact .inr (.inr ⟨_, List.mem_cons_self .., x, hx⟩)
    all_goals exact .inl (by simp only [stLocals, List.mem_append]; grind)
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ hb =>
      simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
      obtain ⟨-, -, hn, -⟩ := bindParams_grow hb (hV.params hdef) hw
      refine known_of hn (fun b hb' => ?_) (fun a₀ ha₀ x b hx => ?_)
      · simp only [stLocals, contInits, C.Cont.scopes, stkLocals, List.flatMap_cons, frameLocals,
          List.mem_append, List.append_nil] at hb' ⊢
        grind
      · simp only [stActs, List.map_cons, frameAct, List.mem_cons] at ha₀
        rcases ha₀ with rfl | ha₀
        · rcases bindParams_locals hb x b hx with h | h
          · simp [C.Act.start] at h
          · exact .inr (.inl h)
        · exact .inl ⟨a₀, by simpa [stActs] using ha₀, x, hx⟩
    | internalVa _ _ _ _ _ _ _ hdef _ _ _ _ _ hb _ _ hc =>
      simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
      obtain ⟨-, -, hn, hw'⟩ := bindParams_grow hb (hV.params hdef) hw
      obtain ⟨-, hk', hR, hO⟩ := vaEntry_grow hw' hc
      refine known_of (localNoVolAt_append_pair (hn.back hk') hR hO) (fun b hb' => ?_) (fun a₀ ha₀ x b hx => ?_)
      · simp only [stLocals, contInits, C.Cont.scopes, stkLocals, List.flatMap_cons, frameLocals,
          List.mem_append, List.append_nil] at hb' ⊢
        grind
      · simp only [stActs, List.map_cons, frameAct, List.mem_cons] at ha₀
        rcases ha₀ with rfl | ha₀
        · rcases bindParams_locals hb x b hx with h | h
          · simp [C.Act.start] at h
          · exact .inr (.inl (List.mem_append_left _ h))
        · exact .inl ⟨a₀, by simpa [stActs] using ha₀, x, hx⟩
    | external =>
      simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
      refine known_of (new := []) (fun _ h => by cases h) (fun b hb => .inl ?_) (acts_sub fun a h => ?_)
      · simp only [stLocals, stkLocals, List.flatMap_cons, frameLocals, List.mem_append] at hb ⊢
        grind
      · simp only [stActs, List.map_cons, frameAct, List.mem_cons] at h ⊢
        grind
    | placeRefused => simp [memOf] at hm'
    | externalMem hpl _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr | placeMemRefused hpl _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
      obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
      · exact absurd hr (by rw [C.retInMem_call_false (Progress.plug_GR hpl he).1.call_retNotComp]; decide)
      · exact absurd rfl (sePre_pos hp hpl).not_call
  | callIn _ ht _ hops hv _ hb | callInVol _ ht _ hops hv _ hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    obtain ⟨-, -, hn, -⟩ := bindParams_grow hb (hV.params hdef) (inArgs_pres hv ((envOps_pres hops) hw).1).1
    refine known_of hn (fun b hb' => ?_) (fun a₀ ha₀ x b hx => ?_)
    · simp only [stLocals, contInits, C.Cont.scopes, recordEv_stkLocals, List.mem_append, List.append_nil] at hb' ⊢
      grind
    · simp only [stActs, recordEv_acts, List.mem_cons] at ha₀
      rcases ha₀ with rfl | ha₀
      · rcases bindParams_locals hb x b hx with h | h
        · simp [C.Act.startIn, C.Act.start] at h
        · exact .inr (.inl h)
      · exact .inl ⟨a₀, by simpa [stActs] using ha₀, x, hx⟩
  | retInternal =>
    refine known_of (new := []) (fun _ h => by cases h) (fun b hb => .inl ?_) (acts_sub fun a h => ?_)
    · simp only [stLocals, stkLocals, List.flatMap_cons, frameLocals, List.mem_append] at hb ⊢
      grind
    · simp only [stActs, List.map_cons, frameAct, List.mem_cons] at h ⊢
      first | exact .inr h | exact h
  | extRet =>
    refine known_of (new := []) (fun _ h => by cases h) (fun b hb => .inl ?_)
      (acts_ext rfl (List.mem_cons_self ..) (fun _ h => List.mem_cons_of_mem _ h) (fun x b hx => .inl hx))
    simp only [stLocals, stkLocals, List.flatMap_cons, frameLocals, List.mem_append] at hb ⊢
    grind
  | vlaBoundV | vlaAllocV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim (fun h => h.elim) (fun h => nomatch h.1)
  | alloca _ hb _ hpl =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact (Progress.not_GR_alloca hb (Progress.plugRet_GR hpl he).1).elim
    · exact absurd rfl (plugRet_pos (fun h => sePre_pos hp h) hpl).not_builtinOp
  | asmEnter | asmS0 | asmRet | asmStep =>
    have hs := hinv.sinv
    first
      | (simp [Progress.SInvAt, Progress.GoodSAt, VerifiedCC.Frontend.Typed.stmt] at hs; done)
      | (simp [Progress.SInvAt, Progress.GoodCAt, Progress.RetMemAt] at hs; done)
      | (simp [Progress.SInvAt, Progress.MemOKAt, Progress.FrameOKAt] at hs; done)
  | _ =>
    first
      | (simp [memOf] at hm'; done)
      | (intro b hb; left
         simp only [Known, stLocals, stActs, contInits, ecInits, C.Cont.scopes, recordEv_stkLocals, recordEv_acts,
           recordEvs_stkLocals, recordEvs_acts, List.mem_append, List.mem_cons] at hb ⊢
         try simp only [stkLocals, List.flatMap_cons, frameLocals, frameAct, List.map_cons, List.mem_append,
           List.mem_cons] at hb ⊢
         grind)
      | (intro b hb; left
         split at hb <;>
         simp only [Known, stLocals, stActs, contInits, ecInits, C.Cont.scopes, List.mem_append, List.mem_cons] at hb ⊢ <;>
         grind)


/-! ### The activations' blocks' declared types along every step (`StateLocalTys`) -/

set_option linter.unusedSimpArgs false in
theorem stateLocalTys_iff {L : C.Linked} : ∀ {s : C.State},
    StateLocalTys L s ↔ ∀ m, memOf s = some m → ∀ a ∈ stActs s, LocalTys L m a
  | .stmt .. | .ret .. | .expr .. | .wait .. => by
    simp only [StateLocalTys, memOf, stActs, Option.some.injEq, forall_eq', List.mem_cons, List.mem_map,
      forall_eq_or_imp, forall_exists_index, and_imp]
    constructor
    · first
        | (rintro ⟨h₁, h₂⟩; exact ⟨h₁, fun a f hf ha => ha ▸ h₂ f hf⟩)
        | (intro h a f hf ha; exact ha ▸ h f hf)
    · first
        | (rintro ⟨h₁, h₂⟩; exact ⟨h₁, fun f hf => h₂ _ f hf rfl⟩)
        | (intro h f hf; exact h _ f hf rfl)
  | .emit _ s => by simpa [StateLocalTys, memOf, stActs] using stateLocalTys_iff (s := s)
  | .wrong | .envWrong | .halted | .trapped | .refused => by simp [StateLocalTys, memOf]

/-- An activation that binds no more than `a` did, or binds fresh
writable blocks of its objects' declared types (`allocLocals_tys`,
`bindParams_tys`, `enter_tys`), keeps `LocalTys`. -/
theorem LocalTys.of_new {L : C.Linked} {m : C.Mem} {a a' : C.Act} (h : LocalTys L m a) (hb : a'.body = a.body)
    (hu : a'.unit = a.unit) (hl : ∀ x b, a'.locals x = some b → a.locals x = some b ∨ ∃ blk, m.blocks b = some blk ∧
      blk.isWritable = true ∧ ∃ v ∈ bodyVars a.body, v.name = x ∧ blk.ty = L.declTy a.unit v.type) :
    LocalTys L m a' := by
  intro x b hx
  rw [hb, hu]
  rcases hl x b hx with h' | h'
  · exact h x b h'
  · exact h'

/-- The starting activation of a definition names no block. -/
theorem localTys_start {L : C.Linked} {m : C.Mem} {u d body} : LocalTys L m (C.Act.start u d body) := by
  intro x b hx; simp [C.Act.start] at hx

theorem localTys_startIn {L : C.Linked} {m : C.Mem} {u d body p} : LocalTys L m (C.Act.startIn u d body p) := by
  intro x b hx; simp [C.Act.startIn, C.Act.start] at hx

theorem params_bodyVars (body : FunctionBody) : ∀ p ∈ body.params.toList, p.var ∈ bodyVars body :=
  fun _ hp => List.mem_append_left _ (List.mem_map_of_mem hp)

/-- **The activations' blocks keep their declared types along every C
step**: the memory keeps each block's declared type, size and kind
(`memGrow_step`, `TyGrow`), and every block a step binds is a fresh one
of the declared type of the object it binds (`allocLocals_tys`,
`bindParams_tys`, `enter_tys`). -/
theorem localTys_step (hV : ObjsNoVol ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl : Bool} (hinv : InvAt fl vo ps s) :
    StateLocalTys (srcL ps) s' := by
  set_option linter.unusedSimpArgs false in
  refine stateLocalTys_iff.2 fun m' hm' => ?_
  obtain ⟨m, hm, hg, -⟩ := memGrow_step hV h hinv _ hm'
  have hw : C.MInv m := minv_of_sinv hinv.sinv hm
  have key : ∀ a ∈ stActs s, LocalTys (srcL ps) m a := stateLocalTys_iff.1 hinv.localTys m hm
  have keyG : ∀ a ∈ stActs s, LocalTys (srcL ps) m' a := fun a ha => (key a ha).grow hg
  suffices hb : ∀ a' ∈ stActs s', a' ∈ stActs s ∨ LocalTys (srcL ps) m' a' from
    fun a' ha' => (hb a' ha').elim (keyG a') id
  cases h with
  | block hal | stmtExprS _ _ hal =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    obtain ⟨-, -, hb₁, hu₁, hl₁⟩ := allocLocals_tys hal hw
    intro a' ha'
    simp only [stActs, List.mem_cons] at ha' ⊢
    rcases ha' with rfl | ha'
    · exact .inr ((keyG _ (List.mem_cons_self ..)).of_new hb₁ hu₁ hl₁)
    · exact .inl (.inr ha')
  | @gotoS l k a stk m fs t k₁ rest a' m' k' _ hkp _ hen =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    obtain ⟨-, hb₁, hu₁, hl₁⟩ := enter_tys hen hw
    intro a₀ ha₀
    simp only [stActs, List.mem_cons] at ha₀ ⊢
    rcases ha₀ with rfl | ha₀
    · exact .inr ((keyG _ (List.mem_cons_self ..)).of_new hb₁ hu₁ hl₁)
    · exact .inl (.inr ha₀)
  | @gotoInS l k a stk m fs t f k₁ rest a' m' k' hf hkp _ hen =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    obtain ⟨-, hb₁, hu₁, hl₁⟩ := enter_tys hen hw
    intro a₀ ha₀
    simp only [stActs, List.mem_cons] at ha₀ ⊢
    rcases ha₀ with rfl | ha₀
    · exact .inr ((keyG _ (List.mem_cons_self ..)).of_new hb₁ hu₁ hl₁)
    · exact .inl (.inr ha₀)
  | @switchV n fp body k a stk m fs t a' m' k' _ hen =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    obtain ⟨-, hb₁, hu₁, hl₁⟩ := enter_tys hen hw
    intro a₀ ha₀
    simp only [stActs, List.mem_cons] at ha₀ ⊢
    rcases ha₀ with rfl | ha₀
    · exact .inr ((keyG _ (List.mem_cons_self ..)).of_new hb₁ hu₁ hl₁)
    · exact .inl (.inr ha₀)
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ hb =>
      simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
      obtain ⟨-, -, hb₁, hu₁, hl₁⟩ := bindParams_tys hb (params_bodyVars _) hw
      intro a₀ ha₀
      simp only [stActs, List.map_cons, frameAct, List.mem_cons] at ha₀ ⊢
      rcases ha₀ with rfl | rfl | ha₀
      · exact .inr (localTys_start.of_new hb₁ hu₁ hl₁)
      · exact .inl (.inl rfl)
      · exact .inl (.inr ha₀)
    | internalVa _ _ _ _ _ _ _ hdef _ _ _ _ _ hb _ _ hc =>
      simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
      obtain ⟨hw', -, hb₁, hu₁, hl₁⟩ := bindParams_tys hb (params_bodyVars _) hw
      intro a₀ ha₀
      simp only [stActs, List.map_cons, frameAct, List.mem_cons] at ha₀ ⊢
      rcases ha₀ with rfl | rfl | ha₀
      · exact .inr ((localTys_start.of_new hb₁ hu₁ hl₁).grow (vaEntry_grow hw' hc).1)
      · exact .inl (.inl rfl)
      · exact .inl (.inr ha₀)
    | external =>
      simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
      intro a₀ ha₀
      left
      simp only [stActs, List.map_cons, frameAct, List.mem_cons] at ha₀ ⊢
      grind
    | placeRefused => simp [memOf] at hm'
    | externalMem hpl _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr | placeMemRefused hpl _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr =>
      obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
      · exact absurd hr (by rw [C.retInMem_call_false (Progress.plug_GR hpl he).1.call_retNotComp]; decide)
      · exact absurd rfl (sePre_pos hp hpl).not_call
  | callIn _ ht _ hops hv _ hb | callInVol _ ht _ hops hv _ hb =>
    simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
    obtain ⟨-, -, hb₁, hu₁, hl₁⟩ := bindParams_tys hb (params_bodyVars _) (inArgs_pres hv ((envOps_pres hops) hw).1).1
    intro a₀ ha₀
    simp only [stActs, recordEv_acts, List.mem_cons] at ha₀ ⊢
    rcases ha₀ with rfl | ha₀
    · exact .inr (localTys_startIn.of_new hb₁ hu₁ hl₁)
    · exact .inl ha₀
  | @extRet f args hist rt e c k a stk =>
    intro a₀ ha₀
    simp only [stActs, List.mem_cons] at ha₀
    rcases ha₀ with rfl | ha₀
    · exact .inr ((keyG a (by simp [stActs, frameAct])).of_new rfl rfl fun x b hx => .inl hx)
    · left; simp only [stActs, List.map_cons, frameAct, List.mem_cons]; exact .inr ha₀
  | vlaBoundV | vlaAllocV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim (fun h => h.elim) (fun h => nomatch h.1)
  | _ =>
    first
      | (simp [memOf] at hm'; done)
      | (intro a ha; left
         simp only [stActs, recordEv_acts, recordEvs_acts, List.mem_cons, List.map_cons, frameAct] at ha ⊢
         grind)
      | (intro a ha; left
         split at ha <;> simp only [stActs, List.mem_cons] at ha ⊢ <;> grind)


/-! ### The volatile initialisation of an automatic object -/

open VerifiedCC.C in
/-- **The object a volatile initialiser initialises is writable at the
stored bytes** (`Block.WritableBytes`, at any width: no bit of it is
`const`), for the `vstore` the lowering
emits there (`Mem.Store`'s premise; C's `Step.initVol` initialises by
`Mem.Initialise`, which asks none): the object is a subobject of an
automatic object of the activation (`GoodCAt`'s `.init` link) with a
volatile part, so of case (b) of `AutoVolOK` (`AutoVolTy`, never
`const`), and its block is writable storage of its declared type
(`InvAt.localTys`), none of whose bits is `const`. -/
theorem InvAt.initWritable {vo fl : Bool} {ps : List Program} [Profiles ps] (hV : ObjsVolOK ps)
    {e : C.RExpr} {b : C.BlockId} {off : Nat} {ty : QualType} {k : C.Cont} {a : C.Act} {stk : List C.Frame} {m : C.Mem}
    (h : InvAt fl vo ps (.expr e (.init b off ty) k a stk m)) (hvol : ty.quals.volatile = true) :
    ∀ blk, m.blocks b = some blk → ∀ n, blk.WritableBytes off n := by
  obtain ⟨_, hact, P, _, hP, _, _, _, hgc, _⟩ := h.sinv
  obtain ⟨-, -, x, lv, path, -, hxb, hlv, hsub⟩ := hgc.resolve_right (fun h => nomatch h.1)
  obtain ⟨sym, hdef⟩ := hact.defn
  obtain ⟨hd, hbd⟩ := Progress.funDefIn_mem hP hdef
  have hlvm : lv ∈ bodyVars a.body := List.mem_of_find?_eq_some hlv
  rcases (hV.auto P (List.mem_of_getElem? hP) _ hd _ hbd).1 lv hlvm with ha | hA
  · rw [ha path off ty hsub] at hvol; cases hvol
  · intro blk hblk
    obtain ⟨blk', hb', hwr, v, hv, hn, hty⟩ := h.localTys.1 x b hxb
    rw [hblk] at hb'; cases hb'
    have hfv := CStep.find_name (hV.names _ _ _ _ hdef) hv
    have hvl : v = lv := by
      have : a.localVar x = some v := by rw [← hn]; exact hfv
      rw [hlv] at this; exact (Option.some.inj this).symm
    subst hvl
    exact Block.writableBytes_of_autoVol hwr hty hA _

end VerifiedCC.Proof.Lower
