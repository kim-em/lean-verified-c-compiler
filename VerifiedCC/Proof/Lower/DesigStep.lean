/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Rel
import VerifiedCC.Proof.Lower.DesigState
import VerifiedCC.Proof.Lower.PathTypedStep

/-!
# The designation invariant's memory facts along every C step

Along every C step from a state with `InvAt` whose successor has a
memory, for an admitted program (`ObjsVolOK`), the memory grows by
blocks with no volatile bit or new blocks of automatic volatile objects
(`memGrow_step`; a raw step, without those hypotheses, can allocate a
volatile `_Bool` or a volatile structure), so D1
(`VolDeclOK`), the symbols' block types (`GlobalTys`), the volatile
blocks' types (`VolSyms`), the result objects (`ResDests`) and the
activations' blocks' declared types (`StateLocalTys`) hold along it
(`volDeclOK_step`, `globalTys_step`, `volSyms_step`, `resDests_step`,
`localTys_step`). `InvM.step` (`SimEnv.lean`) builds `InvM`'s fields
from them, at the step's `mem`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

variable {mem : Bool}

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {ps : List Program} [Profiles ps] {E : C.EnvSpec} {log : List C.Event} {vo : Bool}

/-- A call in's arguments keep the memory invariant. -/
theorem inArgs_pres {L : C.Linked} {m m' : C.Mem} {u d body args vs dest} (h : C.InArgs L m u d body args m' vs dest) :
    CStep.Pres m m' := by
  cases h with
  | scalar _ h => exact CStep.ofAbiList_pres h
  | mem _ ha _ _ _ _ _ _ h => exact (CStep.ofAbi_pres ha).trans (CStep.ofAbiList_pres h)

/-- The memory invariant of a state's memory, from the progress invariant. -/
theorem minv_of_sinv {fl vo mem : Bool} {L : C.Linked} : ∀ {s : C.State} {m : C.Mem}, Progress.SInvAt ⟨fl, vo, false, mem⟩ L s → memOf s = some m → C.MInv m
  | .stmt .., _, h, hm | .expr .., _, h, hm | .ret .., _, h, hm => by cases hm; exact h.1.1
  | .wait .., _, h, hm => by cases hm; exact h.1
  | .emit _ s, _, h, hm => minv_of_sinv (s := s) h hm
  | .wrong, _, _, hm | .envWrong, _, _, hm | .halted, _, _, hm | .trapped, _, _, hm => by cases hm

/-- **The temporary of a call returned in memory** (`CallStep.internalMem`):
a fresh block of no declared type, so with no volatile bit, then the
parameters, of no volatile part or automatic volatile objects. -/
theorem intMem_grow {L : C.Linked} {m m₀ m' : C.Mem} {n al : Nat} {bt : C.BlockId} {a a' : C.Act}
    {params : List Param} {vs bs}
    (hal : m.alloc n al .untyped (.object true) .unit false = (m₀, bt)) (hc : ∃ pl, C.Mem.Consistent m₀ pl)
    (hb : C.BindParams L a m₀ params vs a' m' bs)
    (hv : ∀ p ∈ params, C.TyNoVol (L.comps a.unit) p.var.type ∨ AutoVolTy p.var.type) (hw : C.MInv m) :
    TyGrow m m' ∧ NVBack m m' ∧ C.MInv m₀ ∧ TyGrow m₀ m' ∧ NVBack m₀ m' ∧ bt = m.next ∧
      m₀.blocks bt = some (newBlock m n al .untyped (.object true) .unit false) := by
  have e := congrArg Prod.fst hal
  have e' := congrArg Prod.snd hal
  simp only at e e'
  subst e e'
  have hw₀ := (alloc_pres hc hw).1
  obtain ⟨h₁, h₂, -⟩ := bindParams_grow hb hv hw₀
  have g := tyGrow_alloc hw n al .untyped (.object true) .unit false
  exact ⟨g.trans h₁, (nvBack_alloc m (t := .untyped) _ _ _ trivial).trans g h₂, hw₀, h₁, h₂, rfl, alloc_new ..⟩

/-- **The temporary of a call out returned in memory**
(`CallStep.externalMem`): the arguments' memory, then a fresh block of
no declared type, revealed and shared. -/
theorem extMem_grow {T : Target} {cs es} {m m₁ m₂ m₃ m₃' m₄ : C.Mem} {vs abis roots} {n al : Nat} {bt : C.BlockId} {a₀ : Nat}
    {blkT : C.Block} {sym h ci}
    (ht : C.ToAbiList T cs es m vs m₁ abis) (hx : m₁.ExposeClosure roots m₂) (hrs : m₂.RevealShared m₃)
    (hal : m₃.alloc n al .untyped (.object true) .unit false = (m₃', bt)) (hr : m₃'.Reveal bt m₄ a₀)
    (hbt : m₄.blocks bt = some blkT) (hw : C.MInv m) :
    TyGrow m ((m₄.update bt { blkT with shared := true }).recordExt sym h ci).pushView ∧
      NVBack m ((m₄.update bt { blkT with shared := true }).recordExt sym h ci).pushView := by
  have k₁ : TyKeep m m₃ := ((TyKeep.toAbiList ht).trans (TyKeep.exposeClosure hx)).trans (TyKeep.revealShared hrs)
  have hw₃ : C.MInv m₃ := (((toAbiList_pres ht).trans (exposeClosure_pres hx)).trans (revealShared_pres hrs) hw).1
  have e := congrArg Prod.fst hal
  simp only at e
  subst e
  have g := tyGrow_alloc hw₃ n al .untyped (.object true) .unit false
  have nv := nvBack_alloc m₃ (n := n) (al := al) (t := .untyped) (.object true) .unit false trivial
  have k₂ : TyKeep (m₃.alloc n al .untyped (.object true) .unit false).1
      ((m₄.update bt { blkT with shared := true }).recordExt sym h ci).pushView :=
    ((TyKeep.reveal hr).trans (TyKeep.update (blk' := { blkT with shared := true }) hbt rfl rfl)).trans
      (TyKeep.of_blocks rfl)
  exact TyGrow.trans_nv (TyGrow.trans_nv k₁.growNV ⟨g, nv⟩) k₂.growNV

/-- **A variadic entry's two areas** (`CallStep.internalVa`): allocating
the register save area and the overflow area, untyped, and installing a
layout in them grow the memory by blocks with no volatile bit. -/
theorem vaEntry_grow {m : C.Mem} {osz : Nat} {R O : C.BlockId} {lay : List C.VaSlot} (hw : C.MInv m)
    (hc : ∃ pl, C.Mem.Consistent ((m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16
      .untyped (.object true) .unit false).1 pl) :
    TyGrow m (((m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped (.object true)
        .unit false).1.vaInstall R O lay) ∧
      NVBack m (((m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped
        (.object true) .unit false).1.vaInstall R O lay) := by
  obtain ⟨pl, hpl⟩ := hc
  have hn₁ : (m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.blocks (m.next + 1) = none := by
    simp only [alloc_blocks, Nat.succ_ne_self, ↓reduceIte]; exact hw.bounded _ (Nat.le_succ _)
  have hw₁ := (alloc_pres ⟨pl, consistent_alloc_back hn₁ hpl⟩ hw).1
  have hk := TyKeep.vaInstall R O lay
    ((m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1.alloc osz 16 .untyped (.object true) .unit false).1
  have hb₂ := nvBack_alloc (m.alloc C.vaRegSaveSize 16 .untyped (.object true) .unit false).1 (n := osz) (al := 16)
    (t := .untyped) (.object true) .unit false trivial
  have g₁ := tyGrow_alloc hw C.vaRegSaveSize 16 .untyped (.object true) .unit false
  have g₂ := tyGrow_alloc hw₁ osz 16 .untyped (.object true) .unit false
  exact ⟨g₁.trans (g₂.trans hk.grow),
    (nvBack_alloc m (t := .untyped) _ _ _ trivial).trans g₁ (hb₂.trans g₂ hk.nvBack)⟩

/-- **Every C step grows the memory by blocks with no volatile bit or new
blocks of automatic volatile objects** (`TyGrow`, `NVBack`,
DesigMem.lean), under `ObjsVolOK` (the objects a step allocates have
`TyNoVol` or `AutoVolTy`) and `InvAt` (the memory has `MInv`), for a
successor with a memory: the allocations are of those objects or of
no declared type, and the other operations keep each block's declared
type, size and kind. -/
theorem memGrow_step (hV : ObjsVolOK ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl mem : Bool} (hinv : InvM fl vo mem ps s) :
    ∀ m', memOf s' = some m' → ∃ m, memOf s = some m ∧ TyGrow m m' ∧ NVBack m m' := by
  have hw : ∀ m, memOf s = some m → C.MInv m := fun _ hm => minv_of_sinv hinv.sinv hm
  have kp : ∀ {m m'}, memOf s = some m → TyKeep m m' → ∃ m, memOf s = some m ∧ TyGrow m m' ∧ NVBack m m' :=
    fun hm hk => ⟨_, hm, hk.grow, hk.nvBack⟩
  intro m' hm'
  cases h with
  | nullEnd => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | block hal =>
    cases hm'; obtain ⟨h₁, h₂, -⟩ := allocLocals_grow hal (hV.locals hinv.acts.1) (hw _ rfl); exact ⟨_, rfl, h₁, h₂⟩
  | initZero _ _ _ _ hb => cases hm'; exact kp rfl (TyKeep.setBytes hb _ _)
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
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ _ hb =>
      cases hm'; obtain ⟨h₁, h₂, -⟩ := bindParams_grow hb (hV.params hdef) (hw _ rfl); exact ⟨_, rfl, h₁, h₂⟩
    | internalMem _ _ _ _ _ _ _ hdef _ _ _ _ _ _ _ _ hal hc hb
    | internalMemVol _ _ _ _ _ _ _ hdef _ _ _ _ _ _ _ _ hal hc hb =>
      cases hm'; obtain ⟨h₁, h₂, -⟩ := intMem_grow hal hc hb (hV.params hdef) (hw _ rfl); exact ⟨_, rfl, h₁, h₂⟩
    | internalVa _ _ _ _ _ _ _ hdef _ _ _ _ _ hb _ _ hc =>
      cases hm'
      obtain ⟨h₁, h₂, hw'⟩ := bindParams_grow hb (hV.params hdef) (hw _ rfl)
      obtain ⟨h₃, h₄⟩ := vaEntry_grow hw' hc
      exact ⟨_, rfl, h₁.trans h₃, h₂.trans h₁ h₄⟩
    | external _ _ _ _ _ _ _ _ _ _ _ ht _ hx hrs =>
      cases hm'
      exact kp rfl ((((TyKeep.toAbiList ht).trans (TyKeep.exposeClosure hx)).trans (TyKeep.revealShared hrs)).trans
        (TyKeep.of_blocks rfl))
    | placeRefused | placeMemRefused => cases hm'
    | externalMem _ _ _ _ _ _ _ _ _ _ _ ht _ hx hrs _ _ _ hal hr hbt =>
      cases hm'; exact ⟨_, rfl, extMem_grow ht hx hrs hal hr hbt (hw _ rfl)⟩
  | initV _ _ hi => cases hm'; exact kp rfl (TyKeep.initialise hi)
  | initNullptr _ _ _ hi => cases hm'; exact kp rfl (TyKeep.initialise hi)
  | initIndet _ _ _ hb => cases hm'; exact kp rfl (TyKeep.setBytes hb _ _)
  | initAggV _ _ _ _ _ hi => cases hm'; exact kp rfl (TyKeep.initAgg hi)
  | initVol _ _ hi hr ha =>
    cases hm'; exact kp rfl ((TyKeep.initialise hi).trans ((TyKeep.reveal hr).trans (TyKeep.volAbi ha)))
  | retInternal | tmpsEnd | retInternalMemMissing => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | retInternalMem _ _ _ _ _ _ hst _ => cases hm'; exact kp rfl ((TyKeep.storeAgg hst).trans (TyKeep.freeAll _ _))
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
    exact ⟨_, rfl, TyGrow.trans_nv ⟨h₁, h₂⟩
      (C.ExtRetVal.elim (P := fun m m' => TyKeep m m') hv TyKeep.ofAbiRet TyKeep.loadAgg).growNV⟩
  | callIn _ ht _ hops hv _ hb | callInVol _ ht _ hops hv _ hb =>
    obtain ⟨_, _, _, _, _, _, _, _, hdef, _⟩ := ht
    cases hm'
    obtain ⟨h₁, h₂⟩ := envOps_grow hops (hw _ rfl)
    have hk := TyKeep.inArgs hv
    obtain ⟨h₃, h₄, -⟩ := bindParams_grow hb (hV.params hdef)
      (inArgs_pres hv ((envOps_pres hops) (hw _ rfl)).1).1
    exact ⟨_, rfl, TyGrow.trans_nv (TyGrow.trans_nv ⟨h₁, h₂⟩ hk.growNV) ⟨h₃, h₄⟩⟩
  | envStep _ hops => cases hm'; obtain ⟨h₁, h₂⟩ := envOps_grow hops (hw _ rfl); exact ⟨_, rfl, h₁, h₂⟩
  | emitCons | emitNil => exact kp hm' (TyKeep.refl _)
  | gotoLeave => cases hm'; exact kp rfl (TyKeep.freeAll _ _)
  | vlaFreeS =>
    obtain ⟨-, -, P, B, -, hg, -⟩ := hinv.sinv
    simp [Progress.GoodSAt, Frontend.Typed.stmt] at hg
  | vlaBoundV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim (fun h => absurd h.1 (by simp)) (fun h => nomatch h.1)
  | vlaAllocV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim (fun h => h.elim) (fun h => nomatch h.1)
  | alloca _ hb _ hpl =>
    obtain ⟨-, -, P, B, -, he | ⟨-, E₀, body, hp, -⟩, -⟩ := hinv.sinv
    · exact (Progress.not_GR_alloca hb (Progress.plugRet_GR hpl he).1).elim
    · exact absurd rfl (plugRet_pos (fun h => sePre_pos hp h) hpl).not_builtinOp
  | gotoS _ _ _ hen | switchV _ hen | gotoInS _ _ _ hen =>
    cases hm'
    obtain ⟨h₁, h₂⟩ := enter_grow hen (hV.locals hinv.acts.1) (hw _ rfl)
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
theorem volDeclOK_step (hV : ObjsVolOK ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl mem : Bool} (hinv : InvM fl vo mem ps s)
    (hd : ∀ m, memOf s = some m → VolDeclOK m) : ∀ m, memOf s' = some m → VolDeclOK m := fun _ hm' => by
  obtain ⟨m, hm, -, hk⟩ := memGrow_step hV h hinv _ hm'
  exact (hd m hm).back hk

/-- **The symbols' blocks' types along every C step.** -/
theorem globalTys_step (hV : ObjsVolOK ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl mem : Bool} (hinv : InvM fl vo mem ps s)
    (hg : ∀ m, memOf s = some m → GlobalTys (srcL ps) m) : ∀ m, memOf s' = some m → GlobalTys (srcL ps) m := fun _ hm' => by
  obtain ⟨m, hm, hk, -⟩ := memGrow_step hV h hinv _ hm'
  exact (hg m hm).grow hk

/-- **`VolSyms` along every C step** (c-2a-ii settled item 30). -/
theorem volSyms_step (hV : ObjsVolOK ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl mem : Bool} (hinv : InvM fl vo mem ps s)
    (hg : ∀ m, memOf s = some m → VolSyms (srcL ps) m) : ∀ m, memOf s' = some m → VolSyms (srcL ps) m := fun _ hm' => by
  obtain ⟨m, hm, -, hk⟩ := memGrow_step hV h hinv _ hm'
  exact (hg m hm).back hk

/-- **The activations' result objects along every C step**
(`ResDests`), under the Lower hypotheses `ObjsVolOK` and `InvAt` (a raw
C step can allocate a volatile local of any shape; `memGrow_step` uses
them to bound it): the memory grows by blocks with no volatile bit or
fresh `AutoVolBlk`s (`memGrow_step`, `ResDests.back`), the activations
keep their result objects, units and definitions, and for the one a call
in starts, `InArgs.mem` supplies a destination block the memory has,
with no volatile hit on the result's bytes at the potential positions of
its result pointer (`resDestOK_startIn`). -/
theorem resDests_step (hV : ObjsVolOK ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl mem : Bool} (hinv : InvM fl vo mem ps s) :
    ∀ m', memOf s' = some m' → ResDests (srcL ps) m' s' := by
  intro m' hm'
  obtain ⟨m, hm, hg, hk⟩ := memGrow_step hV h hinv _ hm'
  have hs := (hinv.resDests m hm).back hg hk
  clear hg hk
  cases h with
  | block hal => exact ⟨hs.1.allocLocals hal, hs.2⟩
  | call _ hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ _ hb =>
      refine ⟨resDestOK_start.bindParams hb, fun f hf => ?_⟩
      simp only [List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact hs.1
      · exact hs.2 f hf
    | internalMem _ _ _ _ _ _ _ hdef _ _ _ _ _ _ _ _ hal hc hb
    | internalMemVol _ _ _ _ _ _ _ hdef _ _ _ _ _ _ _ _ hal hc hb =>
      cases hm; cases hm'
      obtain ⟨-, -, -, hg₀, hk₀, rfl, hb₀⟩ := intMem_grow hal hc hb (hV.params hdef) (minv_of_sinv hinv.sinv rfl)
      refine ⟨(resDestOK_fresh hb₀ (IR.NoVolTy.block (by simpa [newBlock] using (show IR.NoVolTy C.DeclTy.untyped from trivial))) hg₀ hk₀).bindParams hb, fun f hf => ?_⟩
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
  | retInternal | retInternalMem | retInternalMemMissing =>
    exact ⟨hs.2 _ (List.mem_cons_self ..), fun f hf => hs.2 f (List.mem_cons_of_mem _ hf)⟩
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
    obtain ⟨h₃, h₄, -⟩ := bindParams_grow hb (hV.params hdef) (inArgs_pres hv ((envOps_pres hops) hw).1).1
    exact ⟨(resDestOK_startIn hv h₃ h₄).bindParams hb, resDests_recordEv hs _⟩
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

/-! ### The activations' blocks' declared types along every step (`StateLocalTys`) -/

/-- The activations of a state. -/
def stActs : C.State → List C.Act
  | .stmt _ _ a stk _ | .ret _ _ a stk _ | .expr _ _ _ a stk _ => a :: stk.map frameAct
  | .wait stk _ => stk.map frameAct
  | .emit _ s => stActs s
  | _ => []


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
theorem localTys_step (hV : ObjsVolOK ps)
    {s s' : C.State} {l} (h : C.Step (srcL ps) E log s l s') {fl mem : Bool} (hinv : InvM fl vo mem ps s) :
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
    | internal _ _ _ _ _ _ _ hdef _ _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ hdef _ _ _ _ _ _ hb =>
      simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
      obtain ⟨-, -, hb₁, hu₁, hl₁⟩ := bindParams_tys hb (params_bodyVars _) hw
      intro a₀ ha₀
      simp only [stActs, List.map_cons, frameAct, List.mem_cons] at ha₀ ⊢
      rcases ha₀ with rfl | rfl | ha₀
      · exact .inr (localTys_start.of_new hb₁ hu₁ hl₁)
      · exact .inl (.inl rfl)
      · exact .inl (.inr ha₀)
    | internalMem _ _ _ _ _ _ _ hdef _ _ _ _ _ _ _ _ hal hc hb
    | internalMemVol _ _ _ _ _ _ _ hdef _ _ _ _ _ _ _ _ hal hc hb =>
      simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
      obtain ⟨-, -, hw₀, -⟩ := intMem_grow hal hc hb (hV.params hdef) hw
      obtain ⟨-, -, hb₁, hu₁, hl₁⟩ := bindParams_tys hb (params_bodyVars _) hw₀
      intro a₀ ha₀
      simp only [stActs, List.map_cons, frameAct, List.mem_cons] at ha₀ ⊢
      rcases ha₀ with rfl | rfl | ha₀
      · exact .inr (localTys_startIn.of_new hb₁ hu₁ hl₁)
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
    | placeRefused | placeMemRefused => simp [memOf] at hm'
    | externalMem =>
      simp only [memOf, Option.some.injEq] at hm hm'; subst hm hm'
      intro a₀ ha₀
      simp only [stActs, List.map_cons, frameAct, List.mem_cons] at ha₀ ⊢
      rcases ha₀ with rfl | ha₀
      · exact .inr ((keyG _ (List.mem_cons_self ..)).of_new rfl rfl fun x b hx => .inl hx)
      · exact .inl (.inr ha₀)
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
  | vlaBoundV =>
    obtain ⟨-, -, P, B, -, -, -, -, hc, -⟩ := hinv.sinv
    exact hc.elim (fun h => absurd h.1 (by simp)) (fun h => nomatch h.1)
  | vlaAllocV =>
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
(`InvM.localTys`), none of whose bits is `const`. -/
theorem InvM.initWritable {vo fl : Bool} {ps : List Program} [Profiles ps] (hV : ObjsVolOK ps)
    {e : C.RExpr} {b : C.BlockId} {off : Nat} {ty : QualType} {k : C.Cont} {a : C.Act} {stk : List C.Frame} {m : C.Mem}
    (h : InvM fl vo mem ps (.expr e (.init b off ty) k a stk m)) (hvol : ty.quals.volatile = true) :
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
