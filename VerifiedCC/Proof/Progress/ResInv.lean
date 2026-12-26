/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Jumps
import VerifiedCC.Proof.CStep.ResDestSteps
import VerifiedCC.Proof.CStep.RetDispatch
import VerifiedCC.Proof.CStep.ShapeKeepStep

/-!
# The result-object invariant of the stack (Quake Q5 PRs C2-int, C2-low-1b)

An activation directly above an internal frame (`Frame.internal`) has no
result object (`Act.resDest = none`), or one the caller allocated for an
internal call returned in memory (`CallStep.internalMem`): the whole of
a temporary of the caller's full expression (`ExprCont.tmpsOf`), a block
of writable storage with no declared type, of the size and alignment of
the activation's result type (`TmpBlk`). Only a call in from the
environment (`Step.callIn`, `Step.callInVol`) enters an activation with
another one: a nested call in has an environment frame (`Frame.pending`,
`Frame.asm`) below it, and a top-level one starts over the empty stack. A
waiting stack (`State.wait`) has no internal frame on top. `RInv.step`
keeps the invariant, given `SInvAt`: the result object's block keeps its
shape (`shapeKeep_step`). `SInvAt.progress` uses it, with
`SInvAt.ret_notMem`, for the premise of `Step.retInternal` (a result not
returned in memory), and for the store of `Step.retInternalMem`, which
cannot fail.

A pending call out returned in memory (`CallStep.externalMem`) has its
result object, its activation's `Act.outDest`, an object with no
declared type of the size of the call's result type (`PendTmpOK`,
`TmpObj`), from its allocation (`tmpObj_externalMem`) and kept by the
environment's steps until the call returns.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep VerifiedCC.Sem

variable {L : Linked} {E : EnvSpec} {fl : Bool} {vo : Bool} {va : Bool} {am : Bool}
variable {mem : Bool}

/-- The block `b` of `m` is the result object of the activation `a` an
internal call allocated (`CallStep.internalMem`): writable storage with
no declared type, of the size and alignment of `a`'s result type. -/
def TmpBlk (L : Linked) (a : Act) (m : Mem) (b : BlockId) : Prop :=
  b < m.next ∧ ∃ blk, m.blocks b = some blk ∧ blk.kind = .object true ∧ blk.ty = .untyped ∧
    objSize L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some blk.size ∧
    objAlign L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = some blk.align

/-- The block `b` of `m` is an object with no declared type, of `n`
bytes, below `m.next`. The result object of an external call returned in
memory is one when the call allocates it (`tmpObj_externalMem`), and the
pending frame names it (`PendOutAt`, `PendTmpOK`). -/
def TmpObj (m : Mem) (b : BlockId) (n : Nat) : Prop :=
  b < m.next ∧ ∃ blk, m.blocks b = some blk ∧ blk.kind = .object true ∧ blk.ty = .untyped ∧ blk.size = n

/-- The result temporary of a pending call out (`Act.outDest`), if any,
is such an object (`TmpObj`; Quake Q5 PR C2-low-1b-iii-B-2), of the size of
the call's result type `rt`. -/
def PendTmpOK (L : Linked) (m : Mem) (rt : QualType) (a : Act) : Prop :=
  ∀ b, a.outDest = some (.blk b 0 .whole) →
    ∃ n, objSize L.target (L.comps a.unit) (L.enums a.unit) rt.ty = some n ∧ TmpObj m b n

/-- The activation `a`, on the stack `stk`, and every activation of the
stack's frames, where it is directly above an internal frame, has no
result object, or a temporary of the caller's full expression
(`TmpBlk`). The result temporary of each pending call out is an object
with no declared type (`PendTmpOK`). -/
def ResOK (L : Linked) (m : Mem) : Act → List Frame → Prop
  | _, [] => True
  | a, .internal _ c _ a' :: stk =>
    (a.resDest = none ∨ ∃ b, a.resDest = some (.blk b 0 .whole) ∧ b ∈ c.tmpsOf ∧ TmpBlk L a m b) ∧ ResOK L m a' stk
  | _, .pending _ _ _ rt _ _ _ a' :: stk => PendTmpOK L m rt a' ∧ ResOK L m a' stk
  | _, .asm _ _ _ _ _ _ a' :: stk => ResOK L m a' stk

/-- A waiting stack: no internal frame on top, and `ResOK` below its top
frame, whose result temporary, for a pending call out, is of
`PendTmpOK`. -/
def WaitOK (L : Linked) (m : Mem) : List Frame → Prop
  | [] => True
  | .internal .. :: _ => False
  | .pending _ _ _ rt _ _ _ a :: stk => PendTmpOK L m rt a ∧ ResOK L m a stk
  | .asm _ _ _ _ _ _ a :: stk => ResOK L m a stk

theorem TmpObj.mono {m m' : Mem} {b : BlockId} {n : Nat} (h : TmpObj m b n) (hk : ShapeKeep m m') : TmpObj m' b n := by
  obtain ⟨hlt, blk, hb, hkd, hty, hsz⟩ := h
  obtain ⟨blk', hb', -, hk', hs, ht⟩ := hk.2 b blk hlt hb
  exact ⟨Nat.lt_of_lt_of_le hlt hk.1, blk', hb', hk'.trans hkd, ht.trans hty, hs.trans hsz⟩

theorem PendTmpOK.mono {m m' : Mem} {rt : QualType} {a : Act} (h : PendTmpOK L m rt a) (hk : ShapeKeep m m') :
    PendTmpOK L m' rt a :=
  fun b hb => (h b hb).imp fun _ h => ⟨h.1, h.2.mono hk⟩

/-- **The result-object invariant.** -/
def RInv (L : Linked) : State → Prop
  | .stmt _ _ a stk m | .expr _ _ _ a stk m | .ret _ _ a stk m => ResOK L m a stk
  | .wait stk m => WaitOK L m stk
  | .wrong | .envWrong | .halted | .trapped | .refused => True
  | .emit _ s => RInv L s

theorem TmpBlk.mono {a : Act} {m m' : Mem} {b : BlockId} (h : TmpBlk L a m b) (hk : ShapeKeep m m') : TmpBlk L a m' b := by
  obtain ⟨hlt, blk, hb, hkd, hty, hsz, hal⟩ := h
  obtain ⟨blk', hb', ha, hk', hs, ht⟩ := hk.2 b blk hlt hb
  exact ⟨Nat.lt_of_lt_of_le hlt hk.1, blk', hb', hk'.trans hkd, ht.trans hty, hs ▸ hsz, ha ▸ hal⟩

theorem ResOK.mono {m m' : Mem} (hk : ShapeKeep m m') : ∀ {a : Act} {stk : List Frame}, ResOK L m a stk → ResOK L m' a stk
  | _, [], h => h
  | _, .internal .. :: _, h => ⟨h.1.imp_right fun ⟨b, h1, h2, h3⟩ => ⟨b, h1, h2, h3.mono hk⟩, ResOK.mono hk h.2⟩
  | _, .pending _ _ _ _ _ _ _ a' :: stk, h => ⟨h.1.mono hk, ResOK.mono hk (a := a') (stk := stk) h.2⟩
  | _, .asm _ _ _ _ _ _ a' :: stk, h => ResOK.mono hk (a := a') (stk := stk) h

theorem WaitOK.mono {m m' : Mem} (hk : ShapeKeep m m') : ∀ {stk : List Frame}, WaitOK L m stk → WaitOK L m' stk
  | [], h => h
  | .internal .. :: _, h => h.elim
  | .pending .. :: _, h => ⟨h.1.mono hk, ResOK.mono hk h.2⟩
  | .asm .. :: _, h => ResOK.mono hk h

theorem ResOK.recordEv {m : Mem} : ∀ {a : Act} {stk : List Frame} (ev : Event), ResOK L m a stk → ResOK L m a (recordEv stk ev)
  | _, [], _, h => h
  | _, .internal .. :: _, ev, h => ⟨h.1, ResOK.recordEv ev h.2⟩
  | _, .pending .. :: _, _, h => h
  | _, .asm .. :: _, _, h => h

theorem WaitOK.recordEv {m : Mem} : ∀ {stk : List Frame} (ev : Event), WaitOK L m stk → WaitOK L m (recordEv stk ev)
  | [], _, h => h
  | .internal .. :: _, _, h => h.elim
  | .pending .. :: _, _, h => h
  | .asm .. :: _, _, h => h

/-- A stack whose top is not an internal frame, with `ResOK` of the
activation above it, is a waiting stack. -/
theorem WaitOK.of_resOK {m : Mem} {a : Act} : ∀ {stk : List Frame}, (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') →
    ResOK L m a stk → WaitOK L m stk
  | [], _, _ => trivial
  | .internal e c k a' :: stk', hne, _ => (hne e c k a' stk' rfl).elim
  | .pending .. :: _, _, h => h
  | .asm .. :: _, _, h => h

/-- `ResOK` reads only the activation's result object, unit and
function. -/
theorem ResOK.of_key {m : Mem} {a a' : Act} : ∀ {stk : List Frame}, ResOK L m a stk → a'.resDest = a.resDest →
    a'.unit = a.unit → a'.fn = a.fn → ResOK L m a' stk
  | [], h, _, _, _ => h
  | .internal .. :: _, h, he, hu, hf => by
    refine ⟨?_, h.2⟩
    rcases h.1 with h1 | ⟨b, h1, h2, h3⟩
    · exact .inl (he.trans h1)
    · refine .inr ⟨b, he.trans h1, h2, ?_⟩
      unfold TmpBlk at h3 ⊢; rw [hu, hf]; exact h3
  | .pending .. :: _, h, _, _, _ => h
  | .asm .. :: _, h, _, _, _ => h

theorem ResOK.recordEvs {m : Mem} {a : Act} {stk : List Frame} : ∀ (evs : List Event), ResOK L m a stk →
    ResOK L m a (evs.foldl VerifiedCC.C.recordEv stk)
  | [], h => h
  | ev :: evs, h => by simpa using ResOK.recordEvs (stk := VerifiedCC.C.recordEv stk ev) evs (ResOK.recordEv ev h)

/-- Any activation may be entered above a waiting stack: its top is no
internal frame. -/
theorem WaitOK.resOK {m : Mem} (a : Act) : ∀ {stk : List Frame}, WaitOK L m stk → ResOK L m a stk
  | [], _ => trivial
  | .internal .. :: _, h => h.elim
  | .pending .. :: _, h => h
  | .asm .. :: _, h => h

theorem RInv.recordEv_stmt {s k a stk m} (ev : Event) (h : RInv L (.stmt s k a stk m)) :
    RInv L (.stmt s k a (VerifiedCC.C.recordEv stk ev) m) := ResOK.recordEv ev h

/-- A returning activation with no result object returns a result not
in memory: the progress invariant of a return (`SInvAt`) gives a result
type with no structure or union, or a result object. -/
theorem SInvAt.ret_notMem {v k a stk m} (hs : SInvAt ⟨fl, vo, va, am, mem⟩ L (.ret v k a stk m)) (hd : a.resDest = none) :
    retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = false := by
  rcases hs.2 with ⟨-, hc, -⟩ | ⟨hsome, -⟩
  · exact retInMem_of_notComp hc
  · rw [hd] at hsome; cases hsome

/-- The result object of an internal call returned in memory
(`CallStep.internalMem`): the fresh block the call allocates, after the
parameters are bound. -/
theorem tmpBlk_internalMem {u : Nat} {d : FunctionDecl} {body : FunctionBody} {m m₀ m' : Mem} {n al : Nat} {bt : BlockId}
    {vs : List Val} {a' : Act} {bs : List BlockId}
    (hsz : objSize L.target (L.comps u) (L.enums u) d.type.ret.ty = some n)
    (hal : objAlign L.target (L.comps u) (L.enums u) d.type.ret.ty = some al)
    (halloc : m.alloc n al .untyped (.object true) .unit false = (m₀, bt))
    (hb : BindParams L (Act.startIn u d body (some (.blk bt 0 .whole))) m₀ body.params.toList vs a' m' bs) :
    TmpBlk L a' m' bt := by
  obtain ⟨hu, hf⟩ := bindParams_key hb
  have hk := shk_bindParams hb
  have h₁ := congrArg Prod.fst halloc; have h₂ := congrArg Prod.snd halloc
  simp only [alloc_snd] at h₁ h₂
  subst h₁ h₂
  have h : TmpBlk L a' (m.alloc n al .untyped (.object true) .unit false).1 m.next := by
    refine ⟨by simp, _, alloc_new .., rfl, rfl, ?_, ?_⟩
    · rw [hu, hf]; exact hsz
    · rw [hu, hf]; exact hal
  exact h.mono hk

/-- The result temporary of an external call returned in memory
(`CallStep.externalMem`) is a fresh object with no declared type, in the
memory the call waits in. -/
theorem tmpObj_externalMem {m₃ m₃' m₄ : Mem} {n al : Nat} {bt : BlockId} {a₀ : Nat} {blkT : Block} {sym h c}
    (halloc : m₃.alloc n al .untyped (.object true) .unit false = (m₃', bt)) (hrev : m₃'.Reveal bt m₄ a₀)
    (hbT : m₄.blocks bt = some blkT) :
    TmpObj ((m₄.update bt { blkT with shared := true }).recordExt sym h c).pushView bt n := by
  have h₁ := congrArg Prod.fst halloc; have h₂ := congrArg Prod.snd halloc
  simp only [alloc_snd] at h₁ h₂
  subst h₁ h₂
  have h₀ : TmpObj (m₃.alloc n al .untyped (.object true) .unit false).1 m₃.next n :=
    ⟨by simp, _, alloc_new .., rfl, rfl, rfl⟩
  have h₄ := h₀.mono (shk_reveal hrev)
  have hk : ShapeKeep m₄ (m₄.update m₃.next { blkT with shared := true }) := shk_update_of hbT rfl rfl rfl rfl
  exact ((h₄.mono hk).mono (shk_recordExt _ _ _ _)).mono (shk_pushView _)

/-- Every step from a state of `SInvGR` keeps the result-object invariant. -/
theorem RInv.step_gr (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L) {log : List Event} {s s' : State} {l : Option Event}
    (h : Step L E log s l s') (hs : SInvGR fl vo va am mem L s) (hr : RInv L s) : RInv L s' := by
  have hsk := shapeKeep_step h
  cases h
  case call hc =>
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb =>
      exact ⟨.inl (by rw [bindParams_resDest hb]; rfl), ResOK.mono (hsk _ _ rfl rfl) hr⟩
    | internalVa _ _ _ _ _ _ _ _ _ _ _ _ _ hb =>
      exact ⟨.inl (by rw [bindParams_resDest hb]; rfl), ResOK.mono (hsk _ _ rfl rfl) hr⟩
    -- The result object: a fresh temporary of the caller's full expression.
    | internalMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsz hal halloc _ hb
    | internalMemVol _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsz hal halloc _ hb =>
      exact ⟨.inr ⟨_, by rw [bindParams_resDest hb]; rfl, by rw [tmpsOf_addTmp]; simp,
        tmpBlk_internalMem hsz hal halloc hb⟩, ResOK.mono (hsk _ _ rfl rfl) hr⟩
    | external =>
      exact ⟨(fun b hb => by rw [hs.2.1.outDest] at hb; cases hb), ResOK.mono (hsk _ _ rfl rfl) hr⟩
    -- The result temporary: a fresh object with no declared type.
    | externalMem _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsz _ halloc hrev hbT =>
      exact ⟨(fun b hb => by cases hb; exact ⟨_, hsz, tmpObj_externalMem halloc hrev hbT⟩),
        ResOK.of_key (ResOK.mono (hsk _ _ rfl rfl) hr) rfl rfl rfl⟩
    | placeRefused | placeMemRefused => trivial
  case retInternal | retInternalMem | retInternalMemMissing => exact ResOK.mono (hsk _ _ rfl rfl) hr.2
  case retOut hne _ _ _ _ _ | retOutMem hne _ _ _ _ _ _ _ _ _ _ _ | retOutMemMissing hne _ _ _ _ =>
    exact WaitOK.recordEv _ (WaitOK.of_resOK hne (ResOK.mono (hsk _ _ rfl rfl) hr))
  case extRet =>
    simp only [RInv, WaitOK] at hr ⊢; exact ResOK.of_key (ResOK.mono (hsk _ _ rfl rfl) hr.2) rfl rfl rfl
  case callIn | callInVol => exact WaitOK.resOK _ (WaitOK.recordEv _ (WaitOK.mono (hsk _ _ rfl rfl) hr))
  case block | stmtExprS =>
    exact ResOK.of_key (ResOK.mono (hsk _ _ rfl rfl) hr) (allocLocals_resDest ‹_›) (allocLocals_key ‹_›).1
      (allocLocals_key ‹_›).2
  case gotoS | gotoInS | switchV =>
    exact ResOK.of_key (ResOK.mono (hsk _ _ rfl rfl) hr) (enter_resDest ‹_›) (enter_key ‹_›).1 (enter_key ‹_›).2
  case volRMW => exact ResOK.recordEvs _ (ResOK.mono (hsk _ _ rfl rfl) hr)
  all_goals first
    | trivial
    | exact hr
    | exact ResOK.mono (hsk _ _ rfl rfl) hr
    | exact WaitOK.mono (hsk _ _ rfl rfl) hr
    | exact ResOK.recordEv _ hr
    | exact ResOK.recordEv _ (ResOK.mono (hsk _ _ rfl rfl) hr)
    | (split <;> exact hr)
    | (simp only [RInv] at hr ⊢; exact ResOK.of_key (ResOK.mono (hsk _ _ rfl rfl) hr) rfl rfl rfl)
    | skip

/-- **Every step keeps the result-object invariant**, given the progress
invariant (`SInvAt`). -/
theorem RInv.step (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L) {log : List Event} {s s' : State} {l : Option Event}
    (h : Step L E log s l s') (hs : SInvAt ⟨fl, vo, va, am, mem⟩ L s) (hr : RInv L s) : RInv L s' := by
  cases s with
  | expr e c k a stk m =>
    obtain ⟨hm, hact, P, B, hP, he | ⟨rfl, E₀, body, hpre, hv, hg⟩, hh, hn, hc | ⟨hc, -, hrm⟩, hk⟩ := hs
    · exact RInv.step_gr hU h ⟨hm, hact, P, B, hP, he, hh, hn, hc, hk⟩ hr
    · subst hc
      rcases retMem_step hrm h with rfl | ⟨_, _, _, _, -, hred, rfl⟩ | ⟨-, -, -, rfl⟩
      · trivial
      · exact ResOK.mono (shk_red hred) hr
      · exact hr
    · rcases sePre_step hpre hv h with rfl | ⟨-, e₂, rfl, -⟩ | ⟨-, e', rfl, -⟩
      · trivial
      · exact hr
      · exact hr
    · cases hc
  | _ => exact RInv.step_gr hU h hs hr

/-- Every state reachable from one satisfying the three invariants
satisfies them. -/
theorem SJRInvAt.star (hU : UnitsAt ⟨fl, vo, va, am, mem⟩ L) {s s' : State × List Event} {tr : List Event}
    (h : Star (openLTS L E) s tr s') (hs : SInvAt ⟨fl, vo, va, am, mem⟩ L s.1 ∧ JInv s.1 ∧ RInv L s.1)
    (hvv : va = true → vo = false ∧ am = false := by simp) :
    SInvAt ⟨fl, vo, va, am, mem⟩ L s'.1 ∧ JInv s'.1 ∧ RInv L s'.1 := by
  induction h with
  | refl => exact hs
  | step h₁ _ ih => exact ih ⟨SInvAt.step hU h₁.1 hs.1 hvv, JInv.step hU h₁.1 hs.1 hs.2.1 hvv, RInv.step hU h₁.1 hs.1 hs.2.2⟩

end VerifiedCC.Proof.Progress
