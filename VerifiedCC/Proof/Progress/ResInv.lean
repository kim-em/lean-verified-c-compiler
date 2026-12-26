/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Jumps
import VerifiedCC.Proof.CStep.ResDestSteps
import VerifiedCC.Proof.CStep.RetDispatch

/-!
# The result-object invariant of the stack (Quake Q5 PR C2-int)

An activation directly above an internal frame (`Frame.internal`) has no
result object (`Act.resDest = none`): the slice admits no internal call
of a function whose result is returned in memory (`CallStep.internalMem`
is ruled out by `internal_retNotComp`), so only a call in from the
environment (`Step.callIn`, `Step.callInVol`) enters an activation with
one: a nested call in has an environment frame (`Frame.pending`,
`Frame.asm`) below it, and a top-level one starts over the empty stack. A
waiting stack (`State.wait`) has no internal frame on top. `RInv.step`
keeps the invariant, given `SInvAt`; `SInvAt.progress` uses it, with
`SInvAt.ret_notMem`, for the premise of `Step.retInternal` (a result not
returned in memory).
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep VerifiedCC.Sem

variable {L : Linked} {E : EnvSpec} {fl : Bool} {vo : Bool} {va : Bool} {am : Bool}

/-- The activation `a`, on the stack `stk`, and every activation of the
stack's frames, has no result object where it is directly above an
internal frame. -/
def ResOK : Act → List Frame → Prop
  | _, [] => True
  | a, .internal _ _ _ a' :: stk => a.resDest = none ∧ ResOK a' stk
  | _, .pending _ _ _ _ _ _ _ a' :: stk => ResOK a' stk
  | _, .asm _ _ _ _ _ _ a' :: stk => ResOK a' stk

/-- A waiting stack: no internal frame on top, and `ResOK` below its top
frame. -/
def WaitOK : List Frame → Prop
  | [] => True
  | .internal .. :: _ => False
  | .pending _ _ _ _ _ _ _ a :: stk => ResOK a stk
  | .asm _ _ _ _ _ _ a :: stk => ResOK a stk

/-- **The result-object invariant.** -/
def RInv : State → Prop
  | .stmt _ _ a stk _ | .expr _ _ _ a stk _ | .ret _ _ a stk _ => ResOK a stk
  | .wait stk _ => WaitOK stk
  | .wrong | .envWrong | .halted | .trapped | .refused => True
  | .emit _ s => RInv s

theorem ResOK.recordEv : ∀ {a : Act} {stk : List Frame} (ev : Event), ResOK a stk → ResOK a (recordEv stk ev)
  | _, [], _, h => h
  | _, .internal .. :: _, ev, h => ⟨h.1, ResOK.recordEv ev h.2⟩
  | _, .pending .. :: _, _, h => h
  | _, .asm .. :: _, _, h => h

theorem WaitOK.recordEv : ∀ {stk : List Frame} (ev : Event), WaitOK stk → WaitOK (recordEv stk ev)
  | [], _, h => h
  | .internal .. :: _, _, h => h.elim
  | .pending .. :: _, _, h => h
  | .asm .. :: _, _, h => h

/-- A stack whose top is not an internal frame, with `ResOK` of the
activation above it, is a waiting stack. -/
theorem WaitOK.of_resOK {a : Act} : ∀ {stk : List Frame}, (∀ e c k' a' stk', stk ≠ .internal e c k' a' :: stk') →
    ResOK a stk → WaitOK stk
  | [], _, _ => trivial
  | .internal e c k a' :: stk', hne, _ => (hne e c k a' stk' rfl).elim
  | .pending .. :: _, _, h => h
  | .asm .. :: _, _, h => h

/-- `ResOK` reads only the activation's result object. -/
theorem ResOK.of_resDest {a a' : Act} : ∀ {stk : List Frame}, ResOK a stk → a'.resDest = a.resDest → ResOK a' stk
  | [], h, _ => h
  | .internal .. :: _, h, he => ⟨he.trans h.1, h.2⟩
  | .pending .. :: _, h, _ => h
  | .asm .. :: _, h, _ => h

theorem ResOK.recordEvs {a : Act} {stk : List Frame} : ∀ (evs : List Event), ResOK a stk →
    ResOK a (evs.foldl VerifiedCC.C.recordEv stk)
  | [], h => h
  | ev :: evs, h => by simpa using ResOK.recordEvs (stk := VerifiedCC.C.recordEv stk ev) evs (ResOK.recordEv ev h)

/-- Any activation may be entered above a waiting stack: its top is no
internal frame. -/
theorem WaitOK.resOK (a : Act) : ∀ {stk : List Frame}, WaitOK stk → ResOK a stk
  | [], _ => trivial
  | .internal .. :: _, h => h.elim
  | .pending .. :: _, h => h
  | .asm .. :: _, h => h

theorem RInv.recordEv_stmt {s k a stk m} (ev : Event) (h : RInv (.stmt s k a stk m)) :
    RInv (.stmt s k a (VerifiedCC.C.recordEv stk ev) m) := ResOK.recordEv ev h

/-- A returning activation with no result object returns a result not
in memory: the progress invariant of a return (`SInvAt`) gives a result
type with no structure or union, or a result object. -/
theorem SInvAt.ret_notMem {v k a stk m} (hs : SInvAt ⟨fl, vo, va, am⟩ L (.ret v k a stk m)) (hd : a.resDest = none) :
    retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = false := by
  rcases hs.2 with ⟨-, hc, -⟩ | ⟨hsome, -⟩
  · exact retInMem_of_notComp hc
  · rw [hd] at hsome; cases hsome

/-- Every step from a state of `SInvGR` keeps the result-object invariant. -/
theorem RInv.step_gr (hU : UnitsAt ⟨fl, vo, va, am⟩ L) {log : List Event} {s s' : State} {l : Option Event}
    (h : Step L E log s l s') (hs : SInvGR fl vo va am L s) (hr : RInv s) : RInv s' := by
  cases h
  case call hc =>
    obtain ⟨-, -, P, B, -, he, -, -, -, -⟩ := hs
    cases hc with
    | internal _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb | internalVol _ _ _ _ _ _ _ _ _ _ _ _ _ _ hb =>
      exact ⟨by rw [bindParams_resDest hb]; rfl, hr⟩
    | internalVa _ _ _ _ _ _ _ _ _ _ _ _ _ hb =>
      exact ⟨by rw [bindParams_resDest hb]; rfl, hr⟩
    | internalMem hp _ _ _ _ _ _ _ _ hcmp _ _ _ hm | internalMemVol hp _ _ _ _ _ _ _ _ hcmp _ _ _ hm =>
      rw [internal_retNotComp hp he hcmp] at hm; cases hm
    | external => exact hr
    | externalMem => simp only [RInv, WaitOK] at hr ⊢; exact ResOK.of_resDest hr rfl
    | placeRefused | placeMemRefused => trivial
  case retInternal | retInternalMem | retInternalMemMissing => exact hr.2
  case retOut hne _ _ _ _ _ | retOutMem hne _ _ _ _ _ _ _ _ _ _ _ | retOutMemMissing hne _ _ _ _ =>
    exact WaitOK.recordEv _ (WaitOK.of_resOK hne hr)
  case extRet => simp only [RInv, WaitOK] at hr ⊢; exact ResOK.of_resDest hr rfl
  case callIn | callInVol => exact WaitOK.resOK _ (WaitOK.recordEv _ hr)
  case block | stmtExprS => exact ResOK.of_resDest hr (allocLocals_resDest ‹_›)
  case gotoS | gotoInS | switchV => exact ResOK.of_resDest hr (enter_resDest ‹_›)
  case volRMW => exact ResOK.recordEvs _ hr
  all_goals first
    | trivial
    | exact hr
    | exact ResOK.recordEv _ hr
    | (split <;> exact hr)
    | (simp only [RInv] at hr ⊢; exact ResOK.of_resDest hr rfl)
    | skip

/-- **Every step keeps the result-object invariant**, given the progress
invariant (`SInvAt`), which rules out an internal call returned in
memory. -/
theorem RInv.step (hU : UnitsAt ⟨fl, vo, va, am⟩ L) {log : List Event} {s s' : State} {l : Option Event}
    (h : Step L E log s l s') (hs : SInvAt ⟨fl, vo, va, am⟩ L s) (hr : RInv s) : RInv s' := by
  cases s with
  | expr e c k a stk m =>
    obtain ⟨hm, hact, P, B, hP, he | ⟨rfl, E₀, body, hpre, hv, hg⟩, hh, hn, hc | ⟨hc, -, hrm⟩, hk⟩ := hs
    · exact RInv.step_gr hU h ⟨hm, hact, P, B, hP, he, hh, hn, hc, hk⟩ hr
    · subst hc
      rcases retMem_step hrm h with rfl | ⟨-, -, -, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩
      · trivial
      · exact hr
      · exact hr
    · rcases sePre_step hpre hv h with rfl | ⟨-, e₂, rfl, -⟩ | ⟨-, e', rfl, -⟩
      · trivial
      · exact hr
      · exact hr
    · cases hc
  | _ => exact RInv.step_gr hU h hs hr

/-- Every state reachable from one satisfying the three invariants
satisfies them. -/
theorem SJRInvAt.star (hU : UnitsAt ⟨fl, vo, va, am⟩ L) {s s' : State × List Event} {tr : List Event}
    (h : Star (openLTS L E) s tr s') (hs : SInvAt ⟨fl, vo, va, am⟩ L s.1 ∧ JInv s.1 ∧ RInv s.1)
    (hvv : va = true → vo = false ∧ am = false := by simp) :
    SInvAt ⟨fl, vo, va, am⟩ L s'.1 ∧ JInv s'.1 ∧ RInv s'.1 := by
  induction h with
  | refl => exact hs
  | step h₁ _ ih => exact ih ⟨SInvAt.step hU h₁.1 hs.1 hvv, JInv.step hU h₁.1 hs.1 hs.2.1 hvv, RInv.step hU h₁.1 hs.1 hs.2.2⟩

end VerifiedCC.Proof.Progress
