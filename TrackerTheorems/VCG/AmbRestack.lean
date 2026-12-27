/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbKeepRun

/-!
# A leaf's run with the caller's frames beneath (untrusted)

A step from a statement or expression state of the fragment does not
read the frames beneath its activation: the same rule makes it with no
frames, with the same label, to the same state with the frames put back
(`restack_stmt`, `restack_expr`); and a state with no frames that makes
a step makes one with the frames `stk` too (`unstack_stmt`,
`unstack_expr`, progress only: some step, not a corresponding one). A step that
records an event in the frames (`recordEv`) leaves internal frames as
they were (`recordEv_internal`): the lemmas rest on `Internal stk`. The
proofs go rule by rule: each case is the same rule at the other frames.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

/-- The state with the frames `stk` beneath its activation. -/
def up (stk : List Frame) : State → State
  | .stmt s k a _ m => .stmt s k a stk m
  | .expr e c k a _ m => .expr e c k a stk m
  | .ret v k a _ m => .ret v k a stk m
  | .emit evs s => .emit evs (up stk s)
  | s => s

theorem foldl_recordEv {stk : List Frame} (hI : Internal stk) : ∀ (evs : List Event), evs.foldl recordEv stk = stk
  | [] => rfl
  | ev :: evs => by rw [List.foldl_cons, recordEv_internal hI]; exact foldl_recordEv hI evs

section
variable {L : Linked} {E : EnvSpec} {log : List Event}

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- **A statement step with the frames `stk` beneath is one with none.** -/
theorem restack_stmt {stk : List Frame} (hI : Internal stk) {st : Stmt} {k : Cont} {a : Act} {m : Mem}
    {l : Option Event} {s' : State} (hs : Step L E log (.stmt st k a stk m) l s') (hf : sfragOK st = true) :
    ∃ sv', Step L E log (.stmt st k a [] m) l sv' ∧ s' = up stk sv' := by
  cases hs
  try case nullSeq => (apply Exists.intro; constructor; (apply Step.nullSeq <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullSeqEnd => (apply Exists.intro; constructor; (apply Step.nullSeqEnd <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullEnd => (apply Exists.intro; constructor; (apply Step.nullEnd <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullWhile => (apply Exists.intro; constructor; (apply Step.nullWhile <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullDo => (apply Exists.intro; constructor; (apply Step.nullDo <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullForStep => (apply Exists.intro; constructor; (apply Step.nullForStep <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullFor => (apply Exists.intro; constructor; (apply Step.nullFor <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullStop => (apply Exists.intro; constructor; (apply Step.nullStop <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case exprS => (apply Exists.intro; constructor; (apply Step.exprS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case block => (apply Exists.intro; constructor; (apply Step.block <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case blockUB => (apply Exists.intro; constructor; (apply Step.blockUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initS => (apply Exists.intro; constructor; (apply Step.initS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initAgg => (apply Exists.intro; constructor; (apply Step.initAgg <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initNil => (apply Exists.intro; constructor; (apply Step.initNil <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initStore => (apply Exists.intro; constructor; (apply Step.initStore <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initZero => (apply Exists.intro; constructor; (apply Step.initZero <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initZeroVol => (apply Exists.intro; constructor; (apply Step.initZeroVol <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initZeroVolUB => (apply Exists.intro; constructor; (apply Step.initZeroVolUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initZeroSplit => (apply Exists.intro; constructor; (apply Step.initZeroSplit <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initString => (apply Exists.intro; constructor; (apply Step.initString <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initStoreBF => (apply Exists.intro; constructor; (apply Step.initStoreBF <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initZeroBF => (apply Exists.intro; constructor; (apply Step.initZeroBF <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initZeroBFUB => (apply Exists.intro; constructor; (apply Step.initZeroBFUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initBFV => (apply Exists.intro; constructor; (apply Step.initBFV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initBFIndet => (apply Exists.intro; constructor; (apply Step.initBFIndet <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initBFUB => (apply Exists.intro; constructor; (apply Step.initBFUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initEarly => (apply Exists.intro; constructor; (apply Step.initEarly <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initSlotsEarly => (apply Exists.intro; constructor; (apply Step.initSlotsEarly <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initHoldV => (apply Exists.intro; constructor; (apply Step.initHoldV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initSlotsStep => (apply Exists.intro; constructor; (apply Step.initSlotsStep <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initSlotsHeld => (apply Exists.intro; constructor; (apply Step.initSlotsHeld <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initSlotsHeldBF => (apply Exists.intro; constructor; (apply Step.initSlotsHeldBF <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initSlotsSplit => (apply Exists.intro; constructor; (apply Step.initSlotsSplit <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initSlotsNil => (apply Exists.intro; constructor; (apply Step.initSlotsNil <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case iteS => (apply Exists.intro; constructor; (apply Step.iteS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case whileS => (apply Exists.intro; constructor; (apply Step.whileS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case doS => (apply Exists.intro; constructor; (apply Step.doS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case forS => (apply Exists.intro; constructor; (apply Step.forS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case forNone => (apply Exists.intro; constructor; (apply Step.forNone <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case breakS => (apply Exists.intro; constructor; (apply Step.breakS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case continueS => (apply Exists.intro; constructor; (apply Step.continueS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retNone => (apply Exists.intro; constructor; (apply Step.retNone <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retSome => (apply Exists.intro; constructor; (apply Step.retSome <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case switchS => (apply Exists.intro; constructor; (apply Step.switchS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case labelS => (apply Exists.intro; constructor; (apply Step.labelS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case caseS => (apply Exists.intro; constructor; (apply Step.caseS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case defaultS => (apply Exists.intro; constructor; (apply Step.defaultS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullSwitch => (apply Exists.intro; constructor; (apply Step.nullSwitch <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case gotoLeave => (apply Exists.intro; constructor; (apply Step.gotoLeave <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case gotoS => (apply Exists.intro; constructor; (apply Step.gotoS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case gotoUB => (apply Exists.intro; constructor; (apply Step.gotoUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaBoundS => (apply Exists.intro; constructor; (apply Step.vlaBoundS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaBoundV => (apply Exists.intro; constructor; (apply Step.vlaBoundV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaBoundUB => (apply Exists.intro; constructor; (apply Step.vlaBoundUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaAllocS => (apply Exists.intro; constructor; (apply Step.vlaAllocS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaAllocV => (apply Exists.intro; constructor; (apply Step.vlaAllocV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaAllocUB => (apply Exists.intro; constructor; (apply Step.vlaAllocUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaFreeS => (apply Exists.intro; constructor; (apply Step.vlaFreeS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaExitS => (apply Exists.intro; constructor; (apply Step.vlaExitS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vmDeclS => (apply Exists.intro; constructor; (apply Step.vmDeclS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vmStaticS => (apply Exists.intro; constructor; (apply Step.vmStaticS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case alloca => (apply Exists.intro; constructor; (apply Step.alloca <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case allocaUB => (apply Exists.intro; constructor; (apply Step.allocaUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case exprStep => (apply Exists.intro; constructor; (apply Step.exprStep <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case exprUB => (apply Exists.intro; constructor; (apply Step.exprUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case exprUBSome => (apply Exists.intro; constructor; (apply Step.exprUBSome <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case exprConflictUB => (apply Exists.intro; constructor; (apply Step.exprConflictUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case call => (apply Exists.intro; constructor; (apply Step.call <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case trap => (apply Exists.intro; constructor; (apply Step.trap <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vol => (apply Exists.intro; constructor; (apply Step.vol <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case volUB => (apply Exists.intro; constructor; (apply Step.volUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case atomic => (apply Exists.intro; constructor; (apply Step.atomic <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case atomicVol => (apply Exists.intro; constructor; (apply Step.atomicVol <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case atomicUB => (apply Exists.intro; constructor; (apply Step.atomicUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case atomicVolUB => (apply Exists.intro; constructor; (apply Step.atomicVolUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case atomicHitUB => (apply Exists.intro; constructor; (apply Step.atomicHitUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case atomicUBSome => (apply Exists.intro; constructor; (apply Step.atomicUBSome <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case callUB => (apply Exists.intro; constructor; (apply Step.callUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case callPreUB => (apply Exists.intro; constructor; (apply Step.callPreUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case callPreCompUB => (apply Exists.intro; constructor; (apply Step.callPreCompUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case discardV => (apply Exists.intro; constructor; (apply Step.discardV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case tmpsEnd => (apply Exists.intro; constructor; (apply Step.tmpsEnd <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case discardL => (apply Exists.intro; constructor; (apply Step.discardL <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case iteV => (apply Exists.intro; constructor; (apply Step.iteV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case whileV => (apply Exists.intro; constructor; (apply Step.whileV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case doV => (apply Exists.intro; constructor; (apply Step.doV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case forV => (apply Exists.intro; constructor; (apply Step.forV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case forStepV => (apply Exists.intro; constructor; (apply Step.forStepV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case switchV => (apply Exists.intro; constructor; (apply Step.switchV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case switchSkip => (apply Exists.intro; constructor; (apply Step.switchSkip <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case switchEnterUB => (apply Exists.intro; constructor; (apply Step.switchEnterUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case switchUB => (apply Exists.intro; constructor; (apply Step.switchUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case condUB => (apply Exists.intro; constructor; (apply Step.condUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retV => (apply Exists.intro; constructor; (apply Step.retV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retMissingUB => (apply Exists.intro; constructor; (apply Step.retMissingUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initV => (apply Exists.intro; constructor; (apply Step.initV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initVol => (apply Exists.intro; constructor; (apply Step.initVol <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initUB => (apply Exists.intro; constructor; (apply Step.initUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initVolUB => (apply Exists.intro; constructor; (apply Step.initVolUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initVolCplxUB => (apply Exists.intro; constructor; (apply Step.initVolCplxUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initAggV => (apply Exists.intro; constructor; (apply Step.initAggV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initAggUB => (apply Exists.intro; constructor; (apply Step.initAggUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case exprAggUB => (apply Exists.intro; constructor; (apply Step.exprAggUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retInternal => (apply Exists.intro; constructor; (apply Step.retInternal <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retInternalMem => (apply Exists.intro; constructor; (apply Step.retInternalMem <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retInternalMemMissing => (apply Exists.intro; constructor; (apply Step.retInternalMemMissing <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retIndetUB => (apply Exists.intro; constructor; (apply Step.retIndetUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOut => (apply Exists.intro; constructor; (apply Step.retOut <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutRefused => (apply Exists.intro; constructor; (apply Step.retOutRefused <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutUB => (apply Exists.intro; constructor; (apply Step.retOutUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutShareUB => (apply Exists.intro; constructor; (apply Step.retOutShareUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutMem => (apply Exists.intro; constructor; (apply Step.retOutMem <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutMemRefused => (apply Exists.intro; constructor; (apply Step.retOutMemRefused <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutMemMissing => (apply Exists.intro; constructor; (apply Step.retOutMemMissing <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutMemMissingRefused => (apply Exists.intro; constructor; (apply Step.retOutMemMissingRefused <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutMemMissingShareUB => (apply Exists.intro; constructor; (apply Step.retOutMemMissingShareUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutMemShareUB => (apply Exists.intro; constructor; (apply Step.retOutMemShareUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutMemGone => (apply Exists.intro; constructor; (apply Step.retOutMemGone <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case extRet => (apply Exists.intro; constructor; (apply Step.extRet <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case callIn => (apply Exists.intro; constructor; (apply Step.callIn <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case callInVol => (apply Exists.intro; constructor; (apply Step.callInVol <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case callInUB => (apply Exists.intro; constructor; (apply Step.callInUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case exit => (apply Exists.intro; constructor; (apply Step.exit <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case abort => (apply Exists.intro; constructor; (apply Step.abort <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case envIdle => (apply Exists.intro; constructor; (apply Step.envIdle <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case envStep => (apply Exists.intro; constructor; (apply Step.envStep <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case envBad => (apply Exists.intro; constructor; (apply Step.envBad <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case envPlaceUB => (apply Exists.intro; constructor; (apply Step.envPlaceUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case stmtExprS => (apply Exists.intro; constructor; (apply Step.stmtExprS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case stmtExprUB => (apply Exists.intro; constructor; (apply Step.stmtExprUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case stmtExprEnd => (apply Exists.intro; constructor; (apply Step.stmtExprEnd <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case stmtExprVal => (apply Exists.intro; constructor; (apply Step.stmtExprVal <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case stmtExprLoc => (apply Exists.intro; constructor; (apply Step.stmtExprLoc <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case stmtExprVoid => (apply Exists.intro; constructor; (apply Step.stmtExprVoid <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case gotoInLeave => (apply Exists.intro; constructor; (apply Step.gotoInLeave <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case gotoInS => (apply Exists.intro; constructor; (apply Step.gotoInS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case gotoInUB => (apply Exists.intro; constructor; (apply Step.gotoInUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmS => (apply Exists.intro; constructor; (apply Step.asmS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmNext => (apply Exists.intro; constructor; (apply Step.asmNext <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmEnter => (apply Exists.intro; constructor; (apply Step.asmEnter <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmS0 => (apply Exists.intro; constructor; (apply Step.asmS0 <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmConflictUB => (apply Exists.intro; constructor; (apply Step.asmConflictUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmConflictTmpsUB => (apply Exists.intro; constructor; (apply Step.asmConflictTmpsUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmVolRMWConflictUB => (apply Exists.intro; constructor; (apply Step.asmVolRMWConflictUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmVolRMWConflictTmpsUB => (apply Exists.intro; constructor; (apply Step.asmVolRMWConflictTmpsUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmUB => (apply Exists.intro; constructor; (apply Step.asmUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmS0UB => (apply Exists.intro; constructor; (apply Step.asmS0UB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmPlaceUB => (apply Exists.intro; constructor; (apply Step.asmPlaceUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmS0PlaceUB => (apply Exists.intro; constructor; (apply Step.asmS0PlaceUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmRet => (apply Exists.intro; constructor; (apply Step.asmRet <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmStoreUB => (apply Exists.intro; constructor; (apply Step.asmStoreUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmStep => (apply Exists.intro; constructor; (apply Step.asmStep <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmIdle => (apply Exists.intro; constructor; (apply Step.asmIdle <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmTrap => (apply Exists.intro; constructor; (apply Step.asmTrap <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmBad => (apply Exists.intro; constructor; (apply Step.asmBad <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case emitCons => (apply Exists.intro; constructor; (apply Step.emitCons <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case emitNil => (apply Exists.intro; constructor; (apply Step.emitNil <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case volRMW => (apply Exists.intro; constructor; (apply Step.volRMW <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case volRMWReadConflictUB => (apply Exists.intro; constructor; (apply Step.volRMWReadConflictUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case volRMWUB => (apply Exists.intro; constructor; (apply Step.volRMWUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initIndet => (apply Exists.intro; constructor; (apply Step.initIndet <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initNullptr => (apply Exists.intro; constructor; (apply Step.initNullptr <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initNullptrUB => (apply Exists.intro; constructor; (apply Step.initNullptrUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case pragmaS => (apply Exists.intro; constructor; (apply Step.pragmaS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retNoreturnUB => (apply Exists.intro; constructor; (apply Step.retNoreturnUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case extRetNoreturnUB => (apply Exists.intro; constructor; (apply Step.extRetNoreturnUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmVolUB => (apply Exists.intro; constructor; (apply Step.asmVolUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmRetVolUB => (apply Exists.intro; constructor; (apply Step.asmRetVolUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  all_goals (exfalso; simp [sfragOK] at hf)

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- **An expression step with the frames `stk` beneath is one with none.** -/
theorem restack_expr {stk : List Frame} (hI : Internal stk) {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {m : Mem} {l : Option Event} {s' : State} (hs : Step L E log (.expr e c k a stk m) l s')
    (hf : rfragOK e = true ∧ ECOK c = true) :
    ∃ sv', Step L E log (.expr e c k a [] m) l sv' ∧ s' = up stk sv' := by
  cases hs
  try case nullSeq => (apply Exists.intro; constructor; (apply Step.nullSeq <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullSeqEnd => (apply Exists.intro; constructor; (apply Step.nullSeqEnd <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullEnd => (apply Exists.intro; constructor; (apply Step.nullEnd <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullWhile => (apply Exists.intro; constructor; (apply Step.nullWhile <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullDo => (apply Exists.intro; constructor; (apply Step.nullDo <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullForStep => (apply Exists.intro; constructor; (apply Step.nullForStep <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullFor => (apply Exists.intro; constructor; (apply Step.nullFor <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullStop => (apply Exists.intro; constructor; (apply Step.nullStop <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case exprS => (apply Exists.intro; constructor; (apply Step.exprS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case block => (apply Exists.intro; constructor; (apply Step.block <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case blockUB => (apply Exists.intro; constructor; (apply Step.blockUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initS => (apply Exists.intro; constructor; (apply Step.initS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initAgg => (apply Exists.intro; constructor; (apply Step.initAgg <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initNil => (apply Exists.intro; constructor; (apply Step.initNil <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initStore => (apply Exists.intro; constructor; (apply Step.initStore <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initZero => (apply Exists.intro; constructor; (apply Step.initZero <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initZeroVol => (apply Exists.intro; constructor; (apply Step.initZeroVol <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initZeroVolUB => (apply Exists.intro; constructor; (apply Step.initZeroVolUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initZeroSplit => (apply Exists.intro; constructor; (apply Step.initZeroSplit <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initString => (apply Exists.intro; constructor; (apply Step.initString <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initStoreBF => (apply Exists.intro; constructor; (apply Step.initStoreBF <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initZeroBF => (apply Exists.intro; constructor; (apply Step.initZeroBF <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initZeroBFUB => (apply Exists.intro; constructor; (apply Step.initZeroBFUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initBFV => (apply Exists.intro; constructor; (apply Step.initBFV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initBFIndet => (apply Exists.intro; constructor; (apply Step.initBFIndet <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initBFUB => (apply Exists.intro; constructor; (apply Step.initBFUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initEarly => (apply Exists.intro; constructor; (apply Step.initEarly <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initSlotsEarly => (apply Exists.intro; constructor; (apply Step.initSlotsEarly <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initHoldV => (apply Exists.intro; constructor; (apply Step.initHoldV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initSlotsStep => (apply Exists.intro; constructor; (apply Step.initSlotsStep <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initSlotsHeld => (apply Exists.intro; constructor; (apply Step.initSlotsHeld <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initSlotsHeldBF => (apply Exists.intro; constructor; (apply Step.initSlotsHeldBF <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initSlotsSplit => (apply Exists.intro; constructor; (apply Step.initSlotsSplit <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initSlotsNil => (apply Exists.intro; constructor; (apply Step.initSlotsNil <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case iteS => (apply Exists.intro; constructor; (apply Step.iteS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case whileS => (apply Exists.intro; constructor; (apply Step.whileS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case doS => (apply Exists.intro; constructor; (apply Step.doS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case forS => (apply Exists.intro; constructor; (apply Step.forS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case forNone => (apply Exists.intro; constructor; (apply Step.forNone <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case breakS => (apply Exists.intro; constructor; (apply Step.breakS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case continueS => (apply Exists.intro; constructor; (apply Step.continueS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retNone => (apply Exists.intro; constructor; (apply Step.retNone <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retSome => (apply Exists.intro; constructor; (apply Step.retSome <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case switchS => (apply Exists.intro; constructor; (apply Step.switchS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case labelS => (apply Exists.intro; constructor; (apply Step.labelS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case caseS => (apply Exists.intro; constructor; (apply Step.caseS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case defaultS => (apply Exists.intro; constructor; (apply Step.defaultS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case nullSwitch => (apply Exists.intro; constructor; (apply Step.nullSwitch <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case gotoLeave => (apply Exists.intro; constructor; (apply Step.gotoLeave <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case gotoS => (apply Exists.intro; constructor; (apply Step.gotoS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case gotoUB => (apply Exists.intro; constructor; (apply Step.gotoUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaBoundS => (apply Exists.intro; constructor; (apply Step.vlaBoundS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaBoundV => (apply Exists.intro; constructor; (apply Step.vlaBoundV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaBoundUB => (apply Exists.intro; constructor; (apply Step.vlaBoundUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaAllocS => (apply Exists.intro; constructor; (apply Step.vlaAllocS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaAllocV => (apply Exists.intro; constructor; (apply Step.vlaAllocV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaAllocUB => (apply Exists.intro; constructor; (apply Step.vlaAllocUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaFreeS => (apply Exists.intro; constructor; (apply Step.vlaFreeS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vlaExitS => (apply Exists.intro; constructor; (apply Step.vlaExitS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vmDeclS => (apply Exists.intro; constructor; (apply Step.vmDeclS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vmStaticS => (apply Exists.intro; constructor; (apply Step.vmStaticS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case alloca => (apply Exists.intro; constructor; (apply Step.alloca <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case allocaUB => (apply Exists.intro; constructor; (apply Step.allocaUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case exprStep => (apply Exists.intro; constructor; (apply Step.exprStep <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case exprUB => (apply Exists.intro; constructor; (apply Step.exprUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case exprUBSome => (apply Exists.intro; constructor; (apply Step.exprUBSome <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case exprConflictUB => (apply Exists.intro; constructor; (apply Step.exprConflictUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case call => (apply Exists.intro; constructor; (apply Step.call <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case trap => (apply Exists.intro; constructor; (apply Step.trap <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case vol => (apply Exists.intro; constructor; (apply Step.vol <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case volUB => (apply Exists.intro; constructor; (apply Step.volUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case atomic => (apply Exists.intro; constructor; (apply Step.atomic <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case atomicVol => (apply Exists.intro; constructor; (apply Step.atomicVol <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case atomicUB => (apply Exists.intro; constructor; (apply Step.atomicUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case atomicVolUB => (apply Exists.intro; constructor; (apply Step.atomicVolUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case atomicHitUB => (apply Exists.intro; constructor; (apply Step.atomicHitUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case atomicUBSome => (apply Exists.intro; constructor; (apply Step.atomicUBSome <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case callUB => (apply Exists.intro; constructor; (apply Step.callUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case callPreUB => (apply Exists.intro; constructor; (apply Step.callPreUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case callPreCompUB => (apply Exists.intro; constructor; (apply Step.callPreCompUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case discardV => (apply Exists.intro; constructor; (apply Step.discardV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case tmpsEnd => (apply Exists.intro; constructor; (apply Step.tmpsEnd <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case discardL => (apply Exists.intro; constructor; (apply Step.discardL <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case iteV => (apply Exists.intro; constructor; (apply Step.iteV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case whileV => (apply Exists.intro; constructor; (apply Step.whileV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case doV => (apply Exists.intro; constructor; (apply Step.doV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case forV => (apply Exists.intro; constructor; (apply Step.forV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case forStepV => (apply Exists.intro; constructor; (apply Step.forStepV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case switchV => (apply Exists.intro; constructor; (apply Step.switchV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case switchSkip => (apply Exists.intro; constructor; (apply Step.switchSkip <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case switchEnterUB => (apply Exists.intro; constructor; (apply Step.switchEnterUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case switchUB => (apply Exists.intro; constructor; (apply Step.switchUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case condUB => (apply Exists.intro; constructor; (apply Step.condUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retV => (apply Exists.intro; constructor; (apply Step.retV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retMissingUB => (apply Exists.intro; constructor; (apply Step.retMissingUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initV => (apply Exists.intro; constructor; (apply Step.initV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initVol => (apply Exists.intro; constructor; (apply Step.initVol <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initUB => (apply Exists.intro; constructor; (apply Step.initUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initVolUB => (apply Exists.intro; constructor; (apply Step.initVolUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initVolCplxUB => (apply Exists.intro; constructor; (apply Step.initVolCplxUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initAggV => (apply Exists.intro; constructor; (apply Step.initAggV <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initAggUB => (apply Exists.intro; constructor; (apply Step.initAggUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case exprAggUB => (apply Exists.intro; constructor; (apply Step.exprAggUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retInternal => (apply Exists.intro; constructor; (apply Step.retInternal <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retInternalMem => (apply Exists.intro; constructor; (apply Step.retInternalMem <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retInternalMemMissing => (apply Exists.intro; constructor; (apply Step.retInternalMemMissing <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retIndetUB => (apply Exists.intro; constructor; (apply Step.retIndetUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOut => (apply Exists.intro; constructor; (apply Step.retOut <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutRefused => (apply Exists.intro; constructor; (apply Step.retOutRefused <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutUB => (apply Exists.intro; constructor; (apply Step.retOutUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutShareUB => (apply Exists.intro; constructor; (apply Step.retOutShareUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutMem => (apply Exists.intro; constructor; (apply Step.retOutMem <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutMemRefused => (apply Exists.intro; constructor; (apply Step.retOutMemRefused <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutMemMissing => (apply Exists.intro; constructor; (apply Step.retOutMemMissing <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutMemMissingRefused => (apply Exists.intro; constructor; (apply Step.retOutMemMissingRefused <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutMemMissingShareUB => (apply Exists.intro; constructor; (apply Step.retOutMemMissingShareUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutMemShareUB => (apply Exists.intro; constructor; (apply Step.retOutMemShareUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retOutMemGone => (apply Exists.intro; constructor; (apply Step.retOutMemGone <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case extRet => (apply Exists.intro; constructor; (apply Step.extRet <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case callIn => (apply Exists.intro; constructor; (apply Step.callIn <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case callInVol => (apply Exists.intro; constructor; (apply Step.callInVol <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case callInUB => (apply Exists.intro; constructor; (apply Step.callInUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case exit => (apply Exists.intro; constructor; (apply Step.exit <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case abort => (apply Exists.intro; constructor; (apply Step.abort <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case envIdle => (apply Exists.intro; constructor; (apply Step.envIdle <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case envStep => (apply Exists.intro; constructor; (apply Step.envStep <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case envBad => (apply Exists.intro; constructor; (apply Step.envBad <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case envPlaceUB => (apply Exists.intro; constructor; (apply Step.envPlaceUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case stmtExprS => (apply Exists.intro; constructor; (apply Step.stmtExprS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case stmtExprUB => (apply Exists.intro; constructor; (apply Step.stmtExprUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case stmtExprEnd => (apply Exists.intro; constructor; (apply Step.stmtExprEnd <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case stmtExprVal => (apply Exists.intro; constructor; (apply Step.stmtExprVal <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case stmtExprLoc => (apply Exists.intro; constructor; (apply Step.stmtExprLoc <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case stmtExprVoid => (apply Exists.intro; constructor; (apply Step.stmtExprVoid <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case gotoInLeave => (apply Exists.intro; constructor; (apply Step.gotoInLeave <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case gotoInS => (apply Exists.intro; constructor; (apply Step.gotoInS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case gotoInUB => (apply Exists.intro; constructor; (apply Step.gotoInUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmS => (apply Exists.intro; constructor; (apply Step.asmS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmNext => (apply Exists.intro; constructor; (apply Step.asmNext <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmEnter => (apply Exists.intro; constructor; (apply Step.asmEnter <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmS0 => (apply Exists.intro; constructor; (apply Step.asmS0 <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmConflictUB => (apply Exists.intro; constructor; (apply Step.asmConflictUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmConflictTmpsUB => (apply Exists.intro; constructor; (apply Step.asmConflictTmpsUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmVolRMWConflictUB => (apply Exists.intro; constructor; (apply Step.asmVolRMWConflictUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmVolRMWConflictTmpsUB => (apply Exists.intro; constructor; (apply Step.asmVolRMWConflictTmpsUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmUB => (apply Exists.intro; constructor; (apply Step.asmUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmS0UB => (apply Exists.intro; constructor; (apply Step.asmS0UB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmPlaceUB => (apply Exists.intro; constructor; (apply Step.asmPlaceUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmS0PlaceUB => (apply Exists.intro; constructor; (apply Step.asmS0PlaceUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmRet => (apply Exists.intro; constructor; (apply Step.asmRet <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmStoreUB => (apply Exists.intro; constructor; (apply Step.asmStoreUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmStep => (apply Exists.intro; constructor; (apply Step.asmStep <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmIdle => (apply Exists.intro; constructor; (apply Step.asmIdle <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmTrap => (apply Exists.intro; constructor; (apply Step.asmTrap <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmBad => (apply Exists.intro; constructor; (apply Step.asmBad <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case emitCons => (apply Exists.intro; constructor; (apply Step.emitCons <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case emitNil => (apply Exists.intro; constructor; (apply Step.emitNil <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case volRMW => (apply Exists.intro; constructor; (apply Step.volRMW <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case volRMWReadConflictUB => (apply Exists.intro; constructor; (apply Step.volRMWReadConflictUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case volRMWUB => (apply Exists.intro; constructor; (apply Step.volRMWUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initIndet => (apply Exists.intro; constructor; (apply Step.initIndet <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initNullptr => (apply Exists.intro; constructor; (apply Step.initNullptr <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case initNullptrUB => (apply Exists.intro; constructor; (apply Step.initNullptrUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case pragmaS => (apply Exists.intro; constructor; (apply Step.pragmaS <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case retNoreturnUB => (apply Exists.intro; constructor; (apply Step.retNoreturnUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case extRetNoreturnUB => (apply Exists.intro; constructor; (apply Step.extRetNoreturnUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmVolUB => (apply Exists.intro; constructor; (apply Step.asmVolUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  try case asmRetVolUB => (apply Exists.intro; constructor; (apply Step.asmRetVolUB <;> first | assumption | rfl); first | (simp only [up, recordEv_internal hI, foldl_recordEv hI]; done) | (split <;> rfl) | rfl)
  all_goals (exfalso; first | (simp_all [ECOK]; done) | frag_vac hf.1)

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- **A statement state with no frames that makes a step makes one with
the frames `stk`** (progress: some label and successor). -/
theorem unstack_stmt (stk : List Frame) {st : Stmt} {k : Cont} {a : Act} {m : Mem}
    {l : Option Event} {sv' : State} (hs : Step L E log (.stmt st k a [] m) l sv') :
    ∃ l s', Step L E log (.stmt st k a stk m) l s' := by
  cases hs
  try case nullSeq => (apply Exists.intro; apply Exists.intro; apply Step.nullSeq <;> first | assumption | rfl)
  try case nullSeqEnd => (apply Exists.intro; apply Exists.intro; apply Step.nullSeqEnd <;> first | assumption | rfl)
  try case nullEnd => (apply Exists.intro; apply Exists.intro; apply Step.nullEnd <;> first | assumption | rfl)
  try case nullWhile => (apply Exists.intro; apply Exists.intro; apply Step.nullWhile <;> first | assumption | rfl)
  try case nullDo => (apply Exists.intro; apply Exists.intro; apply Step.nullDo <;> first | assumption | rfl)
  try case nullForStep => (apply Exists.intro; apply Exists.intro; apply Step.nullForStep <;> first | assumption | rfl)
  try case nullFor => (apply Exists.intro; apply Exists.intro; apply Step.nullFor <;> first | assumption | rfl)
  try case nullStop => (apply Exists.intro; apply Exists.intro; apply Step.nullStop <;> first | assumption | rfl)
  try case exprS => (apply Exists.intro; apply Exists.intro; apply Step.exprS <;> first | assumption | rfl)
  try case block => (apply Exists.intro; apply Exists.intro; apply Step.block <;> first | assumption | rfl)
  try case blockUB => (apply Exists.intro; apply Exists.intro; apply Step.blockUB <;> first | assumption | rfl)
  try case initS => (apply Exists.intro; apply Exists.intro; apply Step.initS <;> first | assumption | rfl)
  try case initAgg => (apply Exists.intro; apply Exists.intro; apply Step.initAgg <;> first | assumption | rfl)
  try case initNil => (apply Exists.intro; apply Exists.intro; apply Step.initNil <;> first | assumption | rfl)
  try case initStore => (apply Exists.intro; apply Exists.intro; apply Step.initStore <;> first | assumption | rfl)
  try case initZero => (apply Exists.intro; apply Exists.intro; apply Step.initZero <;> first | assumption | rfl)
  try case initZeroVol => (apply Exists.intro; apply Exists.intro; apply Step.initZeroVol <;> first | assumption | rfl)
  try case initZeroVolUB => (apply Exists.intro; apply Exists.intro; apply Step.initZeroVolUB <;> first | assumption | rfl)
  try case initZeroSplit => (apply Exists.intro; apply Exists.intro; apply Step.initZeroSplit <;> first | assumption | rfl)
  try case initString => (apply Exists.intro; apply Exists.intro; apply Step.initString <;> first | assumption | rfl)
  try case initStoreBF => (apply Exists.intro; apply Exists.intro; apply Step.initStoreBF <;> first | assumption | rfl)
  try case initZeroBF => (apply Exists.intro; apply Exists.intro; apply Step.initZeroBF <;> first | assumption | rfl)
  try case initZeroBFUB => (apply Exists.intro; apply Exists.intro; apply Step.initZeroBFUB <;> first | assumption | rfl)
  try case initBFV => (apply Exists.intro; apply Exists.intro; apply Step.initBFV <;> first | assumption | rfl)
  try case initBFIndet => (apply Exists.intro; apply Exists.intro; apply Step.initBFIndet <;> first | assumption | rfl)
  try case initBFUB => (apply Exists.intro; apply Exists.intro; apply Step.initBFUB <;> first | assumption | rfl)
  try case initEarly => (apply Exists.intro; apply Exists.intro; apply Step.initEarly <;> first | assumption | rfl)
  try case initSlotsEarly => (apply Exists.intro; apply Exists.intro; apply Step.initSlotsEarly <;> first | assumption | rfl)
  try case initHoldV => (apply Exists.intro; apply Exists.intro; apply Step.initHoldV <;> first | assumption | rfl)
  try case initSlotsStep => (apply Exists.intro; apply Exists.intro; apply Step.initSlotsStep <;> first | assumption | rfl)
  try case initSlotsHeld => (apply Exists.intro; apply Exists.intro; apply Step.initSlotsHeld <;> first | assumption | rfl)
  try case initSlotsHeldBF => (apply Exists.intro; apply Exists.intro; apply Step.initSlotsHeldBF <;> first | assumption | rfl)
  try case initSlotsSplit => (apply Exists.intro; apply Exists.intro; apply Step.initSlotsSplit <;> first | assumption | rfl)
  try case initSlotsNil => (apply Exists.intro; apply Exists.intro; apply Step.initSlotsNil <;> first | assumption | rfl)
  try case iteS => (apply Exists.intro; apply Exists.intro; apply Step.iteS <;> first | assumption | rfl)
  try case whileS => (apply Exists.intro; apply Exists.intro; apply Step.whileS <;> first | assumption | rfl)
  try case doS => (apply Exists.intro; apply Exists.intro; apply Step.doS <;> first | assumption | rfl)
  try case forS => (apply Exists.intro; apply Exists.intro; apply Step.forS <;> first | assumption | rfl)
  try case forNone => (apply Exists.intro; apply Exists.intro; apply Step.forNone <;> first | assumption | rfl)
  try case breakS => (apply Exists.intro; apply Exists.intro; apply Step.breakS <;> first | assumption | rfl)
  try case continueS => (apply Exists.intro; apply Exists.intro; apply Step.continueS <;> first | assumption | rfl)
  try case retNone => (apply Exists.intro; apply Exists.intro; apply Step.retNone <;> first | assumption | rfl)
  try case retSome => (apply Exists.intro; apply Exists.intro; apply Step.retSome <;> first | assumption | rfl)
  try case switchS => (apply Exists.intro; apply Exists.intro; apply Step.switchS <;> first | assumption | rfl)
  try case labelS => (apply Exists.intro; apply Exists.intro; apply Step.labelS <;> first | assumption | rfl)
  try case caseS => (apply Exists.intro; apply Exists.intro; apply Step.caseS <;> first | assumption | rfl)
  try case defaultS => (apply Exists.intro; apply Exists.intro; apply Step.defaultS <;> first | assumption | rfl)
  try case nullSwitch => (apply Exists.intro; apply Exists.intro; apply Step.nullSwitch <;> first | assumption | rfl)
  try case gotoLeave => (apply Exists.intro; apply Exists.intro; apply Step.gotoLeave <;> first | assumption | rfl)
  try case gotoS => (apply Exists.intro; apply Exists.intro; apply Step.gotoS <;> first | assumption | rfl)
  try case gotoUB => (apply Exists.intro; apply Exists.intro; apply Step.gotoUB <;> first | assumption | rfl)
  try case vlaBoundS => (apply Exists.intro; apply Exists.intro; apply Step.vlaBoundS <;> first | assumption | rfl)
  try case vlaBoundV => (apply Exists.intro; apply Exists.intro; apply Step.vlaBoundV <;> first | assumption | rfl)
  try case vlaBoundUB => (apply Exists.intro; apply Exists.intro; apply Step.vlaBoundUB <;> first | assumption | rfl)
  try case vlaAllocS => (apply Exists.intro; apply Exists.intro; apply Step.vlaAllocS <;> first | assumption | rfl)
  try case vlaAllocV => (apply Exists.intro; apply Exists.intro; apply Step.vlaAllocV <;> first | assumption | rfl)
  try case vlaAllocUB => (apply Exists.intro; apply Exists.intro; apply Step.vlaAllocUB <;> first | assumption | rfl)
  try case vlaFreeS => (apply Exists.intro; apply Exists.intro; apply Step.vlaFreeS <;> first | assumption | rfl)
  try case vlaExitS => (apply Exists.intro; apply Exists.intro; apply Step.vlaExitS <;> first | assumption | rfl)
  try case vmDeclS => (apply Exists.intro; apply Exists.intro; apply Step.vmDeclS <;> first | assumption | rfl)
  try case vmStaticS => (apply Exists.intro; apply Exists.intro; apply Step.vmStaticS <;> first | assumption | rfl)
  try case alloca => (apply Exists.intro; apply Exists.intro; apply Step.alloca <;> first | assumption | rfl)
  try case allocaUB => (apply Exists.intro; apply Exists.intro; apply Step.allocaUB <;> first | assumption | rfl)
  try case exprStep => (apply Exists.intro; apply Exists.intro; apply Step.exprStep <;> first | assumption | rfl)
  try case exprUB => (apply Exists.intro; apply Exists.intro; apply Step.exprUB <;> first | assumption | rfl)
  try case exprUBSome => (apply Exists.intro; apply Exists.intro; apply Step.exprUBSome <;> first | assumption | rfl)
  try case exprConflictUB => (apply Exists.intro; apply Exists.intro; apply Step.exprConflictUB <;> first | assumption | rfl)
  try case call => (apply Exists.intro; apply Exists.intro; apply Step.call <;> first | assumption | rfl)
  try case trap => (apply Exists.intro; apply Exists.intro; apply Step.trap <;> first | assumption | rfl)
  try case vol => (apply Exists.intro; apply Exists.intro; apply Step.vol <;> first | assumption | rfl)
  try case volUB => (apply Exists.intro; apply Exists.intro; apply Step.volUB <;> first | assumption | rfl)
  try case atomic => (apply Exists.intro; apply Exists.intro; apply Step.atomic <;> first | assumption | rfl)
  try case atomicVol => (apply Exists.intro; apply Exists.intro; apply Step.atomicVol <;> first | assumption | rfl)
  try case atomicUB => (apply Exists.intro; apply Exists.intro; apply Step.atomicUB <;> first | assumption | rfl)
  try case atomicVolUB => (apply Exists.intro; apply Exists.intro; apply Step.atomicVolUB <;> first | assumption | rfl)
  try case atomicHitUB => (apply Exists.intro; apply Exists.intro; apply Step.atomicHitUB <;> first | assumption | rfl)
  try case atomicUBSome => (apply Exists.intro; apply Exists.intro; apply Step.atomicUBSome <;> first | assumption | rfl)
  try case callUB => (apply Exists.intro; apply Exists.intro; apply Step.callUB <;> first | assumption | rfl)
  try case callPreUB => (apply Exists.intro; apply Exists.intro; apply Step.callPreUB <;> first | assumption | rfl)
  try case callPreCompUB => (apply Exists.intro; apply Exists.intro; apply Step.callPreCompUB <;> first | assumption | rfl)
  try case discardV => (apply Exists.intro; apply Exists.intro; apply Step.discardV <;> first | assumption | rfl)
  try case tmpsEnd => (apply Exists.intro; apply Exists.intro; apply Step.tmpsEnd <;> first | assumption | rfl)
  try case discardL => (apply Exists.intro; apply Exists.intro; apply Step.discardL <;> first | assumption | rfl)
  try case iteV => (apply Exists.intro; apply Exists.intro; apply Step.iteV <;> first | assumption | rfl)
  try case whileV => (apply Exists.intro; apply Exists.intro; apply Step.whileV <;> first | assumption | rfl)
  try case doV => (apply Exists.intro; apply Exists.intro; apply Step.doV <;> first | assumption | rfl)
  try case forV => (apply Exists.intro; apply Exists.intro; apply Step.forV <;> first | assumption | rfl)
  try case forStepV => (apply Exists.intro; apply Exists.intro; apply Step.forStepV <;> first | assumption | rfl)
  try case switchV => (apply Exists.intro; apply Exists.intro; apply Step.switchV <;> first | assumption | rfl)
  try case switchSkip => (apply Exists.intro; apply Exists.intro; apply Step.switchSkip <;> first | assumption | rfl)
  try case switchEnterUB => (apply Exists.intro; apply Exists.intro; apply Step.switchEnterUB <;> first | assumption | rfl)
  try case switchUB => (apply Exists.intro; apply Exists.intro; apply Step.switchUB <;> first | assumption | rfl)
  try case condUB => (apply Exists.intro; apply Exists.intro; apply Step.condUB <;> first | assumption | rfl)
  try case retV => (apply Exists.intro; apply Exists.intro; apply Step.retV <;> first | assumption | rfl)
  try case retMissingUB => (apply Exists.intro; apply Exists.intro; apply Step.retMissingUB <;> first | assumption | rfl)
  try case initV => (apply Exists.intro; apply Exists.intro; apply Step.initV <;> first | assumption | rfl)
  try case initVol => (apply Exists.intro; apply Exists.intro; apply Step.initVol <;> first | assumption | rfl)
  try case initUB => (apply Exists.intro; apply Exists.intro; apply Step.initUB <;> first | assumption | rfl)
  try case initVolUB => (apply Exists.intro; apply Exists.intro; apply Step.initVolUB <;> first | assumption | rfl)
  try case initVolCplxUB => (apply Exists.intro; apply Exists.intro; apply Step.initVolCplxUB <;> first | assumption | rfl)
  try case initAggV => (apply Exists.intro; apply Exists.intro; apply Step.initAggV <;> first | assumption | rfl)
  try case initAggUB => (apply Exists.intro; apply Exists.intro; apply Step.initAggUB <;> first | assumption | rfl)
  try case exprAggUB => (apply Exists.intro; apply Exists.intro; apply Step.exprAggUB <;> first | assumption | rfl)
  try case retInternal => (apply Exists.intro; apply Exists.intro; apply Step.retInternal <;> first | assumption | rfl)
  try case retInternalMem => (apply Exists.intro; apply Exists.intro; apply Step.retInternalMem <;> first | assumption | rfl)
  try case retInternalMemMissing => (apply Exists.intro; apply Exists.intro; apply Step.retInternalMemMissing <;> first | assumption | rfl)
  try case retIndetUB => (apply Exists.intro; apply Exists.intro; apply Step.retIndetUB <;> first | assumption | rfl)
  try case retOut => (apply Exists.intro; apply Exists.intro; apply Step.retOut <;> first | assumption | rfl)
  try case retOutRefused => (apply Exists.intro; apply Exists.intro; apply Step.retOutRefused <;> first | assumption | rfl)
  try case retOutUB => (apply Exists.intro; apply Exists.intro; apply Step.retOutUB <;> first | assumption | rfl)
  try case retOutShareUB => (apply Exists.intro; apply Exists.intro; apply Step.retOutShareUB <;> first | assumption | rfl)
  try case retOutMem => (apply Exists.intro; apply Exists.intro; apply Step.retOutMem <;> first | assumption | rfl)
  try case retOutMemRefused => (apply Exists.intro; apply Exists.intro; apply Step.retOutMemRefused <;> first | assumption | rfl)
  try case retOutMemMissing => (apply Exists.intro; apply Exists.intro; apply Step.retOutMemMissing <;> first | assumption | rfl)
  try case retOutMemMissingRefused => (apply Exists.intro; apply Exists.intro; apply Step.retOutMemMissingRefused <;> first | assumption | rfl)
  try case retOutMemMissingShareUB => (apply Exists.intro; apply Exists.intro; apply Step.retOutMemMissingShareUB <;> first | assumption | rfl)
  try case retOutMemShareUB => (apply Exists.intro; apply Exists.intro; apply Step.retOutMemShareUB <;> first | assumption | rfl)
  try case retOutMemGone => (apply Exists.intro; apply Exists.intro; apply Step.retOutMemGone <;> first | assumption | rfl)
  try case extRet => (apply Exists.intro; apply Exists.intro; apply Step.extRet <;> first | assumption | rfl)
  try case callIn => (apply Exists.intro; apply Exists.intro; apply Step.callIn <;> first | assumption | rfl)
  try case callInVol => (apply Exists.intro; apply Exists.intro; apply Step.callInVol <;> first | assumption | rfl)
  try case callInUB => (apply Exists.intro; apply Exists.intro; apply Step.callInUB <;> first | assumption | rfl)
  try case exit => (apply Exists.intro; apply Exists.intro; apply Step.exit <;> first | assumption | rfl)
  try case abort => (apply Exists.intro; apply Exists.intro; apply Step.abort <;> first | assumption | rfl)
  try case envIdle => (apply Exists.intro; apply Exists.intro; apply Step.envIdle <;> first | assumption | rfl)
  try case envStep => (apply Exists.intro; apply Exists.intro; apply Step.envStep <;> first | assumption | rfl)
  try case envBad => (apply Exists.intro; apply Exists.intro; apply Step.envBad <;> first | assumption | rfl)
  try case envPlaceUB => (apply Exists.intro; apply Exists.intro; apply Step.envPlaceUB <;> first | assumption | rfl)
  try case stmtExprS => (apply Exists.intro; apply Exists.intro; apply Step.stmtExprS <;> first | assumption | rfl)
  try case stmtExprUB => (apply Exists.intro; apply Exists.intro; apply Step.stmtExprUB <;> first | assumption | rfl)
  try case stmtExprEnd => (apply Exists.intro; apply Exists.intro; apply Step.stmtExprEnd <;> first | assumption | rfl)
  try case stmtExprVal => (apply Exists.intro; apply Exists.intro; apply Step.stmtExprVal <;> first | assumption | rfl)
  try case stmtExprLoc => (apply Exists.intro; apply Exists.intro; apply Step.stmtExprLoc <;> first | assumption | rfl)
  try case stmtExprVoid => (apply Exists.intro; apply Exists.intro; apply Step.stmtExprVoid <;> first | assumption | rfl)
  try case gotoInLeave => (apply Exists.intro; apply Exists.intro; apply Step.gotoInLeave <;> first | assumption | rfl)
  try case gotoInS => (apply Exists.intro; apply Exists.intro; apply Step.gotoInS <;> first | assumption | rfl)
  try case gotoInUB => (apply Exists.intro; apply Exists.intro; apply Step.gotoInUB <;> first | assumption | rfl)
  try case asmS => (apply Exists.intro; apply Exists.intro; apply Step.asmS <;> first | assumption | rfl)
  try case asmNext => (apply Exists.intro; apply Exists.intro; apply Step.asmNext <;> first | assumption | rfl)
  try case asmEnter => (apply Exists.intro; apply Exists.intro; apply Step.asmEnter <;> first | assumption | rfl)
  try case asmS0 => (apply Exists.intro; apply Exists.intro; apply Step.asmS0 <;> first | assumption | rfl)
  try case asmConflictUB => (apply Exists.intro; apply Exists.intro; apply Step.asmConflictUB <;> first | assumption | rfl)
  try case asmConflictTmpsUB => (apply Exists.intro; apply Exists.intro; apply Step.asmConflictTmpsUB <;> first | assumption | rfl)
  try case asmVolRMWConflictUB => (apply Exists.intro; apply Exists.intro; apply Step.asmVolRMWConflictUB <;> first | assumption | rfl)
  try case asmVolRMWConflictTmpsUB => (apply Exists.intro; apply Exists.intro; apply Step.asmVolRMWConflictTmpsUB <;> first | assumption | rfl)
  try case asmUB => (apply Exists.intro; apply Exists.intro; apply Step.asmUB <;> first | assumption | rfl)
  try case asmS0UB => (apply Exists.intro; apply Exists.intro; apply Step.asmS0UB <;> first | assumption | rfl)
  try case asmPlaceUB => (apply Exists.intro; apply Exists.intro; apply Step.asmPlaceUB <;> first | assumption | rfl)
  try case asmS0PlaceUB => (apply Exists.intro; apply Exists.intro; apply Step.asmS0PlaceUB <;> first | assumption | rfl)
  try case asmRet => (apply Exists.intro; apply Exists.intro; apply Step.asmRet <;> first | assumption | rfl)
  try case asmStoreUB => (apply Exists.intro; apply Exists.intro; apply Step.asmStoreUB <;> first | assumption | rfl)
  try case asmStep => (apply Exists.intro; apply Exists.intro; apply Step.asmStep <;> first | assumption | rfl)
  try case asmIdle => (apply Exists.intro; apply Exists.intro; apply Step.asmIdle <;> first | assumption | rfl)
  try case asmTrap => (apply Exists.intro; apply Exists.intro; apply Step.asmTrap <;> first | assumption | rfl)
  try case asmBad => (apply Exists.intro; apply Exists.intro; apply Step.asmBad <;> first | assumption | rfl)
  try case emitCons => (apply Exists.intro; apply Exists.intro; apply Step.emitCons <;> first | assumption | rfl)
  try case emitNil => (apply Exists.intro; apply Exists.intro; apply Step.emitNil <;> first | assumption | rfl)
  try case volRMW => (apply Exists.intro; apply Exists.intro; apply Step.volRMW <;> first | assumption | rfl)
  try case volRMWReadConflictUB => (apply Exists.intro; apply Exists.intro; apply Step.volRMWReadConflictUB <;> first | assumption | rfl)
  try case volRMWUB => (apply Exists.intro; apply Exists.intro; apply Step.volRMWUB <;> first | assumption | rfl)
  try case initIndet => (apply Exists.intro; apply Exists.intro; apply Step.initIndet <;> first | assumption | rfl)
  try case initNullptr => (apply Exists.intro; apply Exists.intro; apply Step.initNullptr <;> first | assumption | rfl)
  try case initNullptrUB => (apply Exists.intro; apply Exists.intro; apply Step.initNullptrUB <;> first | assumption | rfl)
  try case pragmaS => (apply Exists.intro; apply Exists.intro; apply Step.pragmaS <;> first | assumption | rfl)
  try case retNoreturnUB => (apply Exists.intro; apply Exists.intro; apply Step.retNoreturnUB <;> first | assumption | rfl)
  try case extRetNoreturnUB => (apply Exists.intro; apply Exists.intro; apply Step.extRetNoreturnUB <;> first | assumption | rfl)
  try case asmVolUB => (apply Exists.intro; apply Exists.intro; apply Step.asmVolUB <;> first | assumption | rfl)
  try case asmRetVolUB => (apply Exists.intro; apply Exists.intro; apply Step.asmRetVolUB <;> first | assumption | rfl)

set_option maxHeartbeats 4000000 in
set_option linter.unusedSimpArgs false in
/-- **An expression state with no frames that makes a step makes one with
the frames `stk`** (progress: some label and successor). -/
theorem unstack_expr (stk : List Frame) {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {m : Mem} {l : Option Event} {sv' : State} (hs : Step L E log (.expr e c k a [] m) l sv')
    (hf : rfragOK e = true ∧ ECOK c = true) :
    ∃ l s', Step L E log (.expr e c k a stk m) l s' := by
  cases hs
  try case nullSeq => (apply Exists.intro; apply Exists.intro; apply Step.nullSeq <;> first | assumption | rfl)
  try case nullSeqEnd => (apply Exists.intro; apply Exists.intro; apply Step.nullSeqEnd <;> first | assumption | rfl)
  try case nullEnd => (apply Exists.intro; apply Exists.intro; apply Step.nullEnd <;> first | assumption | rfl)
  try case nullWhile => (apply Exists.intro; apply Exists.intro; apply Step.nullWhile <;> first | assumption | rfl)
  try case nullDo => (apply Exists.intro; apply Exists.intro; apply Step.nullDo <;> first | assumption | rfl)
  try case nullForStep => (apply Exists.intro; apply Exists.intro; apply Step.nullForStep <;> first | assumption | rfl)
  try case nullFor => (apply Exists.intro; apply Exists.intro; apply Step.nullFor <;> first | assumption | rfl)
  try case nullStop => (apply Exists.intro; apply Exists.intro; apply Step.nullStop <;> first | assumption | rfl)
  try case exprS => (apply Exists.intro; apply Exists.intro; apply Step.exprS <;> first | assumption | rfl)
  try case block => (apply Exists.intro; apply Exists.intro; apply Step.block <;> first | assumption | rfl)
  try case blockUB => (apply Exists.intro; apply Exists.intro; apply Step.blockUB <;> first | assumption | rfl)
  try case initS => (apply Exists.intro; apply Exists.intro; apply Step.initS <;> first | assumption | rfl)
  try case initAgg => (apply Exists.intro; apply Exists.intro; apply Step.initAgg <;> first | assumption | rfl)
  try case initNil => (apply Exists.intro; apply Exists.intro; apply Step.initNil <;> first | assumption | rfl)
  try case initStore => (apply Exists.intro; apply Exists.intro; apply Step.initStore <;> first | assumption | rfl)
  try case initZero => (apply Exists.intro; apply Exists.intro; apply Step.initZero <;> first | assumption | rfl)
  try case initZeroVol => (apply Exists.intro; apply Exists.intro; apply Step.initZeroVol <;> first | assumption | rfl)
  try case initZeroVolUB => (apply Exists.intro; apply Exists.intro; apply Step.initZeroVolUB <;> first | assumption | rfl)
  try case initZeroSplit => (apply Exists.intro; apply Exists.intro; apply Step.initZeroSplit <;> first | assumption | rfl)
  try case initString => (apply Exists.intro; apply Exists.intro; apply Step.initString <;> first | assumption | rfl)
  try case initStoreBF => (apply Exists.intro; apply Exists.intro; apply Step.initStoreBF <;> first | assumption | rfl)
  try case initZeroBF => (apply Exists.intro; apply Exists.intro; apply Step.initZeroBF <;> first | assumption | rfl)
  try case initZeroBFUB => (apply Exists.intro; apply Exists.intro; apply Step.initZeroBFUB <;> first | assumption | rfl)
  try case initBFV => (apply Exists.intro; apply Exists.intro; apply Step.initBFV <;> first | assumption | rfl)
  try case initBFIndet => (apply Exists.intro; apply Exists.intro; apply Step.initBFIndet <;> first | assumption | rfl)
  try case initBFUB => (apply Exists.intro; apply Exists.intro; apply Step.initBFUB <;> first | assumption | rfl)
  try case initEarly => (apply Exists.intro; apply Exists.intro; apply Step.initEarly <;> first | assumption | rfl)
  try case initSlotsEarly => (apply Exists.intro; apply Exists.intro; apply Step.initSlotsEarly <;> first | assumption | rfl)
  try case initHoldV => (apply Exists.intro; apply Exists.intro; apply Step.initHoldV <;> first | assumption | rfl)
  try case initSlotsStep => (apply Exists.intro; apply Exists.intro; apply Step.initSlotsStep <;> first | assumption | rfl)
  try case initSlotsHeld => (apply Exists.intro; apply Exists.intro; apply Step.initSlotsHeld <;> first | assumption | rfl)
  try case initSlotsHeldBF => (apply Exists.intro; apply Exists.intro; apply Step.initSlotsHeldBF <;> first | assumption | rfl)
  try case initSlotsSplit => (apply Exists.intro; apply Exists.intro; apply Step.initSlotsSplit <;> first | assumption | rfl)
  try case initSlotsNil => (apply Exists.intro; apply Exists.intro; apply Step.initSlotsNil <;> first | assumption | rfl)
  try case iteS => (apply Exists.intro; apply Exists.intro; apply Step.iteS <;> first | assumption | rfl)
  try case whileS => (apply Exists.intro; apply Exists.intro; apply Step.whileS <;> first | assumption | rfl)
  try case doS => (apply Exists.intro; apply Exists.intro; apply Step.doS <;> first | assumption | rfl)
  try case forS => (apply Exists.intro; apply Exists.intro; apply Step.forS <;> first | assumption | rfl)
  try case forNone => (apply Exists.intro; apply Exists.intro; apply Step.forNone <;> first | assumption | rfl)
  try case breakS => (apply Exists.intro; apply Exists.intro; apply Step.breakS <;> first | assumption | rfl)
  try case continueS => (apply Exists.intro; apply Exists.intro; apply Step.continueS <;> first | assumption | rfl)
  try case retNone => (apply Exists.intro; apply Exists.intro; apply Step.retNone <;> first | assumption | rfl)
  try case retSome => (apply Exists.intro; apply Exists.intro; apply Step.retSome <;> first | assumption | rfl)
  try case switchS => (apply Exists.intro; apply Exists.intro; apply Step.switchS <;> first | assumption | rfl)
  try case labelS => (apply Exists.intro; apply Exists.intro; apply Step.labelS <;> first | assumption | rfl)
  try case caseS => (apply Exists.intro; apply Exists.intro; apply Step.caseS <;> first | assumption | rfl)
  try case defaultS => (apply Exists.intro; apply Exists.intro; apply Step.defaultS <;> first | assumption | rfl)
  try case nullSwitch => (apply Exists.intro; apply Exists.intro; apply Step.nullSwitch <;> first | assumption | rfl)
  try case gotoLeave => (apply Exists.intro; apply Exists.intro; apply Step.gotoLeave <;> first | assumption | rfl)
  try case gotoS => (apply Exists.intro; apply Exists.intro; apply Step.gotoS <;> first | assumption | rfl)
  try case gotoUB => (apply Exists.intro; apply Exists.intro; apply Step.gotoUB <;> first | assumption | rfl)
  try case vlaBoundS => (apply Exists.intro; apply Exists.intro; apply Step.vlaBoundS <;> first | assumption | rfl)
  try case vlaBoundV => (apply Exists.intro; apply Exists.intro; apply Step.vlaBoundV <;> first | assumption | rfl)
  try case vlaBoundUB => (apply Exists.intro; apply Exists.intro; apply Step.vlaBoundUB <;> first | assumption | rfl)
  try case vlaAllocS => (apply Exists.intro; apply Exists.intro; apply Step.vlaAllocS <;> first | assumption | rfl)
  try case vlaAllocV => (apply Exists.intro; apply Exists.intro; apply Step.vlaAllocV <;> first | assumption | rfl)
  try case vlaAllocUB => (apply Exists.intro; apply Exists.intro; apply Step.vlaAllocUB <;> first | assumption | rfl)
  try case vlaFreeS => (apply Exists.intro; apply Exists.intro; apply Step.vlaFreeS <;> first | assumption | rfl)
  try case vlaExitS => (apply Exists.intro; apply Exists.intro; apply Step.vlaExitS <;> first | assumption | rfl)
  try case vmDeclS => (apply Exists.intro; apply Exists.intro; apply Step.vmDeclS <;> first | assumption | rfl)
  try case vmStaticS => (apply Exists.intro; apply Exists.intro; apply Step.vmStaticS <;> first | assumption | rfl)
  try case alloca => (apply Exists.intro; apply Exists.intro; apply Step.alloca <;> first | assumption | rfl)
  try case allocaUB => (apply Exists.intro; apply Exists.intro; apply Step.allocaUB <;> first | assumption | rfl)
  try case exprStep => (apply Exists.intro; apply Exists.intro; apply Step.exprStep <;> first | assumption | rfl)
  try case exprUB => (apply Exists.intro; apply Exists.intro; apply Step.exprUB <;> first | assumption | rfl)
  try case exprUBSome => (apply Exists.intro; apply Exists.intro; apply Step.exprUBSome <;> first | assumption | rfl)
  try case exprConflictUB => (apply Exists.intro; apply Exists.intro; apply Step.exprConflictUB <;> first | assumption | rfl)
  try case call => (apply Exists.intro; apply Exists.intro; apply Step.call <;> first | assumption | rfl)
  try case trap => (apply Exists.intro; apply Exists.intro; apply Step.trap <;> first | assumption | rfl)
  try case vol => (apply Exists.intro; apply Exists.intro; apply Step.vol <;> first | assumption | rfl)
  try case volUB => (apply Exists.intro; apply Exists.intro; apply Step.volUB <;> first | assumption | rfl)
  try case atomic => (apply Exists.intro; apply Exists.intro; apply Step.atomic <;> first | assumption | rfl)
  try case atomicVol => (apply Exists.intro; apply Exists.intro; apply Step.atomicVol <;> first | assumption | rfl)
  try case atomicUB => (apply Exists.intro; apply Exists.intro; apply Step.atomicUB <;> first | assumption | rfl)
  try case atomicVolUB => (apply Exists.intro; apply Exists.intro; apply Step.atomicVolUB <;> first | assumption | rfl)
  try case atomicHitUB => (apply Exists.intro; apply Exists.intro; apply Step.atomicHitUB <;> first | assumption | rfl)
  try case atomicUBSome => (apply Exists.intro; apply Exists.intro; apply Step.atomicUBSome <;> first | assumption | rfl)
  try case callUB => (apply Exists.intro; apply Exists.intro; apply Step.callUB <;> first | assumption | rfl)
  try case callPreUB => (apply Exists.intro; apply Exists.intro; apply Step.callPreUB <;> first | assumption | rfl)
  try case callPreCompUB => (apply Exists.intro; apply Exists.intro; apply Step.callPreCompUB <;> first | assumption | rfl)
  try case discardV => (apply Exists.intro; apply Exists.intro; apply Step.discardV <;> first | assumption | rfl)
  try case tmpsEnd => (apply Exists.intro; apply Exists.intro; apply Step.tmpsEnd <;> first | assumption | rfl)
  try case discardL => (apply Exists.intro; apply Exists.intro; apply Step.discardL <;> first | assumption | rfl)
  try case iteV => (apply Exists.intro; apply Exists.intro; apply Step.iteV <;> first | assumption | rfl)
  try case whileV => (apply Exists.intro; apply Exists.intro; apply Step.whileV <;> first | assumption | rfl)
  try case doV => (apply Exists.intro; apply Exists.intro; apply Step.doV <;> first | assumption | rfl)
  try case forV => (apply Exists.intro; apply Exists.intro; apply Step.forV <;> first | assumption | rfl)
  try case forStepV => (apply Exists.intro; apply Exists.intro; apply Step.forStepV <;> first | assumption | rfl)
  try case switchV => (apply Exists.intro; apply Exists.intro; apply Step.switchV <;> first | assumption | rfl)
  try case switchSkip => (apply Exists.intro; apply Exists.intro; apply Step.switchSkip <;> first | assumption | rfl)
  try case switchEnterUB => (apply Exists.intro; apply Exists.intro; apply Step.switchEnterUB <;> first | assumption | rfl)
  try case switchUB => (apply Exists.intro; apply Exists.intro; apply Step.switchUB <;> first | assumption | rfl)
  try case condUB => (apply Exists.intro; apply Exists.intro; apply Step.condUB <;> first | assumption | rfl)
  try case retV => (apply Exists.intro; apply Exists.intro; apply Step.retV <;> first | assumption | rfl)
  try case retMissingUB => (apply Exists.intro; apply Exists.intro; apply Step.retMissingUB <;> first | assumption | rfl)
  try case initV => (apply Exists.intro; apply Exists.intro; apply Step.initV <;> first | assumption | rfl)
  try case initVol => (apply Exists.intro; apply Exists.intro; apply Step.initVol <;> first | assumption | rfl)
  try case initUB => (apply Exists.intro; apply Exists.intro; apply Step.initUB <;> first | assumption | rfl)
  try case initVolUB => (apply Exists.intro; apply Exists.intro; apply Step.initVolUB <;> first | assumption | rfl)
  try case initVolCplxUB => (apply Exists.intro; apply Exists.intro; apply Step.initVolCplxUB <;> first | assumption | rfl)
  try case initAggV => (apply Exists.intro; apply Exists.intro; apply Step.initAggV <;> first | assumption | rfl)
  try case initAggUB => (apply Exists.intro; apply Exists.intro; apply Step.initAggUB <;> first | assumption | rfl)
  try case exprAggUB => (apply Exists.intro; apply Exists.intro; apply Step.exprAggUB <;> first | assumption | rfl)
  try case retInternal => (apply Exists.intro; apply Exists.intro; apply Step.retInternal <;> first | assumption | rfl)
  try case retInternalMem => (apply Exists.intro; apply Exists.intro; apply Step.retInternalMem <;> first | assumption | rfl)
  try case retInternalMemMissing => (apply Exists.intro; apply Exists.intro; apply Step.retInternalMemMissing <;> first | assumption | rfl)
  try case retIndetUB => (apply Exists.intro; apply Exists.intro; apply Step.retIndetUB <;> first | assumption | rfl)
  try case retOut => (apply Exists.intro; apply Exists.intro; apply Step.retOut <;> first | assumption | rfl)
  try case retOutRefused => (apply Exists.intro; apply Exists.intro; apply Step.retOutRefused <;> first | assumption | rfl)
  try case retOutUB => (apply Exists.intro; apply Exists.intro; apply Step.retOutUB <;> first | assumption | rfl)
  try case retOutShareUB => (apply Exists.intro; apply Exists.intro; apply Step.retOutShareUB <;> first | assumption | rfl)
  try case retOutMem => (apply Exists.intro; apply Exists.intro; apply Step.retOutMem <;> first | assumption | rfl)
  try case retOutMemRefused => (apply Exists.intro; apply Exists.intro; apply Step.retOutMemRefused <;> first | assumption | rfl)
  try case retOutMemMissing => (apply Exists.intro; apply Exists.intro; apply Step.retOutMemMissing <;> first | assumption | rfl)
  try case retOutMemMissingRefused => (apply Exists.intro; apply Exists.intro; apply Step.retOutMemMissingRefused <;> first | assumption | rfl)
  try case retOutMemMissingShareUB => (apply Exists.intro; apply Exists.intro; apply Step.retOutMemMissingShareUB <;> first | assumption | rfl)
  try case retOutMemShareUB => (apply Exists.intro; apply Exists.intro; apply Step.retOutMemShareUB <;> first | assumption | rfl)
  try case retOutMemGone => (apply Exists.intro; apply Exists.intro; apply Step.retOutMemGone <;> first | assumption | rfl)
  try case extRet => (apply Exists.intro; apply Exists.intro; apply Step.extRet <;> first | assumption | rfl)
  try case callIn => (apply Exists.intro; apply Exists.intro; apply Step.callIn <;> first | assumption | rfl)
  try case callInVol => (apply Exists.intro; apply Exists.intro; apply Step.callInVol <;> first | assumption | rfl)
  try case callInUB => (apply Exists.intro; apply Exists.intro; apply Step.callInUB <;> first | assumption | rfl)
  try case exit => (apply Exists.intro; apply Exists.intro; apply Step.exit <;> first | assumption | rfl)
  try case abort => (apply Exists.intro; apply Exists.intro; apply Step.abort <;> first | assumption | rfl)
  try case envIdle => (apply Exists.intro; apply Exists.intro; apply Step.envIdle <;> first | assumption | rfl)
  try case envStep => (apply Exists.intro; apply Exists.intro; apply Step.envStep <;> first | assumption | rfl)
  try case envBad => (apply Exists.intro; apply Exists.intro; apply Step.envBad <;> first | assumption | rfl)
  try case envPlaceUB => (apply Exists.intro; apply Exists.intro; apply Step.envPlaceUB <;> first | assumption | rfl)
  try case stmtExprS => (apply Exists.intro; apply Exists.intro; apply Step.stmtExprS <;> first | assumption | rfl)
  try case stmtExprUB => (apply Exists.intro; apply Exists.intro; apply Step.stmtExprUB <;> first | assumption | rfl)
  try case stmtExprEnd => (apply Exists.intro; apply Exists.intro; apply Step.stmtExprEnd <;> first | assumption | rfl)
  try case stmtExprVal => (apply Exists.intro; apply Exists.intro; apply Step.stmtExprVal <;> first | assumption | rfl)
  try case stmtExprLoc => (apply Exists.intro; apply Exists.intro; apply Step.stmtExprLoc <;> first | assumption | rfl)
  try case stmtExprVoid => (apply Exists.intro; apply Exists.intro; apply Step.stmtExprVoid <;> first | assumption | rfl)
  try case gotoInLeave => (apply Exists.intro; apply Exists.intro; apply Step.gotoInLeave <;> first | assumption | rfl)
  try case gotoInS => (apply Exists.intro; apply Exists.intro; apply Step.gotoInS <;> first | assumption | rfl)
  try case gotoInUB => (apply Exists.intro; apply Exists.intro; apply Step.gotoInUB <;> first | assumption | rfl)
  try case asmS => (apply Exists.intro; apply Exists.intro; apply Step.asmS <;> first | assumption | rfl)
  try case asmNext => (apply Exists.intro; apply Exists.intro; apply Step.asmNext <;> first | assumption | rfl)
  try case asmEnter => (apply Exists.intro; apply Exists.intro; apply Step.asmEnter <;> first | assumption | rfl)
  try case asmS0 => (apply Exists.intro; apply Exists.intro; apply Step.asmS0 <;> first | assumption | rfl)
  try case asmConflictUB => (apply Exists.intro; apply Exists.intro; apply Step.asmConflictUB <;> first | assumption | rfl)
  try case asmConflictTmpsUB => (apply Exists.intro; apply Exists.intro; apply Step.asmConflictTmpsUB <;> first | assumption | rfl)
  try case asmVolRMWConflictUB => (apply Exists.intro; apply Exists.intro; apply Step.asmVolRMWConflictUB <;> first | assumption | rfl)
  try case asmVolRMWConflictTmpsUB => (apply Exists.intro; apply Exists.intro; apply Step.asmVolRMWConflictTmpsUB <;> first | assumption | rfl)
  try case asmUB => (apply Exists.intro; apply Exists.intro; apply Step.asmUB <;> first | assumption | rfl)
  try case asmS0UB => (apply Exists.intro; apply Exists.intro; apply Step.asmS0UB <;> first | assumption | rfl)
  try case asmPlaceUB => (apply Exists.intro; apply Exists.intro; apply Step.asmPlaceUB <;> first | assumption | rfl)
  try case asmS0PlaceUB => (apply Exists.intro; apply Exists.intro; apply Step.asmS0PlaceUB <;> first | assumption | rfl)
  try case asmRet => (apply Exists.intro; apply Exists.intro; apply Step.asmRet <;> first | assumption | rfl)
  try case asmStoreUB => (apply Exists.intro; apply Exists.intro; apply Step.asmStoreUB <;> first | assumption | rfl)
  try case asmStep => (apply Exists.intro; apply Exists.intro; apply Step.asmStep <;> first | assumption | rfl)
  try case asmIdle => (apply Exists.intro; apply Exists.intro; apply Step.asmIdle <;> first | assumption | rfl)
  try case asmTrap => (apply Exists.intro; apply Exists.intro; apply Step.asmTrap <;> first | assumption | rfl)
  try case asmBad => (apply Exists.intro; apply Exists.intro; apply Step.asmBad <;> first | assumption | rfl)
  try case emitCons => (apply Exists.intro; apply Exists.intro; apply Step.emitCons <;> first | assumption | rfl)
  try case emitNil => (apply Exists.intro; apply Exists.intro; apply Step.emitNil <;> first | assumption | rfl)
  try case volRMW => (apply Exists.intro; apply Exists.intro; apply Step.volRMW <;> first | assumption | rfl)
  try case volRMWReadConflictUB => (apply Exists.intro; apply Exists.intro; apply Step.volRMWReadConflictUB <;> first | assumption | rfl)
  try case volRMWUB => (apply Exists.intro; apply Exists.intro; apply Step.volRMWUB <;> first | assumption | rfl)
  try case initIndet => (apply Exists.intro; apply Exists.intro; apply Step.initIndet <;> first | assumption | rfl)
  try case initNullptr => (apply Exists.intro; apply Exists.intro; apply Step.initNullptr <;> first | assumption | rfl)
  try case initNullptrUB => (apply Exists.intro; apply Exists.intro; apply Step.initNullptrUB <;> first | assumption | rfl)
  try case pragmaS => (apply Exists.intro; apply Exists.intro; apply Step.pragmaS <;> first | assumption | rfl)
  try case retNoreturnUB => (apply Exists.intro; apply Exists.intro; apply Step.retNoreturnUB <;> first | assumption | rfl)
  try case extRetNoreturnUB => (apply Exists.intro; apply Exists.intro; apply Step.extRetNoreturnUB <;> first | assumption | rfl)
  try case asmVolUB => (apply Exists.intro; apply Exists.intro; apply Step.asmVolUB <;> first | assumption | rfl)
  try case asmRetVolUB => (apply Exists.intro; apply Exists.intro; apply Step.asmRetVolUB <;> first | assumption | rfl)

  all_goals (exfalso; first | (simp_all [ECOK]; done) | frag_vac hf.1)
end

/-! ### Along a run -/

section
variable {L : Linked} {E : EnvSpec}

/-- A configuration against another with the frames beneath its
activation replaced by `stk` (`up`): the same trace, the same state but
for those frames. Used with no frames on the right (`reach_restack`). -/
def RestackR (stk : List Frame) (c cv : State × List Event) : Prop := c.2 = cv.2 ∧ c.1 = up stk cv.1

/-- **A derivation with no frames is one with the frames `stk`**: from a
derivation with no waiting state, ending at statement, expression or
return states, whose invariant states (`I`, the states it steps from) are
of the fragment (`SFragS`) and either have no frames or make no step, one
of each configuration that is the same but for the internal frames
`stk`. A return to no frame goes on to no derivation (`view_ret_dead`). -/
theorem reach_restack {stk : List Frame} (hI : Internal stk) {I W Q : State × List Event → Prop}
    (hW : ∀ c, ¬ W c) (hQ : ∀ c, Q c → LiveSt c.1)
    (hIf : ∀ c, I c → SFragS c.1 ∧ (stkOf c.1 = some [] ∨ ∀ l s', ¬ Step L E c.2 c.1 l s'))
    {cv : State × List Event} (h : Reach (openLTS L E) I W Q cv) :
    ∀ c, RestackR stk c cv →
      Reach (openLTS L E) (Lift (RestackR stk) I) (Lift (RestackR stk) W) (Lift (RestackR stk) Q) c := by
  refine Reach.sim (RestackR stk) (fun _ _ _ hw => hW _ hw) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · rintro ⟨c₁, t⟩ ⟨cv₁, tv⟩ ⟨-, e⟩ hu; simp only at e; subst e
    cases cv₁ <;> simp_all [openLTS, up]
  · rintro ⟨c₁, t⟩ ⟨cv₁, tv⟩ ⟨-, e⟩ hu; simp only at e; subst e
    cases cv₁ <;> simp_all [openLTS, up]
  · rintro ⟨c₁, t⟩ ⟨cv₁, tv⟩ ⟨-, e⟩ hu; simp only at e; subst e
    cases cv₁ <;> simp_all [openLTS, up]
  · rintro ⟨c₁, t⟩ ⟨cv₁, tv⟩ ⟨-, e⟩ hu; simp only at e; subst e
    cases cv₁ <;> simp_all [openLTS, up]
  · rintro ⟨c₁, t⟩ ⟨cv₁, tv⟩ ⟨-, e⟩ hu; simp only at e; subst e
    cases cv₁ <;> simp_all [openLTS, up]
  · intro c hq hu
    have e := hQ c hq; obtain ⟨c₁, t⟩ := c; simp only [openLTS] at hu e; split at hu <;> simp_all [LiveSt]
  · rintro ⟨c₁, t⟩ ⟨cv₁, tv⟩ ⟨e₁, e₂⟩ hi hall _ hex; simp only at e₁ e₂; subst e₁ e₂
    obtain ⟨hf, hst | hns⟩ := hIf _ hi
    · cases cv₁ with
      | stmt st k a stk₀ m =>
        simp only [stkOf, Option.some.injEq] at hst; subst hst
        obtain ⟨l, sv', hs⟩ := hex
        obtain ⟨l', s', hs'⟩ := unstack_stmt stk hs.1
        exact ⟨l', (s', _), hs', rfl⟩
      | expr e c k a stk₀ m =>
        simp only [stkOf, Option.some.injEq] at hst; subst hst
        obtain ⟨l, sv', hs⟩ := hex
        obtain ⟨l', s', hs'⟩ := unstack_expr stk hs.1 ⟨hf.1, hf.2.1⟩
        exact ⟨l', (s', _), hs', rfl⟩
      | ret v k a stk₀ m =>
        simp only [stkOf, Option.some.injEq] at hst; subst hst
        exact (view_ret_dead hW hQ hall hex).elim
      | _ => simp [stkOf] at hst
    · obtain ⟨l, sv', hs⟩ := hex; exact (hns _ _ hs.1).elim
  · rintro ⟨c₁, t⟩ ⟨cv₁, tv⟩ l ⟨c₁', t'⟩ ⟨e₁, e₂⟩ hi hall _ hex ⟨hs, et⟩
    simp only at e₁ e₂ hs et; subst e₁ e₂ et
    obtain ⟨hf, hst | hns⟩ := hIf _ hi
    · cases cv₁ with
      | stmt st k a stk₀ m =>
        simp only [stkOf, Option.some.injEq] at hst; subst hst
        obtain ⟨sv', hsv, e⟩ := restack_stmt hI hs hf.1
        exact ⟨(sv', _), ⟨hsv, rfl⟩, rfl, e⟩
      | expr e c k a stk₀ m =>
        simp only [stkOf, Option.some.injEq] at hst; subst hst
        obtain ⟨sv', hsv, e⟩ := restack_expr hI hs ⟨hf.1, hf.2.1⟩
        exact ⟨(sv', _), ⟨hsv, rfl⟩, rfl, e⟩
      | ret v k a stk₀ m =>
        simp only [stkOf, Option.some.injEq] at hst; subst hst
        exact (view_ret_dead hW hQ hall hex).elim
      | _ => simp [stkOf] at hst
    · obtain ⟨l₀, sv', hs₀⟩ := hex; exact (hns _ _ hs₀.1).elim

end

/-! ### A leaf's entry with no frames -/

section
open VerifiedCC.Proof.Progress (UnitsAt SInvAt MemOKAt enter_fun entryS_of_noVol JInv RInv)
open VerifiedCC.Proof.CStep (actShape_bindParams params_decls' actShape_start)

/-- **The invariants at a function's entry with no frames**: `SInvAt`
(`enter_fun`, at the entry statement, the body itself for a function
with no volatile parameter) and `PInv`, from the caller's memory and
arguments that fit the parameters (`ArgsFit`, `bindParams_args`). -/
theorem entry_inv_nil {fl vo va am : Bool} {L : Linked} (hU : UnitsAt ⟨fl, vo, va, am⟩ L)
    (hvv : va = true → vo = false ∧ am = false) {u : Nat} {sym : String} {d : FunctionDecl} {b : FunctionBody}
    (hdef : L.funDefIn u sym = some (d, b)) (hnv : hasVolParam b = false)
    (hrm : retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false)
    (hj : VerifiedCC.Frontend.Typed.jumps false false b.body = true) {m : Mem} (hm : MemOK m) {args : List Val}
    (hfit : ArgsFit L.target b.params.toList args) (hn : args.length = b.params.size) :
    SInvAt ⟨fl, vo, va, am⟩ L (entryState L u d b m args []) ∧ PInv ⟨fl, vo, va, am⟩ (entryState L u d b m args []) := by
  obtain ⟨pl, X, hs, -⟩ := CallSlot.of_memOK hm
  have hb := bindParams_args hfit (a := Act.start u d b) hs
  have hmo : MemOKAt ⟨fl, vo, va, am⟩ L m [] [] := ⟨hm.minv, ⟨List.nodup_nil, by simp [VerifiedCC.Proof.Progress.stkScopes]⟩, by simp⟩
  have hS := enter_fun hU hvv hdef hmo hb hrm
  rw [entryS_of_noVol hnv] at hS
  have e : entryState L u d b m args [] = .stmt b.body (.endBlock (List.range' m.next args.length) .stop)
      (bindFrom (Act.start u d b) (b.params.toList.map (·.var.name)) m.next) []
      (pushArgs (L.declTy (Act.start u d b).unit) m b.params.toList args) := by
    simp only [entryState, hn, paramNames]; rfl
  rw [e]
  refine ⟨hS, ⟨⟨hj, trivial, fun _ h => by cases h⟩, trivial, fun _ =>
    ⟨actShape_bindParams hb (params_decls' _ _ _) (actShape_start _ _ _ _), fun _ h => by cases h⟩⟩⟩

end

/-! ### The invariant across the simulation -/

section
variable {L : Linked} {E : EnvSpec}

/-- **No byte in range of a protected block of `m` is a fragment of an
ambiguity.** -/
def NoAmbK (K : BlockId → Prop) (m : Mem) : Prop :=
  ∀ b, K b → ∀ blk, m.blocks b = some blk → ∀ j, j < blk.size → ∀ b₁ b₂ i s k,
    blk.contents j ≠ .frag (.amb b₁ b₂ i s) k

/-- **Related memories keep the protected blocks both ways** when these
hold no fragment of an ambiguity in range: a related pair of blocks has
the same size and address, and differs in the fragments of ambiguities
only (`PRel`). -/
theorem kept_of_mRel {K : BlockId → Prop} {G : KG} {M V : Mem} (hM : MRel G M V) (hn : NoAmbK K M) :
    Kept K M V ∧ Kept K V M := by
  have hc : ∀ b blk blkv, K b → M.blocks b = some blk → V.blocks b = some blkv → BlkRel G M blk blkv →
      blkv.size = blk.size ∧ ∀ j, j < blk.size → blkv.contents j = blk.contents j := by
    rintro b blk blkv hk hb - ⟨cs, rfl, hr, -⟩
    refine ⟨rfl, fun j hj => ?_⟩
    rcases hr j with (⟨e, -⟩ | ⟨p, pv, k, e, e', hp⟩) | ⟨-, e⟩
    · exact e.symm
    · rcases hp with ⟨rfl, -⟩ | ⟨b₁, b₂, i, s, rfl, -⟩
      · exact e'.trans e.symm
      · exact absurd e (hn b hk blk hb j hj b₁ b₂ i s k)
    · exact e.symm
  refine ⟨⟨fun b blkv hbv => ?_, fun b blk hb => ?_, ?_⟩, ⟨fun b blk hb => ?_, fun b blkv hbv => ?_, ?_⟩⟩
  · rcases hM.blocks b with ⟨-, e⟩ | ⟨blk, blkv', hb, hbv', hr⟩
    · rw [hbv] at e; cases e
    · rw [hbv] at hbv'; cases hbv'
      refine .inr ⟨blk, hb, ?_, fun hk => hc b blk blkv hk hb hbv hr⟩
      obtain ⟨cs, rfl, -⟩ := hr; rfl
  · rcases hM.blocks b with ⟨e, -⟩ | ⟨blk', blkv, hb', hbv, -⟩
    · rw [hb] at e; cases e
    · exact ⟨blkv, hbv⟩
  · have e : V.next = M.next := by have := congrArg Mem.next hM.rest; exact this
    first | exact Nat.le_of_eq e.symm | exact Nat.le_of_eq e
  · rcases hM.blocks b with ⟨e, -⟩ | ⟨blk', blkv, hb', hbv, hr⟩
    · rw [hb] at e; cases e
    · rw [hb] at hb'; cases hb'
      have h := hc b blk blkv
      refine .inr ⟨blkv, hbv, ?_, fun hk => ?_⟩
      · obtain ⟨cs, rfl, -⟩ := hr; rfl
      · obtain ⟨hs, he⟩ := h hk hb hbv hr
        exact ⟨hs.symm, fun j hj => (he j (by rw [← hs]; exact hj)).symm⟩
  · rcases hM.blocks b with ⟨-, e⟩ | ⟨blk, blkv', hb, hbv', -⟩
    · rw [hbv] at e; cases e
    · exact ⟨blk, hb⟩
  · have e : V.next = M.next := by have := congrArg Mem.next hM.rest; exact this
    first | exact Nat.le_of_eq e.symm | exact Nat.le_of_eq e

/-- `NoAmbK` is kept by a memory that keeps the fragments of the blocks
below `M₀.next` (`FragKeep`) and their sizes (`Size.SzKeep`), for
protected blocks below `M₀.next`. -/
theorem NoAmbK.keep {K : BlockId → Prop} {M₀ M : Mem} (h : NoAmbK K M₀) (hlt : ∀ b, K b → b < M₀.next)
    (hk : FragKeep M₀.next M₀ M) (hs : Size.SzKeep M₀ M) : NoAmbK K M := by
  intro b hb blk hblk j hj b₁ b₂ i s k e
  obtain ⟨blk₀, hb₀, e₀⟩ := hk b blk (hlt b hb) hblk j _ k e
  obtain ⟨blk₁, hb₁, -, hs₁⟩ := hs.2 b blk₀ (hlt b hb) hb₀
  rw [hblk] at hb₁; cases hb₁
  exact h b hb blk₀ hb₀ j (hs₁ ▸ hj) b₁ b₂ i s k e₀

/-- **`NoAmbK` is kept by a change of memory that keeps `K`** (`Kept`):
a protected block of `m'` is one of `m`'s of the same size, with the same
bytes in range. -/
theorem NoAmbK.of_kept {K : BlockId → Prop} {m m' : Mem} (h : NoAmbK K m) (_hlt : ∀ b, K b → b < m.next)
    (hk : Kept K m m') : NoAmbK K m' := by
  intro b hb blk' hblk' j hj b₁ b₂ i s k
  obtain ⟨blk, hblk, -, hs, hc⟩ := hk.protected_old hb hblk'
  rw [hc j (hs ▸ hj)]
  exact h b hb blk hblk j (hs ▸ hj) b₁ b₂ i s k

/-- **An invariant kept by `K` holds of a real configuration iff of the
view's** (`SimRK`), when the protected blocks are below `M₀.next` and
held no fragment of an ambiguity in range in `M₀`: their bytes stay so
(`RK`, `SzK`), and the related memories keep them both ways
(`kept_of_mRel`). -/
theorem simRK_iff {F : VerifiedCC.Proof.Progress.Flags} {M₀ : Mem} {stk : List Frame}
    {I : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K) (hn : NoAmbK K M₀)
    (hlt : ∀ b, K b → b < M₀.next)
    {c cv : State × List Event} (hr : SimRK F L M₀.next M₀ stk c cv) : I c ↔ I cv := by
  obtain ⟨⟨G, ⟨ht, hst⟩, -⟩, hrk, -, -, -, hsz⟩ := hr
  obtain ⟨c₁, t⟩ := c; obtain ⟨cv₁, tv⟩ := cv
  simp only at ht hst hrk hsz; subst ht
  cases hst with
  | stmt hM =>
    have hk := kept_of_mRel hM (hn.keep hlt (hrk.1 _ rfl).1 (hsz _ rfl))
    exact ⟨hIK _ _ _ _ _ rfl rfl hk.1, hIK _ _ _ _ _ rfl rfl hk.2⟩
  | expr hM _ =>
    have hk := kept_of_mRel hM (hn.keep hlt (hrk.1 _ rfl).1 (hsz _ rfl))
    exact ⟨hIK _ _ _ _ _ rfl rfl hk.1, hIK _ _ _ _ _ rfl rfl hk.2⟩
  | ret hM _ =>
    have hk := kept_of_mRel hM (hn.keep hlt (hrk.1 _ rfl).1 (hsz _ rfl))
    exact ⟨hIK _ _ _ _ _ rfl rfl hk.1, hIK _ _ _ _ _ rfl rfl hk.2⟩
  | _ => exact Iff.rfl

/-- A real state related to a statement, expression or return state is
one. -/
theorem StRel.live {G : KG} {x y : State} (h : StRel G x y) (hy : LiveSt y) : LiveSt x := by
  cases h <;> first | trivial | exact hy

/-- **The states of a run with no frames** (`SimRK` at `[]`): of the
fragment, and with no frames or no step. -/
theorem simRK_nil {F : VerifiedCC.Proof.Progress.Flags} {B : Nat} {M₀ : Mem} {c cv : State × List Event}
    (hr : SimRK F L B M₀ [] c cv) :
    SFragS c.1 ∧ (stkOf c.1 = some [] ∨ ∀ l s', ¬ Step L E c.2 c.1 l s') := by
  obtain ⟨⟨G, ⟨-, hst⟩, hf, -⟩, -, -, -, hsk, -⟩ := hr
  refine ⟨hf, ?_⟩
  obtain ⟨c₁, t⟩ := c; obtain ⟨cv₁, tv⟩ := cv
  simp only at hst hf hsk ⊢
  cases hst with
  | stmt => exact .inl (by rw [hsk.2 _ rfl]; rfl)
  | expr => exact .inl (by rw [hsk.2 _ rfl]; rfl)
  | ret => exact .inl (by rw [hsk.2 _ rfl]; rfl)
  | _ => exact .inr fun _ _ hs => by cases hs

/-- **An invariant kept by `K` holds of a configuration with the frames
`stk` iff of the one with none** (`RestackR`): the same memory. -/
theorem restackR_iff {stk : List Frame} {I : State × List Event → Prop} {K : BlockId → Prop} (hIK : IKeep I K)
    {c cv : State × List Event} (hr : RestackR stk c cv) (hl : LiveSt cv.1 ∨ up stk cv.1 = cv.1) : I c ↔ I cv := by
  obtain ⟨c₁, t⟩ := c; obtain ⟨cv₁, tv⟩ := cv
  obtain ⟨ht, e⟩ := hr
  simp only at ht e hl; subst ht e
  rcases hl with hl | hl
  · cases cv₁ with
    | stmt => exact ⟨hIK _ _ _ _ _ rfl rfl (Kept.refl _), hIK _ _ _ _ _ rfl rfl (Kept.refl _)⟩
    | expr => exact ⟨hIK _ _ _ _ _ rfl rfl (Kept.refl _), hIK _ _ _ _ _ rfl rfl (Kept.refl _)⟩
    | ret => exact ⟨hIK _ _ _ _ _ rfl rfl (Kept.refl _), hIK _ _ _ _ _ rfl rfl (Kept.refl _)⟩
    | _ => exact hl.elim
  · rw [hl]

/-- A real state related to a view's is live or has no frames to change. -/
theorem StRel.up {G : KG} {x y : State} (stk : List Frame) (h : StRel G x y) : LiveSt x ∨ up stk x = x := by
  cases h <;> first | exact .inl trivial | exact .inr rfl

end

end VerifiedCC.Logic.VCG
