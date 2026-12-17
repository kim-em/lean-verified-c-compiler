/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean
import VerifiedCCSpec.C.Closed

/-!
# Tests: restriction 1, running out of address space (issue #309)

`table` classifies every UB constructor of `Step`, `CStep`, `RedUB` and
`AtomicUBSome` under docs/C-SEMANTICS.md, *Restrictions of the supported
domain*, 1, and `excluded` lists the other constructors. The check at
the end fails the build if a constructor of the four relations is in
neither list or listed twice, so a new rule cannot be added without
classifying or excluding it.
-/

namespace VerifiedCC.C.SemTestsRestriction1

open Lean Meta

/-- The class of a UB constructor under restriction 1: the causes the
rule can fire for, through any witness of its premises (for a rule that
lifts another relation's UB, through any lifted constructor). It may
fire for other causes too. -/
inductive Class where
  /-- 1(a): an allocation premise has no witness for want of a
  placement. -/
  | alloc
  /-- 1(b): the step needs a reveal, an exposure or a completed placement
  (`Mem.AllPlaced`) and finds no address (`SemTestsDeep.reveal_full_none`).
  A check over `Mem.Placement` (`Mem.Aligned`) is no such need. -/
  | reveal
  /-- 1(a) and 1(b). -/
  | both
  /-- Neither. -/
  | neither
  deriving DecidableEq, Repr

open Class

/-- Restriction 1's classification of the UB constructors. -/
def table : List (Name × Class) := [
  -- `Step`
  (``Step.blockUB, alloc),
  (``Step.initZeroVolUB, reveal),
  (``Step.initZeroBFUB, reveal),
  (``Step.initBFUB, reveal),
  (``Step.gotoUB, alloc),
  (``Step.vlaBoundUB, neither),
  (``Step.vlaAllocUB, alloc),
  (``Step.allocaUB, alloc),
  (``Step.exprUB, reveal),
  (``Step.exprUBSome, reveal),
  (``Step.exprConflictUB, neither),
  (``Step.volUB, reveal),
  (``Step.atomicUB, reveal),
  (``Step.atomicVolUB, reveal),
  (``Step.atomicUBSome, neither),
  (``Step.callUB, both),
  (``Step.switchEnterUB, alloc),
  (``Step.switchUB, neither),
  (``Step.condUB, neither),
  (``Step.retMissingUB, neither),
  (``Step.initUB, neither),
  (``Step.initVolUB, reveal),
  (``Step.initVolCplxUB, neither),
  (``Step.initAggUB, neither),
  (``Step.exprAggUB, reveal),
  (``Step.retIndetUB, neither),
  (``Step.retOutUB, reveal),
  (``Step.retOutShareUB, reveal),
  (``Step.callInUB, alloc),
  (``Step.envPlaceUB, reveal),
  (``Step.stmtExprUB, alloc),
  (``Step.gotoInUB, alloc),
  (``Step.asmConflictUB, neither),
  (``Step.asmVolRMWConflictUB, neither),
  (``Step.asmUB, neither),
  (``Step.asmS0UB, neither),
  (``Step.asmPlaceUB, reveal),
  (``Step.asmS0PlaceUB, reveal),
  (``Step.asmStoreUB, neither),
  (``Step.volRMWReadConflictUB, neither),
  (``Step.volRMWUB, reveal),
  (``Step.initNullptrUB, neither),
  (``Step.retNoreturnUB, neither),
  (``Step.extRetNoreturnUB, neither),
  (``Step.asmVolUB, neither),
  (``Step.asmRetVolUB, neither),
  (``Step.emitCons, neither),
  (``Step.emitNil, neither),
  -- `CStep`
  (``CStep.bootParamsUB, alloc),
  (``CStep.bootUB, reveal),
  (``CStep.mainRetUB, neither),
  (``CStep.step, both),
  -- `RedUB`
  (``RedUB.ptrToIntRange, neither),
  (``RedUB.placed, reveal),
  (``RedUB.volCplxLoad, reveal),
  (``RedUB.volCplxStore, neither),
  (``RedUB.fcompoundBack, neither),
  (``RedUB.nullptrAccess, reveal),
  (``RedUB.bfFcompoundBack, neither),
  (``RedUB.bitField, reveal),
  (``RedUB.bitFieldAt, neither),
  (``RedUB.held, reveal),
  (``RedUB.earlyRead, reveal),
  (``RedUB.enumFlt, neither),
  (``RedUB.litStoreUB, neither),
  (``RedUB.litStoreBFUB, reveal),
  (``RedUB.litZeroBFUB, reveal),
  (``RedUB.sqrtOperand, neither),
  (``RedUB.volObj, neither),
  (``RedUB.earlyVolObj, neither),
  (``RedUB.volCopy, neither),
  (``RedUB.volBitField, neither),
  (``RedUB.volVa, neither),
  (``RedUB.volAgg, neither),
  -- `AtomicUBSome`
  (``AtomicUBSome.farithBack, neither),
  (``AtomicUBSome.casFailBack, neither),
  (``AtomicUBSome.casOkWBBack, neither),
  (``AtomicUBSome.volExpected, neither)]

/-- The other constructors of `Step` and `CStep` (for `Step.call`, see
`CallStep`). -/
def excluded : List Name := [
  ``Step.nullSeq, ``Step.nullSeqEnd, ``Step.nullEnd, ``Step.nullWhile, ``Step.nullDo, ``Step.nullForStep,
  ``Step.nullFor, ``Step.nullStop, ``Step.exprS, ``Step.block, ``Step.initS, ``Step.initAgg, ``Step.initNil,
  ``Step.initStore, ``Step.initZero, ``Step.initZeroVol, ``Step.initZeroSplit, ``Step.initString,
  ``Step.initStoreBF, ``Step.initZeroBF, ``Step.initBFV, ``Step.initBFIndet, ``Step.iteS, ``Step.whileS,
  ``Step.doS, ``Step.forS, ``Step.forNone, ``Step.breakS, ``Step.continueS, ``Step.retNone, ``Step.retSome,
  ``Step.switchS, ``Step.labelS, ``Step.caseS, ``Step.defaultS, ``Step.nullSwitch, ``Step.gotoLeave,
  ``Step.gotoS, ``Step.vlaBoundS, ``Step.vlaBoundV, ``Step.vlaAllocS, ``Step.vlaAllocV, ``Step.vlaFreeS,
  ``Step.vlaExitS, ``Step.vmDeclS, ``Step.vmStaticS, ``Step.alloca, ``Step.exprStep, ``Step.trap, ``Step.vol,
  ``Step.atomic, ``Step.atomicVol, ``Step.discardV, ``Step.discardL, ``Step.iteV, ``Step.whileV, ``Step.doV,
  ``Step.forV, ``Step.forStepV, ``Step.switchV, ``Step.switchSkip, ``Step.retV, ``Step.initV, ``Step.initVol,
  ``Step.initAggV, ``Step.retInternal, ``Step.retOut, ``Step.extRet, ``Step.callIn, ``Step.callInVol,
  ``Step.exit, ``Step.abort, ``Step.envIdle, ``Step.envStep, ``Step.envBad, ``Step.stmtExprS,
  ``Step.stmtExprEnd, ``Step.stmtExprVal, ``Step.stmtExprLoc, ``Step.stmtExprVoid, ``Step.gotoInLeave,
  ``Step.gotoInS, ``Step.asmS, ``Step.asmNext, ``Step.asmEnter, ``Step.asmS0, ``Step.asmRet, ``Step.asmStep,
  ``Step.asmIdle, ``Step.asmTrap, ``Step.asmBad, ``Step.volRMW, ``Step.initIndet, ``Step.initNullptr,
  ``Step.pragmaS, ``Step.call, ``CStep.boot, ``CStep.mainRet]

run_meta do
  let names := table.map (·.1) ++ excluded
  for n in names do
    if (names.filter (· == n)).length > 1 then throwError "{n} is listed twice"
  let mut ctors : List Name := []
  for ind in [``Step, ``CStep, ``RedUB, ``AtomicUBSome] do
    let some (.inductInfo iv) := (← getEnv).find? ind | throwError "{ind} is not an inductive"
    ctors := ctors ++ iv.ctors
  for c in ctors do
    unless names.contains c do throwError "the constructor {c} is not classified"
  for n in names do
    unless ctors.contains n do throwError "{n} is not a constructor of the four relations"
  for c in excluded do
    unless [``Step, ``CStep].contains c.getPrefix do
      throwError "{c} is excluded, but every constructor of its relation is UB"
    let some ci := (← getEnv).find? c | throwError "no constructor {c}"
    let (wrong, passes) ← forallTelescope ci.type fun _ concl => do
      let tgt ← reduce concl.getAppArgs.back!
      let passes ← (Lean.collectFVars {} tgt).fvarIds.anyM fun fv => do
        pure ((← whnf (← fv.getType)).isConstOf ``State)
      pure ((tgt.find? (·.isConstOf ``State.wrong)).isSome, passes)
    if wrong then throwError "the excluded constructor {c} reaches State.wrong"
    -- A rule whose target is a state another relation chose passes that
    -- state on; `Step.call`'s `CallStep` never chooses `.wrong`.
    if passes && c != ``Step.call then throwError "the excluded constructor {c} passes on a state"
  -- `Step.call` passes on `CallStep`'s state, which is never `.wrong`.
  let some (.inductInfo cv) := (← getEnv).find? ``CallStep | throwError "CallStep is not an inductive"
  for c in cv.ctors do
    let some ci := (← getEnv).find? c | throwError "no constructor {c}"
    let bad ← forallTelescope ci.type fun _ concl => do
      let tgt ← reduce concl.getAppArgs.back!
      let passes ← (Lean.collectFVars {} tgt).fvarIds.anyM fun fv => do
        pure ((← whnf (← fv.getType)).isConstOf ``State)
      pure ((tgt.find? (·.isConstOf ``State.wrong)).isSome || passes)
    if bad then throwError "{c} may give `.wrong`, so `Step.call` cannot be excluded"

end VerifiedCC.C.SemTestsRestriction1
