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
domain*, 1. The check at the end fails the build if a constructor is
missing from the table, listed twice, or not a UB constructor, so a new
UB rule cannot be added without classifying it.
-/

namespace VerifiedCC.C.SemTestsRestriction1

open Lean Meta

/-- The class of a UB constructor under restriction 1. -/
inductive Class where
  /-- 1(a): the rule fires when an allocation the step makes has no
  placement. -/
  | alloc
  /-- 1(b): not 1(a), and the rule fires when the step needs a reveal, an
  exposure or a completed placement (`Asm.AllPlaced`) and finds no address
  (`SemTestsDeep.reveal_full_none`). -/
  | reveal
  /-- Neither: no premise of the rule is met because an address is
  missing. -/
  | neither
  deriving DecidableEq, Repr

open Class

/-- Restriction 1's classification of the UB constructors. A rule that
lifts another relation's UB (`Step.exprUBSome`, `Step.atomicUBSome`,
`RedUB.held`) takes the class of the lifted constructors that reach it. -/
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
  (``Step.callUB, alloc),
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
  -- `CStep`
  (``CStep.bootParamsUB, alloc),
  (``CStep.bootUB, reveal),
  (``CStep.mainRetUB, neither),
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

/-- The UB constructors: those of `Step` and `CStep` whose target state
mentions `State.wrong`, and every constructor of `RedUB` and
`AtomicUBSome`. -/
def ubCtors : MetaM (Array Name) := do
  let mut out := #[]
  for (ind, all) in [(``Step, false), (``CStep, false), (``RedUB, true), (``AtomicUBSome, true)] do
    let some (.inductInfo iv) := (← getEnv).find? ind | throwError "{ind} is not an inductive"
    for c in iv.ctors do
      let some ci := (← getEnv).find? c | throwError "no constructor {c}"
      let wrong ← forallTelescope ci.type fun _ concl =>
        pure (concl.getAppArgs.back!.find? (·.isConstOf ``State.wrong)).isSome
      let ub := all || wrong
      if ub then out := out.push c
  return out

run_meta do
  let got ← ubCtors
  let names := table.map (·.1)
  for n in names do
    if (names.filter (· == n)).length > 1 then throwError "{n} is classified twice"
    unless got.contains n do throwError "{n} is not a UB constructor"
  for c in got do
    unless names.contains c do throwError "the UB constructor {c} is not classified"

end VerifiedCC.C.SemTestsRestriction1
