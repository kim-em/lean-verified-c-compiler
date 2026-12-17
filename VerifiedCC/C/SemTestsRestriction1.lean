/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import Lean
import VerifiedCCSpec.C.Closed
import VerifiedCC.C.SemTestsDeep
import VerifiedCC.C.SemTestsBitfields
import VerifiedCC.C.SemTestsVla
import VerifiedCC.C.SemTestsCompLit
import VerifiedCC.C.SemTestsCompLitBF
import VerifiedCC.C.SemTestsMainArgv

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

/-- Restriction 1's classification of the UB constructors. Each
`neither` line gives the reason the rule cannot fire for a resource
cause; each other entry is in `witnesses` or `pending`. -/
def table : List (Name × Class) := [
  -- `Step`
  (``Step.blockUB, alloc),
  (``Step.initZeroVolUB, reveal),
  (``Step.initZeroBFUB, reveal),
  (``Step.initBFUB, reveal),
  (``Step.gotoUB, alloc),
  (``Step.vlaBoundUB, neither),  -- a size check
  (``Step.vlaAllocUB, alloc),
  (``Step.allocaUB, alloc),
  (``Step.exprUB, reveal),
  (``Step.exprUBSome, reveal),
  (``Step.exprConflictUB, neither),  -- an unsequenced conflict (C17 6.5p2)
  (``Step.volUB, reveal),
  (``Step.atomicUB, reveal),
  (``Step.atomicVolUB, reveal),
  (``Step.atomicUBSome, neither),  -- lifts `AtomicUBSome`, all `neither`
  (``Step.callUB, both),
  (``Step.switchEnterUB, alloc),
  (``Step.switchUB, neither),  -- a controlling value that is not an integer
  (``Step.condUB, neither),  -- `truth` has no result
  (``Step.retMissingUB, neither),  -- a missing return value
  (``Step.initUB, neither),  -- a failed store, which reveals nothing
  (``Step.initVolUB, reveal),
  (``Step.initVolCplxUB, neither),  -- an indeterminate value
  (``Step.initAggUB, neither),  -- a failed aggregate store, which reveals nothing
  (``Step.exprAggUB, reveal),
  (``Step.retIndetUB, neither),  -- a value that is not passable
  (``Step.retOutUB, reveal),
  (``Step.retOutShareUB, reveal),
  (``Step.callInUB, alloc),
  (``Step.envPlaceUB, reveal),
  (``Step.stmtExprUB, alloc),
  (``Step.gotoInUB, alloc),
  (``Step.asmConflictUB, neither),  -- an operand conflict (C17 6.5p2)
  (``Step.asmVolRMWConflictUB, neither),  -- an operand conflict after a made read
  (``Step.asmUB, neither),  -- after `AllPlaced` only `Reveal.known` applies
  (``Step.asmS0UB, neither),  -- after `AllPlaced` only `Reveal.known` applies
  (``Step.asmPlaceUB, reveal),
  (``Step.asmS0PlaceUB, reveal),
  (``Step.asmStoreUB, neither),  -- a store after the block, which reveals nothing
  (``Step.volRMWReadConflictUB, neither),  -- an unsequenced conflict after a made read
  (``Step.volRMWUB, reveal),
  (``Step.initNullptrUB, neither),  -- a value that is not `nullptr`
  (``Step.retNoreturnUB, neither),  -- a return from a `_Noreturn` function
  (``Step.extRetNoreturnUB, neither),  -- a permitted return from a `_Noreturn` function
  (``Step.asmVolUB, neither),  -- after `AllPlaced`; a volatile object touched (C17 6.7.3p6)
  (``Step.asmRetVolUB, neither),  -- output bytes satisfy `VolHit`
  (``Step.emitCons, neither),  -- reaches no `.wrong` itself
  (``Step.emitNil, neither),  -- passes on the state the classified rule reached
  -- `CStep`
  (``CStep.bootParamsUB, alloc),
  (``CStep.bootUB, reveal),
  (``CStep.mainRetUB, neither),  -- `exit`'s precondition fails
  (``CStep.step, both),
  -- `RedUB`
  (``RedUB.ptrToIntRange, neither),  -- a `PtrToInt` result outside the destination range
  (``RedUB.placed, reveal),
  (``RedUB.volCplxLoad, reveal),
  (``RedUB.volCplxStore, neither),  -- `Mem.Aligned` over `Mem.Placement` only (settled)
  (``RedUB.fcompoundBack, neither),  -- a result that does not convert back
  (``RedUB.nullptrAccess, reveal),
  (``RedUB.bfFcompoundBack, neither),  -- a result that does not convert back
  (``RedUB.bitField, reveal),
  (``RedUB.bitFieldAt, neither),  -- no `BFAt`, which resolves without revealing
  (``RedUB.held, reveal),
  (``RedUB.earlyRead, reveal),
  (``RedUB.enumFlt, neither),  -- a failed enum/floating conversion
  (``RedUB.litStoreUB, neither),  -- a failed store, which reveals nothing
  (``RedUB.litStoreBFUB, reveal),
  (``RedUB.litZeroBFUB, reveal),
  (``RedUB.sqrtOperand, neither),  -- an operand that is not a `double`
  (``RedUB.volObj, neither),  -- a volatile object touched (C17 6.7.3p6)
  (``RedUB.earlyVolObj, neither),  -- a volatile object touched (C17 6.7.3p6)
  (``RedUB.volCopy, neither),  -- a volatile object touched (C17 6.7.3p6)
  (``RedUB.volBitField, neither),  -- a volatile object touched (C17 6.7.3p6)
  (``RedUB.volVa, neither),  -- a volatile object touched (C17 6.7.3p6)
  (``RedUB.volAgg, neither),  -- a volatile object touched (C17 6.7.3p6)
  -- `AtomicUBSome`
  (``AtomicUBSome.farithBack, neither),  -- a result that does not convert back
  (``AtomicUBSome.casFailBack, neither),  -- an undefined failure store
  (``AtomicUBSome.casOkWBBack, neither),  -- an undefined write-back copy
  (``AtomicUBSome.volExpected, neither)]  -- a volatile object touched (C17 6.7.3p6)

/-- `CStep.step`'s alloc witness: `alloca_huge_ub`, lifted. -/
theorem cstep_alloc_witness (E : EnvSpec) (log : List Event) (fp : Footprint) (c : ExprCont) (k : Cont)
    (stk : List Frame) (m : Mem) :
    CStep SemTestsVla.LV E (.run (.expr (SemTestsVla.allocE (2 ^ 47) fp) c k SemTestsVla.actA stk m) log) none
      (.run .wrong (log ++ [])) :=
  .step (SemTestsVla.alloca_huge_ub log E fp c k stk m) (fun h => by cases h) (fun _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h)

/-- `CStep.step`'s reveal witness: `asm_place_ub`, lifted. -/
theorem cstep_reveal_witness (L : Linked) (E : EnvSpec) (log : List Event) (info : LeanCFrontend.Ast.AsmInfo)
    (k : Cont) (a : Act) (stk : List Frame) :
    CStep L E (.run (.expr (.val (.int 0) []) (.asmOp info #[] #[SemTestsDeep.asmIntIn] [none] 0) k a stk
      SemTestsDeep.mFullR) log) none (.run .wrong (log ++ [])) :=
  .step (SemTestsDeep.asm_place_ub L E log info k a stk) (fun h => by cases h) (fun _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ h => by cases h)

/-- For each `alloc` or `reveal` entry, a test in which the rule fires for
that cause, with a lemma its proof uses that states the cause (an object
no consistent placement holds, or a block that cannot be revealed); for
each `both` entry, one per cause. -/
def witnesses : List (Name × List (Class × Name × Name)) := [
  (``Step.blockUB, [(.alloc, ``SemTestsCompLit.block_alloc_ub, ``SemTestsCompLit.big_unplaceable)]),
  (``Step.initZeroVolUB, [(.reveal, ``SemTestsDeep.init_zero_vol_full_ub, ``SemTestsDeep.mFullV_no_reveal)]),
  (``Step.initZeroBFUB, [(.reveal, ``SemTestsBitfields.bf_zero_place_ub, ``SemTestsBitfields.memFr_no_reveal)]),
  (``Step.vlaAllocUB, [(.alloc, ``SemTestsVla.vla_alloc_unplaceable_ub, ``SemTestsVla.huge_unplaceable)]),
  (``Step.allocaUB, [(.alloc, ``SemTestsVla.alloca_huge_ub, ``SemTestsVla.huge_unplaceable)]),
  (``Step.retOutShareUB, [(.reveal, ``SemTestsDeep.ret_out_share_ub, ``SemTestsDeep.mSh_no_reveal)]),
  (``Step.envPlaceUB, [(.reveal, ``SemTestsDeep.env_read_place_ub, ``SemTestsDeep.mFr_no_reveal)]),
  (``Step.stmtExprUB, [(.alloc, ``SemTestsCompLit.stmt_expr_alloc_ub, ``SemTestsCompLit.big_unplaceable)]),
  (``Step.gotoInUB, [(.alloc, ``SemTestsCompLit.stmt_expr_goto_inside_ub, ``SemTestsCompLit.big_unplaceable)]),
  (``Step.asmPlaceUB, [(.reveal, ``SemTestsDeep.asm_place_ub, ``SemTestsDeep.full_not_placed)]),
  (``Step.asmS0PlaceUB, [(.reveal, ``SemTestsDeep.asm_s0_place_ub, ``SemTestsDeep.full_not_placed)]),
  (``CStep.bootParamsUB, [(.alloc, ``SemTestsMainArgv.params_unfit_ub, ``SemTestsMainArgv.align_zero_unplaceable)]),
  (``CStep.step, [(.alloc, ``cstep_alloc_witness, ``SemTestsVla.huge_unplaceable),
    (.reveal, ``cstep_reveal_witness, ``SemTestsDeep.full_not_placed)]),
  (``RedUB.litZeroBFUB, [(.reveal, ``SemTestsCompLitBF.lit_bf_zero_place_ub, ``SemTestsBitfields.memFr_no_reveal)])]

/-- The `alloc`, `reveal` and `both` entries whose witness is still to
come, with the issue that tracks it. -/
def pending : List (Name × Nat) :=
  [``Step.gotoUB, ``Step.switchEnterUB, ``Step.callUB, ``Step.callInUB, ``Step.exprUB, ``Step.exprUBSome, ``Step.volUB,
    ``Step.atomicUB, ``Step.atomicVolUB, ``Step.initVolUB, ``Step.initBFUB, ``Step.exprAggUB, ``Step.retOutUB,
    ``Step.volRMWUB, ``CStep.bootUB, ``RedUB.placed, ``RedUB.volCplxLoad, ``RedUB.nullptrAccess,
    ``RedUB.bitField, ``RedUB.held, ``RedUB.earlyRead, ``RedUB.litStoreBFUB].map (·, 444)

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

/-- Whether a constructor's target, reduced, names `State.wrong`; the
binders in it whose type mentions `State` or `CState` (states it passes
on); and, for each premise of an inductive relation, the relation and the
state it gives (its last argument). -/
def targetInfo (c : Name) : MetaM (Bool × Array Expr × Array (Expr × Name)) := do
  let some ci := (← getEnv).find? c | throwError "no constructor {c}"
  forallTelescope ci.type fun xs concl => do
    let tgt ← reduce concl.getAppArgs.back!
    let mut st := #[]
    for fv in (Lean.collectFVars {} tgt).fvarIds do
      let ty ← instantiateMVars (← fv.getType)
      if (ty.find? fun e => e.isConstOf ``State || e.isConstOf ``CState).isSome then st := st.push (.fvar fv)
    let mut src := #[]
    for x in xs do
      let ty ← whnf (← inferType x)
      if let .const r _ := ty.getAppFn then
        if let some (.inductInfo _) := (← getEnv).find? r then
          if ty.getAppNumArgs > 0 then src := src.push (ty.getAppArgs.back!, r)
    pure ((tgt.find? (·.isConstOf ``State.wrong)).isSome, st, src)

/-- Whether some constructor of the relation `r` reaches `State.wrong`. -/
def relReachesWrong (r : Name) : MetaM Bool := do
  let some (.inductInfo iv) := (← getEnv).find? r | return false
  iv.ctors.anyM fun c => return (← targetInfo c).1

/-- The constants the proof of `n` uses, through the test modules'
lemmas (to depth `d`). -/
partial def usedLemmas (n : Name) (d : Nat) (seen : NameSet := {}) : MetaM NameSet := do
  if seen.contains n || d == 0 then return seen
  let mut s := seen.insert n
  let some ci := (← getEnv).find? n | return s
  let some v := (match ci with | .thmInfo t => some t.value | .defnInfo dd => some dd.value | _ => none) | return s
  for c in v.getUsedConstants do
    let env ← getEnv
    let inTests : Bool := match env.getModuleIdxFor? c with
      | some i => decide ((env.header.moduleNames[i.toNat]!.toString.splitOn "SemTests").length > 1)
      | none => true
    if inTests then s ← usedLemmas c (d - 1) s
  return s

/-- Whether `cert`'s statement is the cause `cl`: for `alloc`, that no
consistent placement holds a memory after `Mem.alloc`; for `reveal`, that
a block cannot be revealed (`Mem.Reveal`, `Mem.RevealMore`), with no
allocation. -/
def certFor (cl : Class) (cert : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? cert | return false
  forallTelescope ci.type fun _ concl => do
    let concl ← instantiateMVars concl
    unless concl.isAppOfArity ``Not 1 do return false
    let p := concl.appArg!
    let has (k : Name) := (p.find? (·.isConstOf k)).isSome
    let reveal := has ``Mem.Reveal || has ``Mem.RevealMore
    match cl with
    | .alloc =>
      let cons := (p.find? fun e => e.isAppOf ``Mem.Consistent &&
        (e.getAppArgs[0]!.find? (·.isConstOf ``Mem.alloc)).isSome).isSome
      pure (cons && !reveal)
    | .reveal => pure (reveal && !has ``Mem.alloc)
    | _ => pure false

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
  -- Each `alloc`, `reveal` or `both` entry has a witness or is pending, not both;
  -- a `both` entry has two witnesses, another one; a `neither` entry has neither.
  for (c, cl) in table do
    let w := witnesses.lookup c
    let pd := pending.lookup c
    if cl == .neither then
      if w.isSome || pd.isSome then throwError "{c} is `neither` but has a witness or is pending"
    else
      match w, pd with
      | some ws, none =>
        let want := if cl == .both then [Class.alloc, .reveal] else [cl]
        unless ws.map (·.1) == want do throwError "{c}'s witnesses must be for the causes {repr want}"
        for (cause, wn, cert) in ws do
          let some wi := (← getEnv).find? wn | throwError "the witness {wn} of {c} does not exist"
          unless ← certFor cause cert do throwError "{cert} does not state the cause {repr cause} of {c}"
          unless (← usedLemmas wn 8).contains cert do
            throwError "the witness {wn} of {c} does not use its cause {cert}"
          let mentions (e : Expr) := (e.find? (·.isConstOf c)).isSome
          let val := match wi with
            | .thmInfo t => some t.value
            | .defnInfo d => some d.value
            | _ => none
          unless mentions wi.type || (val.map mentions).getD false do
            throwError "the witness {wn} does not mention {c}"
      | none, some n => unless n > 0 do throwError "{c} is pending without an issue"
      | _, _ => throwError "{c} needs exactly one of a witness or a pending issue"
  for c in witnesses.map (·.1) ++ pending.map (·.1) do
    unless (table.map (·.1)).contains c do throwError "{c} has evidence but is not in the table"
  for c in (witnesses.map (·.1) ++ pending.map (·.1)) do
    if ((witnesses.map (·.1) ++ pending.map (·.1)).filter (· == c)).length > 1 then
      throwError "{c} has evidence listed twice"
  -- A `Step` or `CStep` rule in `table` reaches `.wrong`, or passes on a
  -- state that no premise gives (any state, `.wrong` included) or that a
  -- relation some constructor of which reaches `.wrong` gives.
  for (c, _) in table do
    if [``Step, ``CStep].contains c.getPrefix then
      let (wrong, st, src) ← targetInfo c
      unless wrong do
        let lifted ← st.anyM fun x => do
          let rs := (src.filter (·.1 == x)).map (·.2)
          if rs.isEmpty then pure true else rs.anyM relReachesWrong
        unless lifted do throwError "{c} is in the table but reaches no `.wrong`"
  for c in excluded do
    unless [``Step, ``CStep].contains c.getPrefix do
      throwError "{c} is excluded, but every constructor of its relation is UB"
    let (wrong, st, src) ← targetInfo c
    if wrong then throwError "the excluded constructor {c} reaches State.wrong"
    -- Only `Step.call` may pass a state on, and only its `CallStep`'s.
    let res := (src.filter (·.2 == ``CallStep)).map (·.1)
    unless st.isEmpty || (c == ``Step.call && st.all res.contains) do
      throwError "the excluded constructor {c} passes on a state"
  -- While `Step.call` is excluded, no `CallStep` gives `.wrong` or passes a state on.
  if excluded.contains ``Step.call then
    let some (.inductInfo cv) := (← getEnv).find? ``CallStep | throwError "CallStep is not an inductive"
    for c in cv.ctors do
      let (wrong, st, _) ← targetInfo c
      if wrong || !st.isEmpty then throwError "{c} may give `.wrong`, so `Step.call` cannot be excluded"

end VerifiedCC.C.SemTestsRestriction1
