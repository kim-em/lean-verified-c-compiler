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
fire for other causes too. `Step.callUB`'s class is that of memories
with a consistent placement, as any the units reach has (`MInv`): in one
without, a block too large for the address space on its own fails the
placement-free shape, and a call out can be undefined for that alone. -/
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
  (``Step.atomicHitUB, reveal),
  (``Step.atomicUBSome, reveal),  -- lifts `AtomicUBSome`: the picked rules `reveal`, the others `neither`
  (``Step.callUB, alloc),  -- a call out short of a placement is refused (`CallStep.placeRefused`, #1132), in a memory with a consistent placement
  (``Step.callPreUB, neither),  -- a failed precondition of the contract, at a placement sharing chose
  (``Step.callPreCompUB, neither),  -- a precondition failing at every completion of the view (#1132)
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
  (``Step.retOutUB, neither),  -- judged at every choice of addresses (`Mem.withAddrs`, #1132)
  (``Step.retOutShareUB, neither),  -- judged at every choice of addresses (#1132)
  (``Step.retOutMemShareUB, neither),  -- judged at every choice of addresses (#1132)
  (``Step.retOutMemMissingShareUB, neither),  -- judged at every choice of addresses (#1132)
  (``Step.retInternalMemShareUB, neither),  -- judged at every choice of addresses (#1132)
  (``Step.callInUB, alloc),
  (``Step.envPlaceUB, reveal),
  (``Step.stmtExprUB, alloc),
  (``Step.gotoInUB, alloc),
  (``Step.asmConflictUB, neither),  -- an asm operand conflict
  (``Step.asmVolRMWConflictUB, neither),  -- an operand conflict after a made read
  (``Step.asmConflictTmpsUB, neither),  -- as asmConflictUB, under a call's temporaries
  (``Step.asmVolRMWConflictTmpsUB, neither),  -- as asmVolRMWConflictUB, under a call's temporaries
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
  (``Step.asmVolUB, neither),  -- after `AllPlaced`; a volatile object touched
  (``Step.asmRetVolUB, neither),  -- output bits touch a volatile bit (`Block.VolBits`)
  (``Step.emitCons, neither),  -- reaches no `.wrong` itself
  (``Step.emitNil, neither),  -- passes on the state the classified rule reached
  -- `CStep`
  (``CStep.bootParamsUB, alloc),
  (``CStep.bootUB, reveal),
  (``CStep.mainRetUB, neither),  -- `exit`'s precondition fails
  (``CStep.mainRetCompUB, neither),  -- `exit`'s precondition fails at every completion (#1132)
  (``CStep.step, both),
  -- `RedUB`
  (``RedUB.ptrToIntRange, neither),  -- a `PtrToInt` result outside the destination range
  (``RedUB.placed, reveal),
  (``RedUB.picked, reveal),  -- `RedUB.placed`'s premises, with the pick of a byte the redex reads
  (``RedUB.volCplxLoad, reveal),
  (``RedUB.volCplxStore, neither),  -- `Mem.Aligned` over `Mem.Placement` only (settled)
  (``RedUB.fcompoundBack, neither),  -- a result that does not convert back
  (``RedUB.nullptrAccess, reveal),
  (``RedUB.bfFcompoundBack, neither),  -- a result that does not convert back
  (``RedUB.bitField, reveal),
  (``RedUB.bitFieldAt, neither),  -- no `BFAt`, which resolves without revealing
  (``RedUB.held, reveal),
  (``RedUB.earlyRead, reveal),
  (``RedUB.litStoreUB, neither),  -- a failed store, which reveals nothing
  (``RedUB.litStoreBFUB, reveal),
  (``RedUB.litZeroBFUB, reveal),
  (``RedUB.sqrtOperand, neither),  -- no `.f64` operand value
  (``RedUB.volObj, neither),  -- a volatile object touched
  (``RedUB.earlyVolObj, neither),  -- a volatile object touched
  (``RedUB.volCopy, neither),  -- a volatile object touched
  (``RedUB.volBitField, neither),  -- a volatile object touched
  (``RedUB.volVa, neither),  -- a volatile object touched
  (``RedUB.volVaArg, neither),  -- a volatile object touched by a `va_arg` read, at a placement the rule chooses
  (``RedUB.vaArgBad, neither),  -- a `va_arg` whose checks fail at a placement the rule chooses: a pointer piece read as an integer, not a want of addresses
  (``RedUB.volAgg, neither),  -- a volatile object touched
  -- `AtomicUBSome`
  (``AtomicUBSome.farithBack, neither),  -- a result that does not convert back
  (``AtomicUBSome.casFailBack, neither),  -- an undefined failure store
  (``AtomicUBSome.casOkWBBack, neither),  -- an undefined write-back copy
  (``AtomicUBSome.volExpected, neither),  -- a volatile object touched
  (``AtomicUBSome.pickedRMW, reveal),  -- `Step.atomicUB`'s premises, with the pick of the bytes the operation reads
  (``AtomicUBSome.pickedLoad, reveal),
  (``AtomicUBSome.pickedExchange, reveal),
  (``AtomicUBSome.pickedCas, reveal)]

/-- `CStep.step`'s alloc witness: `alloca_huge_ub`, lifted. -/
theorem cstep_alloc_witness (E : EnvSpec) (log : List Event) (fp : Footprint) (c : ExprCont) (k : Cont)
    (stk : List Frame) (m : Mem) :
    CStep SemTestsVla.LV E (.run (.expr (SemTestsVla.allocE (2 ^ 47) fp) c k SemTestsVla.actA stk m) log) none
      (.run .wrong (log ++ [])) :=
  .step (SemTestsVla.alloca_huge_ub log E fp c k stk m) (fun h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

/-- `CStep.step`'s reveal witness: `asm_place_ub`, lifted. -/
theorem cstep_reveal_witness (L : Linked) (E : EnvSpec) (log : List Event) (info : LeanCFrontend.Ast.AsmInfo)
    (k : Cont) (a : Act) (stk : List Frame) :
    CStep L E (.run (.expr (.val (.int 0) []) (.asmOp info #[] #[SemTestsDeep.asmIntIn] [none] 0) k a stk
      SemTestsDeep.mFullR) log) none (.run .wrong (log ++ [])) :=
  .step (SemTestsDeep.asm_place_ub L E log info k a stk) (fun h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
    (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h)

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
  (``Step.envPlaceUB, [(.reveal, ``SemTestsDeep.env_read_place_ub, ``SemTestsDeep.mFr_no_reveal)]),
  (``Step.stmtExprUB, [(.alloc, ``SemTestsCompLit.stmt_expr_alloc_ub, ``SemTestsCompLit.big_unplaceable)]),
  (``Step.gotoInUB, [(.alloc, ``SemTestsCompLit.stmt_expr_goto_inside_ub, ``SemTestsCompLit.big_unplaceable)]),
  (``Step.asmPlaceUB, [(.reveal, ``SemTestsDeep.asm_place_ub, ``SemTestsDeep.full_not_placed)]),
  (``Step.asmS0PlaceUB, [(.reveal, ``SemTestsDeep.asm_s0_place_ub, ``SemTestsDeep.full_not_placed)]),
  (``CStep.step, [(.alloc, ``cstep_alloc_witness, ``SemTestsVla.huge_unplaceable),
    (.reveal, ``cstep_reveal_witness, ``SemTestsDeep.full_not_placed)]),
  (``RedUB.litZeroBFUB, [(.reveal, ``SemTestsCompLitBF.lit_bf_zero_place_ub, ``SemTestsBitfields.memFr_no_reveal)])]

/-- The `alloc`, `reveal` and `both` entries whose witness is still to
come, with their class (checked against `table`) and the issue that
tracks them. -/
def pending : List (Name × Class × Nat) :=
  [(``Step.gotoUB, .alloc, 444), (``Step.switchEnterUB, .alloc, 444), (``Step.callUB, .alloc, 444),
    (``Step.callInUB, .alloc, 444), (``Step.exprUB, .reveal, 444), (``Step.exprUBSome, .reveal, 444),
    (``Step.volUB, .reveal, 444), (``Step.atomicUB, .reveal, 444), (``Step.atomicVolUB, .reveal, 444), (``Step.atomicHitUB, .reveal, 444),
    (``Step.initVolUB, .reveal, 444), (``Step.initBFUB, .reveal, 444), (``Step.exprAggUB, .reveal, 444),
    (``Step.volRMWUB, .reveal, 444), (``CStep.bootUB, .reveal, 444),
    (``RedUB.placed, .reveal, 444), (``RedUB.picked, .reveal, 444),
    (``Step.atomicUBSome, .reveal, 444), (``AtomicUBSome.pickedRMW, .reveal, 444), (``AtomicUBSome.pickedLoad, .reveal, 444),
    (``AtomicUBSome.pickedExchange, .reveal, 444), (``AtomicUBSome.pickedCas, .reveal, 444), (``RedUB.volCplxLoad, .reveal, 444), (``RedUB.nullptrAccess, .reveal, 444),
    (``RedUB.bitField, .reveal, 444), (``RedUB.held, .reveal, 444), (``RedUB.earlyRead, .reveal, 444),
    (``RedUB.litStoreBFUB, .reveal, 444), (``CStep.bootParamsUB, .alloc, 444)]

/-- The other constructors of `Step` and `CStep` (for `Step.call`, see
`CallStep`). -/
def excluded : List Name := [
  ``Step.nullSeq, ``Step.nullSeqEnd, ``Step.nullEnd, ``Step.nullWhile, ``Step.nullDo, ``Step.nullForStep,
  ``Step.nullFor, ``Step.nullStop, ``Step.exprS, ``Step.block, ``Step.initS, ``Step.initAgg, ``Step.initNil,
  ``Step.initStore, ``Step.initZero, ``Step.initZeroVol, ``Step.initZeroSplit, ``Step.initString,
  ``Step.initStoreBF, ``Step.initZeroBF, ``Step.initBFV, ``Step.initBFIndet, ``Step.iteS, ``Step.whileS,
  -- The order of an initialiser list's values (issue #688): no UB rule.
  ``Step.initEarly, ``Step.initSlotsEarly, ``Step.initHoldV, ``Step.initSlotsStep, ``Step.initSlotsHeld,
  ``Step.initSlotsHeldBF, ``Step.initSlotsSplit, ``Step.initSlotsNil,
  ``Step.doS, ``Step.forS, ``Step.forNone, ``Step.breakS, ``Step.continueS, ``Step.retNone, ``Step.retSome,
  ``Step.switchS, ``Step.labelS, ``Step.caseS, ``Step.defaultS, ``Step.nullSwitch, ``Step.gotoLeave,
  ``Step.gotoS, ``Step.vlaBoundS, ``Step.vlaBoundV, ``Step.vlaAllocS, ``Step.vlaAllocV, ``Step.vlaFreeS,
  ``Step.vlaExitS, ``Step.vmDeclS, ``Step.vmStaticS, ``Step.alloca, ``Step.exprStep, ``Step.trap, ``Step.vol,
  ``Step.atomic, ``Step.atomicVol, ``Step.discardV, ``Step.discardL, ``Step.iteV, ``Step.whileV, ``Step.doV,
  ``Step.forV, ``Step.forStepV, ``Step.switchV, ``Step.switchSkip, ``Step.retV, ``Step.initV, ``Step.initVol,
  ``Step.initAggV, ``Step.retInternal, ``Step.retInternalMem, ``Step.retInternalMemMissing, ``Step.tmpsEnd, ``Step.retOut, ``Step.retOutMem, ``Step.retOutMemMissing,
  ``Step.retOutMemGone, ``Step.extRet, ``Step.callIn, ``Step.callInVol,
  ``Step.exit, ``Step.abort, ``Step.envIdle, ``Step.envStep, ``Step.envBad, ``Step.stmtExprS,
  ``Step.stmtExprEnd, ``Step.stmtExprVal, ``Step.stmtExprLoc, ``Step.stmtExprVoid, ``Step.gotoInLeave,
  ``Step.gotoInS, ``Step.asmS, ``Step.asmNext, ``Step.asmEnter, ``Step.asmS0, ``Step.asmRet, ``Step.asmStep,
  ``Step.asmIdle, ``Step.asmTrap, ``Step.asmBad, ``Step.volRMW, ``Step.initIndet, ``Step.initNullptr,
  ``Step.pragmaS, ``Step.call, ``CStep.boot, ``CStep.mainRet,
  -- The placement refusal at a return (C2b), with or without a result object: a fault, `State.refused`, not UB.
  ``Step.retOutRefused, ``Step.retOutMemRefused, ``Step.retOutMemMissingRefused, ``Step.retInternalMemRefused]

/-- Whether a constructor's target, reduced, names `State.wrong`; the
binders in it whose type mentions `State` or `CState` (states it passes
on); and, for each premise of an inductive relation, the relation and its
last argument. -/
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

/-- Whether a constant is from a test module (or this one). -/
def inTests (c : Name) : MetaM Bool := do
  let env ← getEnv
  pure <| match env.getModuleIdxFor? c with
    | some i => decide ((env.header.moduleNames[i.toNat]!.toString.splitOn "SemTests").length > 1)
    | none => true

/-- See `usedLemmas`. -/
partial def usedLemmasAux (todo : List Name) (seen : NameSet) : MetaM NameSet := do
  match todo with
  | [] => return seen
  | n :: rest =>
    if seen.contains n then return ← usedLemmasAux rest seen
    let seen := seen.insert n
    unless ← inTests n do return ← usedLemmasAux rest seen
    let more := match (← getEnv).find? n with
      | some (.thmInfo t) => t.value.getUsedConstants.toList
      | some (.defnInfo dd) => dd.value.getUsedConstants.toList
      | _ => []
    usedLemmasAux (rest ++ more) seen

/-- The constants a term uses, through the test modules' lemmas
(breadth first, so the result does not depend on the order of visits). -/
def usedLemmas (e : Expr) : MetaM NameSet := usedLemmasAux e.getUsedConstants.toList {}

/-- Open the existential binders of `e` and pass on the body and the
opened variables. -/
partial def openExists (e : Expr) (xs : Array Expr) (k : Expr → Array Expr → MetaM Bool) : MetaM Bool := do
  if e.isAppOfArity ``Exists 2 then
    let .lam nm ty b bi := e.appArg!.consumeMData | return false
    withLocalDecl nm bi ty fun x => openExists (b.instantiate1 x) (xs.push x) k
  else k e xs

/-- Whether `cert`'s statement is exactly the cause `cl`, its quantified
variables the relation's own arguments: for `alloc`,
`¬ ∃ pl, Mem.Consistent (Mem.alloc …).1 pl`; for `reveal`,
`¬ ∃ m₁ base, Mem.Reveal M b m₁ base` or
`¬ ∃ m₀, Mem.RevealMore M m₀ ∧ m₀.AllPlaced`, with no allocation. -/
def certFor (cl : Class) (cert : Name) : MetaM Bool := do
  let some ci := (← getEnv).find? cert | return false
  forallTelescope ci.type fun _ concl => do
    let concl ← instantiateMVars concl
    unless concl.isAppOfArity ``Not 1 do return false
    openExists concl.appArg! #[] fun p xs => do
      let has (e : Expr) (k : Name) := (e.find? (·.isConstOf k)).isSome
      let free (e : Expr) := !xs.any fun x => (e.find? (· == x)).isSome
      match cl with
      | .alloc =>
        let mm := if p.isAppOfArity ``Mem.Consistent 2 then p.appFn!.appArg! else default
        pure (xs.size == 1 && p.isAppOfArity ``Mem.Consistent 2 && p.appArg! == xs[0]! && free mm &&
          mm.isAppOfArity ``Prod.fst 3 && mm.appArg!.isAppOf ``Mem.alloc &&
          !has p ``Mem.Reveal && !has p ``Mem.RevealMore)
      | .reveal =>
        if xs.size == 2 && p.isAppOfArity ``Mem.Reveal 4 then
          let as := p.getAppArgs
          pure (as[2]! == xs[0]! && as[3]! == xs[1]! && free as[0]! && free as[1]! && !has p ``Mem.alloc)
        else if xs.size == 1 && p.isAppOfArity ``And 2 && p.appFn!.appArg!.isAppOfArity ``Mem.RevealMore 2 &&
            p.appArg!.isAppOfArity ``Mem.AllPlaced 1 then
          let rm := p.appFn!.appArg!
          pure (rm.appArg! == xs[0]! && p.appArg!.appArg! == xs[0]! && free rm.appFn!.appArg! && !has p ``Mem.alloc)
        else pure false
      | _ => pure false

/-- Unfold the local definitions (`have`, `let`) a proof starts with. -/
partial def openLets (e : Expr) : Expr :=
  let e := e.consumeMData.headBeta
  match e with
  | .letE _ _ v b _ => openLets (b.instantiate1 v)
  | _ => e

/-- The proof of a witness, its binders opened: the application it ends in. -/
def witnessApp (wn : Name) : MetaM Expr := do
  let some ci := (← getEnv).find? wn | throwError "the witness {wn} does not exist"
  let some v := (match ci with | .thmInfo t => some t.value | .defnInfo dd => some dd.value | _ => none)
    | throwError "the witness {wn} has no proof"
  lambdaTelescope v fun _ b => pure (openLets b)

/-- Whether the witness `wn` of `c` fires for `cause` through `cert`: its
proof is an application of `c` with a negated premise whose proof uses
`cert`, or (a lifted rule) with an argument that is an application of
another witness for the same cause and `cert`. -/
def witnessOK (c : Name) (cause : Class) (wn cert : Name) : MetaM Bool := do
  -- A concrete witness: no hypothesis to assume the failure from.
  let some wi := (← getEnv).find? wn | return false
  let hyp ← forallTelescope wi.type fun xs _ => xs.anyM fun x => do isProp (← inferType x)
  if hyp then return false
  let app ← witnessApp wn
  unless app.getAppFn.isConstOf c do return false
  let some ci := (← getEnv).find? c | return false
  let args := app.getAppArgs
  forallTelescope ci.type fun xs _ => do
    if xs.size != args.size then return false
    for i in [0:xs.size] do
      let ty ← inferType xs[i]!
      if ty.isAppOfArity ``Not 1 then
        if (← usedLemmas args[i]!).contains cert then return true
      if let .const w _ := (openLets args[i]!).getAppFn then
        if w != wn && (witnesses.any fun (_, ws) => ws.any fun (cl, w', ct) => w' == w && cl == cause && ct == cert) then
          return true
    return false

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
  -- a `both` entry has two witnesses; a `neither` entry has neither.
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
          unless ← certFor cause cert do throwError "{cert} does not state the cause {repr cause} of {c}"
          unless ← witnessOK c cause wn cert do
            throwError "the witness {wn} is no hypothesis-free application of {c} whose failing premise {cert} proves"
      | none, some (pc, n) =>
        unless pc == cl do throwError "{c} is pending as {repr pc} but classified {repr cl}"
        unless n > 0 do throwError "{c} is pending without an issue"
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
  -- A rule that passes on a state another classified relation gives has
  -- every class of that relation's entries.
  for (c, cl) in table do
    if [``Step, ``CStep].contains c.getPrefix then
      let (_, st, src) ← targetInfo c
      for x in st do
        for (y, r) in src do
          unless y == x do continue
          let some (.inductInfo iv) := (← getEnv).find? r | continue
          for d in iv.ctors do
            if let some dl := table.lookup d then
              unless cl == .both || dl == .neither || dl == cl do
                throwError "{c} lifts {d}, so it must cover the class {repr dl}"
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
