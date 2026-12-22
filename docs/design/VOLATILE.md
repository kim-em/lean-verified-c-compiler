# Volatile: milestones and the flip conditions

The compiler accepts no `volatile` object today. The checker `Typed` has a `vol` flag (#1190), but `Typed.check`, and with it every top-level statement, sets it to `false`. This file lists the steps that lead to turning it on (c-2c), and the conditions that must hold before that is done. It is a plan, not part of the trusted base.

## Landed
- c-1c-ii-a, c-1c-ii-b and c-1c-iii (#970, #991, #1000): ordinary IR accesses to volatile bytes are undefined; `Emit.layout` takes the link's volatile ranges.
- #998 A, B and C (#1023, #1031, #1039): label avoidance, and calls, entry and cleanup.
- c-2b-i (#1136): `vols_in` and `vols_correspond` for any volatile objects.
- c-2a-i (#1079, in #1209): the `VolAccAt`/`OrdAccess` premise at ordinary access sites.
- c-2a-iii-1 (#1146, in #1197): the lowering emits volatile loads, stores and read-modify-writes.
- c-2a-iii-0 (#1190, TRUSTED): the `vol` flag in `Typed` and `Slice` (`sliceV?`).
- c-2a-ii (#1271, TRUSTED): `VolAccAt` from the designation invariant. `InvAt.novol` is deleted. `VolTouchAgg` and `Block.VolAggAt` count arrays of volatile elements (C17 6.7.3p7).
- c-2a-iii-2a (#1256): `vol` threaded through the lowering typing. Sites still fixed at `vol := false` carry the comment `-- vol := false: generalised by c-2a-iii-2 M3`.
- c-2a-iii-2b-0 (#1298): the operand shape of volatile nodes in `GR` (`VolOK`, `IsLv`, `VolKids`). `Progress/Static.lean` still discharges it at `NodeOK` nodes with `nodeOK_not_volOK`, which iii-2b replaces.

## Planned
- c-2a-iii-2b: `NodeOK`/`GR` admit volatile scalar loads and assignments (`VolOK`) at every flag; progress through `Step.vol`/`volUB`; the `Step.vol` cases of preservation made real (Pres, Jumps, and the memory facts of the lowering invariant); the fixed sites made generic where they can be; progress at a concrete volatile load redex, with the progress invariant proved (the load progress part of the cstep test). The static facts (`Progress/Static.lean`), `src_ok`, `SInvGR.step` and `SInvAt.step` stay at `vol := false` for iii-2b-1, since `Typed` at `vol := true` admits volatile read-modify-writes that `NodeOK` does not admit yet.
- c-2a-iii-2b-1: `UnitsAt` gives the units' typing at `vol`, which entering a function and a `goto` need; every pin naming iii-2b-1 removed. In two PRs. Part 1 (#1361) makes `enter_fun`, `enter_funVa`, `body_good`, `goto_kept`, `GoodStepAt.store`, `GoodStepAt.storeOK` and `GoodStepAt.initCtx` generic. Part 2 makes the static facts (`Progress/Static.lean`), `src_ok`, `SInvGR.step`, `SInvAt.step`, `SInvAt.star` and `SJInvAt.star` generic. `UnitsAt` gains the received parameter types (`incomingTy`) and `noVolObj`, which says no parameter or automatic local has a volatile part (`AutoNoVol`). Intake builds `noVolObj` from the `Slice` refusal of volatile parameters and locals, which holds at every flag. The progress interface `progress_units` (and `ProgressUnits`) takes `AutoNoVol` as a hypothesis, discharged from `InSlice`. `GoodCAt`'s `.init` context records the automatic object it initialises, at every flag. `VolOK` asks only that the node type and the operand type have one slice type (`sliceV?`), not that they are equal as `CType`s, since `VolStep` reads and writes at the operand type; iii-2c may need to re-derive pointee and chunk facts from it.
  The dismissals of volatile entry and initialisation stay, since the first flip refuses volatile parameters and automatic locals (c-2c PR 2, ruling L2). Each is labelled `-- vol := false: generalised by c-2a-iii-2d`, and iii-2d makes them real. Each is derived from `AutoNoVol`, never from `vol := false` typing:
  - `internalVol`, `internalVa`, `callInVol` (`SInvGR.step` and `JInv.step_gr`), through `def_noVolParam` (`UnitsAt.noVolObj`);
  - `initVol` (`SInvGR.step`), and `initVol` in the lowering's `memGrow_step`, `objPos_step` and `funBlocks_step`, through `GoodCAt.init_notVol` (`UnitsAt.noVolObj`, or `ObjsNoVol.auto`).
  Part 2 derives the static facts at `vol := true` from the typing:
  - A volatile lvalue conversion or simple assignment is a volatile access (`VolOK`, through `volOK_facts`).
  - A read-modify-write is of a non-volatile lvalue, by the refusal of volatile read-modify-writes at every `vol` (`Typed.node'`, #1346), so `NodeOK` need not admit a volatile one.
  It has no pins left.
- c-2a-iii-2c: fully generic preservation, and volatile load and store simulation (the `OwnAt.vload`/`vstore` heads), replacing every load/store dismissal. Includes the load simulation part of the cstep test. In two PRs.
  - iii-2c-1: the invariant's steps are stated generic in `vol` (`InvAt.step`, `InvAt.cstep`, `InvAt.star`, `objPos_step`, `funBlocks_step`, `memGrow_step`, `volDeclOK_step`, `globalTys_step`, `volSyms_step`, `stateLocals_step`, the environment and return steps, `RelAt`, `MatchedAt`, `RelAt.step`, `RelAt.reach`, `rel_progress`). Four of the environment and callback steps (`envBad_step`, `callIn_step`, `callInUB_step`, `wait_step`) still take the pipeline's lowering (`lowerAt`), which refuses units that use or define volatile globals until c-2c, so they are vacuous at `vol := true` for those units until then; the other environment steps take no lowering. The runtime match and the heads gain the volatile load and store (`MRAt.vload`, `MRAt.vassign`, `OwnAt.vload`, `OwnAt.vstore`), and `LowRAt.decomp` has arms for the lowered `vload`/`vstore` (`dec_vload`, `dec_vassign`) in place of dismissals; their typing premise is still pinned at `vol := false`, so they are reached only once iii-2c-2 threads `vol` through the decomposition. The ordinary `load` and `store` (`LowRAt`, `MRAt`, `OwnAt`) carry the lvalue's non-volatility, a fact of the code the lowering emits (`ldInstr`/`stInstr`, whose plain access is the non-volatile branch), so the ordinary load and store heads no longer dismiss a volatile access by `vol := false` typing. The one dismissal left of the volatile heads is `exprCode_step`'s (`tr_not_volHead`).
  - iii-2c-2: the volatile heads' step: a successful access (`Lc.Step.vol` matched by `C.Step.vol`, with the same event), a failed one (`Lc.Step.volUB`, an invalid or null address, matched by C's `Step.volUB`), and C's silent failure on conflicting accesses (C17 6.5p2); every remaining pin generic, and the cstep load simulation test. Its pins are the lowering invariant's and simulation's sites, whose generalisation needs the volatile lowering heads:
    - `Lower/CallCatchUp.lean`: `MCalleeAt.catchUp`, `MArgsAt.catchUp`.
    - `Lower/CallSearch.lean`: `callSearch`, `exprMatch_call`.
    - `Lower/CatchUp.lean`: `intConst_valR`, `sizeofType_valR`, `alignofType_valR`, `LowRAt.catchUp`, `LowLAt.catchUp`, `MRAt.catchUp`, `MLAt.catchUp`.
    - `Lower/ExprAggCopy.lean`: `copy_aggSteps`, `copy_aggHeadOp`, `copy_aggHead`.
    - `Lower/ExprCall.lean`: `CallSearchAt`, `discard_handoff`, `exprMatch_call_of`.
    - `Lower/ExprDecomp.lean`: `DecompAt`, `DecompAt.own`, `DecompAt.ownL`, `dec_load`, `dec_vload`, `dec_oneR`, `dec_oneL`, `dec_twoG`, `DRAt`, `DLAt`, `DCAt`, `dec_toVoid`, `dec_nullPtr`, `dec_ptrToInt`, `dec_intToPtr`, `dec_convInt`, `dec_unary`, `dec_builtin`, `dec_vaStart`, `dec_vaEnd`, `dec_logNot`, `dec_toBool`, `dec_arith`, `dec_cmpPtr`, `dec_cmpInt`, `dec_ptrAdd`, `dec_ptrDiff`, `dec_assign`, `dec_vassign`, `dec_compound`, `ptrCompound_idx`, `ptrCompound_idx_valOk`, `dec_ptrCompound`, `dec_incDec`, `dec_ptrIncDec`, `dec_logAnd`, `dec_logOr`, `dec_condVoid`, `dec_condVal`, `dec_fltConv`, `dec_fneg`, `dec_farith`, `dec_fcmp`, `dec_fcompound`, `dec_fincDec`, `dec_comma`, `dec_call`, `dec_ovf`, `dec_copy`, `dec_assignAggOp`, `assignAgg_unfold`, `dec_assignAgg`, `call_args_typed`, `LowRAt.decomp`, `LowLAt.decomp`, `CalleeRAt.decomp`, `LowArgsAt.decomp`, `dec_seqd`, `dec_ptrAddTail`, `MRAt.decomp`, `MLAt.decomp`, `MCalleeAt.decomp`, `MArgsAt.decomp`.
    - `Lower/ExprDone.lean`: `InvAt.cu`, `InvAt.decomp`.
    - `Lower/ExprDoneCond.lean`: `done_cuD`, `done_discard`, `done_cond`.
    - `Lower/ExprFacts.lean`: `ExprFactsAt`.
    - `Lower/ExprFlt.lean`: `conv_src_ty`, `itof_src`, `head_fneg`, `head_farith`, `head_fcmp`, `head_fltConv`.
    - `Lower/ExprInit.lean`: `done_init`.
    - `Lower/ExprMemcpy.lean`: `copy_start`.
    - `Lower/ExprMid.lean`: `midStep`.
    - `Lower/ExprMidEnter.lean`: `own_enter`, `exprMatch_step_all`.
    - `Lower/ExprOverflow.lean`: `ovf_start`.
    - `Lower/ExprOwn.lean`: `srcT_expr`, `tr_node`, `tr_nodeFl`, `head_unary`, `head_builtin`, `head_arith`, `head_convInt`, `head_ptrToInt`, `head_ptrDiff`, `head_cmpPtr`, `head_cmpInt`, `head_load`, `head_assign`, `head_intToPtr`, `head_steps`.
    - `Lower/ExprOwnMore.lean`: `head_logNot`, `head_toBool`, `head_condValRight`, `head_logRight`, `own_headOK`.
    - `Lower/ExprPtrConv.lean`: `ptrConv_conv`.
    - `Lower/ExprRet.lean`: `fullRet_step`.
    - `Lower/ExprStepAtTests.lean`: 1 example.
    - `Lower/ExprStepOf.lean`: `ownL_step`, `MidEnterAt`, `srcT_not_vload`, `srcT_not_vassign`, `tr_not_volHead`, `exprCode_step` (its signature and its volatile-head arm), `exprMatch_step_of`, `exprMatch_step`.
    - `Lower/ExprSwitch.lean`: `done_switch`.
    - `Lower/ExprVa.lean`: `va_startHead`, `va_endHead`.
    - `Lower/InitString.lean`: `stmtFacts_stmt_of_call`.
    - `Lower/InitZero.lean`: `zrun_cstar`.
    - `Lower/LowRTy.lean`: `lowR_valOk`, `lowR_valOkT`.
    - `Lower/MatchTests.lean`: 5 examples.
    - `Lower/SimCall.lean`: `call_reach`.
    - `Lower/SimStmtCtl.lean`: `StmtIHAt`, `StmtIHAt.via`, `null_run`.
    - `Lower/SimStmtExpr.lean`: `CallHAt`, `expr_dispatch`, `start_stay`, `expr_run`, `ite_run`, `retSome_run`, `switch_run`, `while_run`, `forTest_run`, `null_ahead`.
    - `Lower/SimStmtInit.lean`: `init_run`, `initNil_init`, `initStore_init`.
    - `Lower/SimStmtMain.lean`: `ZeroRunHAt`, `ZeroHAt`, `StmtIHAt.via_any`, `init_case`, `init_any_run`, `stmtExpr_run`, `stmtFacts_stmt`.
    - `Lower/StepParts.lean`: `HeadStepsAt`, `StepPartsAt`, `MidStepAt`.
    - `Lower/StepPartsProof.lean`: `done_forStep`, `done_step`.
    - `Lower/StmtAt.lean`: `stmtAt_reach`, `msAt_reach`.
    - `Lower/StmtAtTests.lean`: 6 examples.
- c-2a-iii-2d: a volatile scalar automatic initialisation lowers to `vstore`; volatile parameters get their entry writes. A `const volatile` initialisation is refused.
- c-2a-iii-3: volatile read-modify-writes: `GR` admits them, with their operand shapes (`VolRMWRedex`); progress through `Step.volRMW`/`volRMWUB`; the `volRMW` cases of preservation made real (Pres, Jumps, and the memory facts of the lowering invariant); their lowering simulation; the read-modify-write parts of the cstep test, progress and simulation. A second flip then lifts the refusal of volatile read-modify-writes.
- c-2b-ii: `Main.volsCovered` proved for volatile globals rather than from `global_noVol`.
- c-2c: set `vol := true` in `Typed.check` and admit volatile objects in `Slice.checkLocal` and the global gate, for volatile integer and pointer-object scalars and arrays of them. This one is TRUSTED.

## D1
No proof dismisses a volatile load, store or read-modify-write site by `vol := false` typing, and no "no volatile read-modify-write" premise is ever added, not even a temporary one. A site that cannot be generalised yet is pinned at `vol := false`, with a comment naming the slice that removes the pin: `-- vol := false: generalised by c-2a-iii-2b-1` or `c-2a-iii-2c`. iii-2b removed every `c-2a-iii-2 M3` pin, generalising the site or renaming it to the slice that can. The names of the instances at `vol := false` (`SInv`, `GoodS`, `TInv`, `Inv` and the like) are not pins: the top-level statements use them, and stay at `vol := false` until c-2c.

## Before c-2c sets `vol := true`
The first flip refuses at `vol := true` volatile read-modify-writes (compound assignments and `++`/`--`, of integers and of pointers, on a volatile lvalue), volatile parameters and volatile local initialisers. The parameter and initialiser refusal lands with the flip, in the same PR. A second flip, after iii-3, lifts the read-modify-write refusal; a later one, after iii-2d, lifts the other.
1. No site is fixed at the flag off: `git grep -n 'generalised by c-2a-iii-' -- '*.lean' | grep -v 'generalised by c-2a-iii-2d'` finds nothing. The `c-2a-iii-2d` labels are excluded, since they mark the dismissals of the refused parameters and initialisers; every other label blocks the flip.
2. No volatile load or store case of `TInvAt.cstep` is vacuous. Tests on main cover two parts, each with the progress premise `hsi` proved, not assumed: progress at a volatile load (iii-2b), and `TInvAt.cstep` and the lowering simulation at a volatile load step (iii-2c).
2a. Before the second flip, also the read-modify-write parts (iii-3): progress at a volatile read-modify-write, and `TInvAt.cstep` and the lowering simulation at one.
3. Pointers to volatile, including pointers to volatile structures and unions, stay refused, even though `sliceV?` admits them at `vol := true` (#1190 (a)).
4. `Slice.compInitStep`'s `.store` exemption is replaced (#1190 (b)).

## Known limits
- Volatile read-modify-writes: refused at `vol := true` until iii-3 and the second flip (a logged completeness limit).
- Volatile parameters and volatile local initialisers: refused at `vol := true` until iii-2d and a later flip (a logged completeness limit).
- Bit-fields, `va_list` and compound literals: `Typed` refuses them at every flag, so they are refused when volatile too. Extending the access coverage to them is #1225.
- `extern volatile T a[];` (an array of unknown size): refused until its size can be taken from the linked definition (#1207).
- Thread-local volatile objects: #1213.
