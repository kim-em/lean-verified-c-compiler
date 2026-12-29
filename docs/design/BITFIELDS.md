# Bit-fields: the compiler slice

Status: **design note for the bit-field slice**, written on 2026-12-25
against `main` at `f3f7616e9`. It fixes the intermediate forms, the PR
sequence and the interim refusals. The C semantics is merged
(`VerifiedCCSpec/C/BitField.lean`; the rules `Red.bfLoad`,
`Red.bfAssign`, `Red.bfAssignIndet`, `Red.bfCompound`, `Red.bfIncDec`,
`Step.initBFV`, `Step.initBFIndet` and their undefined cases in
`VerifiedCCSpec/C/Expr.lean` and `Step.lean`; docs/C-SEMANTICS.md,
*Bit-fields*). This note does not change it.

## 1. Why new instructions

A bit-field cannot be lowered to a plain load, shift and mask, then a
plain store, of its bytes. The `Lc` and `Cfg` rules run on the C
semantics' memory, and their operators are undefined on an
indeterminate operand, so:

- a copy of an indeterminate field, defined in C (`Red.bfAssignIndet`),
  would be undefined in `Lc`;
- a store's choice of the other bits of an indeterminate byte it
  rewrites (`Mem.BFWrite`'s `fill`) has no `Lc` counterpart;
- a multi-byte `Mem.Load` of partly indeterminate bytes gives `.mixed`
  where `Mem.BFRead` gives `.undef`.

So `IR.Instr` has two bit-field instructions whose block rules share the
C semantics' read and write memory operations (`Mem.BFRead`,
`Mem.BFWrite`, section 2). Their access checks differ: C also rejects
a footprint conflict (`BFClash`, C17 6.5p2), which the IR does not
check, and the volatile checks differ in granularity (below). Selection expands
them into existing `Mx` byte loads, shifts, masks and stores (BF-2), so
`Mx` gains no form and emission is untouched.

## 2. The intermediate forms

| instruction | rule | C rule |
|---|---|---|
| `bfload x p bf sz` | `InstrStep.bfload`: `Mem.Resolve` of the `sz`-byte structure or union at `p` (alignment 1, as `C.BFAt`), `NoVolHit`, `Mem.commit`, `Mem.BFRead` | `Red.bfLoad` |
| `bfstore p v bf sz false` | `InstrStep.bfstore`: as `bfload`, and `Block.BFWritable` (the field's bits, mask-level), `Mem.BFWrite` | `Red.bfAssign`, `Red.bfAssignIndet` |
| `bfstore p v bf sz true` | `InstrStep.bfinit`: as `bfstore` without `BFWritable`, into the current instance of one of the activation's slots only (as `init`) | `Step.initBFV`, `Step.initBFIndet` |

The rules' further premises:

- **The layout** is one the slice admits (`BFOk`): a positive width,
  its bytes (`C.bfCoverOff`, `C.bfCoverLen`) within the `sz` bytes.
- **The temporary's type** holds every value of the field
  (`bfload`'s `Sty.IntFits` premise; the field's declared type does).
- **The stored value** (`BFStoreVal`) is an integer, written as it is
  (`Mem.BFWrite` reduces it to the field's width), or an indeterminate
  value (`C.bfIndetVal`), which writes any value of the field's width,
  as `Red.bfAssignIndet` does.
- **Volatile bits, at byte granularity** (ruling on BF-1):
  `NoVolHit` is asked of the whole bytes that hold the field. C's check
  (`C.BFTouch`) is a different one, not a weaker one: it judges the
  access by the lvalue's designation where that names an object of the
  field's structure or union holding the field's bytes, and otherwise
  by the field's own bits (`VolTouch` under the field's mask). The two
  can differ either way: a field sharing a byte with a volatile bit of
  another member fails `NoVolHit` without touching a volatile object in
  C, and a named access through a volatile union member can touch one
  in C where another member supplies a non-volatile leaf for each bit.
  The flat machine's volatile bytes (`FlatLayout.vols`) are
  byte-granular, so the bridge needs `NoVolHit`. Where the two differ, the
  load and store heads accept either (`BfLoadVolOK`; `head_bfload`, `head_bfassign`), and BF-5 discharges that at
  run time (section 4).

The flat machine (`FAct.instr`) reads the field's bytes, and a store
writes back their merge with the new value (`C.bfMerge`); an access
whose bytes run past `2 ^ 64` is undefined, as `va_start`'s is (no
object of the source does, `C.Mem.addrBound`). The bridge
relates the two (`Bridge/BitField.lean`: `MemInv.bfRead_sim`,
`MemInv.bfWrite_sim`; `instr_sim`'s cases). A byte the source holds as
an integer is the flat byte, so the source's value is the flat one or
indeterminate; an indeterminate byte the source writes back takes the
flat byte as its `fill`.

**Selection** (BF-2) lowers each form by a fixed rule
(`Rules.bfLoadRule`, `bfStoreRule`), not a table pattern, into existing
`Mx` instructions; `Mx` and emission are unchanged. Its proof is
`Proof/Select/BitField.lean` (`bfload_flat`, `bfstore_flat`).

- **A load** (`Rules.bfLoadCode`) reads the bytes that hold the field
  one at a time (zero-extended byte loads), exactly the flat load's,
  combines them in one register, and shifts the field's bits down to
  bit 0, up to bit 63 and down again, arithmetically for a signed field
  (its sign extended), into the destination, last.
- **A store** (`Rules.bfStoreCode`) reads every byte that holds the
  field, as the flat store does, clears the field's bits, adds the
  value's low `width` bits (the value extended to 64 bits by its
  signedness) at the field's position, then stores the bytes one at a
  time. An initialisation (`init`) has the same code. Reading only the
  bytes whose bits it partly overwrites (`C.bfKept`) would save one read
  for each byte the field fills completely: an optimisation,
  docs/OPTIMISATIONS.md, B9b (ruling on BF-2). The extra reads touch
  only the bytes the field covers (`C.bfCoverOff`, `C.bfCoverLen`),
  which the C store (`Mem.BFWrite`) also reads and writes; that these
  bytes lie in the field's memory location matters only for races
  (C17 3.14, 5.1.2.4p4 and p25). An access to a volatile object is observable (C17
  5.1.2.3p6; what constitutes one is implementation-defined, 6.7.3p8),
  so an extra read of a volatile byte would add one. This rests on
  volatile bit-field objects staying refused: the rules' `NoVolHit` over
  the bytes; the flat step and the selected code's ordinary byte
  accesses go wrong on a reserved byte (the ordinary caller's reserved
  bytes include the flat machine's volatile ones; ordinary reserved-byte
  rejection is `Select.BitFieldTests.sel_bf_reserved`); and BF-5's
  refusal of volatile bit-field members (section 4).
- **Read-modify-write order.** Every read of a field byte in a store's
  code precedes every write of one (the mask, the extension and the
  shifts run between them), and no unrelated IR instruction or foreign
  step runs between them in the sequential model: the sequence is one
  IR instruction's, and `Mx` is sequential. So, from a successful flat
  step, its outcome is the one-step flat store's, the bits of a
  neighbouring field that shares a byte included (`bfstore_flat`).
  Concurrency is BF-5's and milestone 10's: adjacent nonzero-width
  bit-fields of a structure are one memory location (C17 3.14), so
  another thread's access to a neighbour in the same run, with neither
  access happening before the other, is a data race (C17 5.1.2.4p4,
  p25); union members that overlap are the concurrency design's own
  rule.
- **The range guard** (`Rules.BfSel`, checked by `Select.scaleOkB` in
  `ShapeExtra.check`, which refuses the unit before selection runs):
  the selected code is correct for a field of positive width whose bytes
  number at most 8, so that the field and its shift fit one 64-bit
  register; that is a premise of `bfload_flat` and `bfstore_flat`, and
  `selInstr` called directly on another layout still gives code. This
  is a guard, not a completeness limit: BF-2 adds no restriction beyond
  BF-3's accesses (`Typed.bfMemberOk` admits accesses only to such
  layouts). The layout profile can still describe a field covering 9
  bytes (a packed 64-bit member at bit 1 of an unpacked structure,
  docs/PROFILE.md); the refusal of accesses to it is recorded when BF-5
  documents admission.
- One byte at a time: wider accesses are an optimisation,
  docs/OPTIMISATIONS.md, B9a.

## 3. The PRs

Each PR refuses downstream what it does not yet carry, so no compiled
program changes behaviour before BF-5 admits bit-fields. BF-2 and BF-3
may run in parallel.

| PR | Scope | Trusted | State |
|---|---|---|---|
| BF-1 | section 2's forms, their `Lc` and `Cfg` semantics and every pass's structural cases; the flat semantics and the bridge's simulation (`instr_sim`); selection refuses both forms (`scaleOkB`, interim until BF-2); this note | no | #1654 |
| BF-2 | selection's expansion of both forms into existing `Mx` byte loads, shifts, masks and stores, one byte at a time (a load reads the field's bytes exactly; a store reads every byte that holds the field, as the flat store does, not only the covering bytes whose bits it only partly overwrites, `C.bfKept`), with selection's proof; the range guard `Rules.BfSel` (section 2, *Selection*) | no | #1668 |
| BF-3 | `Typed`'s facts for bit-field designators in a load, `=`, an integer compound assignment and `++`/`--` (`bf := true`); `check` pins `bf := false` until BF-5 | yes (`Typed.lean`) | #1646 |
| BF-4a | the lowering of `Red.bfLoad`, `bfAssign`, `bfAssignIndet`, `bfCompound` (in an integer computation type) and `bfIncDec` to the forms (`Lower.bfAcc`: a non-volatile designator of a non-volatile object; a store is followed by a `bfload` of the field, the value of an assignment and of a prefix `++`/`--`, so no arithmetic is done on an indeterminate value: for an indeterminate stored value it reads the defined bits the store chose, a refinement of C's `.undef`; a postfix `++`/`--` gives the value read first), the `LowRAt` constructors and their inversion, the instruction-level simulation (`BfSim`: `bfload_sim`, `bfstore_sim`); the `LowRAt` consumers that need the typing dismiss the four cases by `Typed` at `bf := false` (`BfPins.typed_bf`, each labelled `-- bf: generalised by BF-4b`: `LinChecks.lowR_ok`, `LowRTy.lowR_valOkAt` and `lowR_valOkTAt`, `SimVoid.lowR_void`, `EmitFacts.lowR_good`, `ExprDecomp.LowRAt.decomp`), the others prove their facts of them outright; still refused by the intake | no | #1681 |
| BF-4b-i | the read-back's value after a store (`BfReadBack`: the field bits `C.bfMerge` writes read back as `C.bfWrap bf x`, `bfRead_of_bfWrite`, and the lowering's read-back step `bfreadback_sim`); the leaf consumers of `LowRAt` generalised over a `bf` flag of their typing hypothesis, the bit-field cases proved at `bf := true` (`LinChecks.lowR_ok`, given the units' structures agree at `bf := true`; `LowRTy.lowR_valOkAt` and `lowR_valOkTAt`; `SimVoid.lowR_void`; `EmitFacts.lowR_good`), with the other accesses' typing at any `bf` off a bit-field designator (`BfPins`: the simp set `bf_nb`, `LowLAt.not_bf`); stacked on BF-4a and A5-4a (#1676), whose `am` flag precedes `bf` | no | #1698 |
| BF-4b-ii | the decomposition of the four forms, and the catch-up of code-free operands, at any `bf` (the four forms have code, so the catch-up dismisses them), a trailing parameter (default `false`) of `SrcTAt`, `AggSrcT`, `TRAt` and `DecompAt`, not a field of `Progress.Flags`: `SrcTAt` reads `Typed` at `bf` and, at `bf := true`, a bit-field designator (`Typed.bfLvalue`); the match's mid-states of the accesses, the designator's under its unfolded bit-field node (`MRAt.bfload`, `bfassign`, `bfcompound`, `bfincDec`) with their structural facts (`done`, `bounds`, `good`, `seqEq`, `catchUp`); the whole access a head, taken by C in one step (`OwnAt.bfload` ..; `dec_bfload` ..), and `ExprDecomp.LowRAt.decomp`'s pin replaced by the unfolding of the access and of its bit-field designator (`gr_unfoldBf`, `tr_unfoldBf`); the step consumers stay at `bf := false`; the bit-field cases' `GE`/`GR` premises cannot hold here; BF-4b-ii-b-1 introduces the indexed invariant (`GEAt`/`GRAt`), and BF-4b-ii-b-2 moves the decomposition's premises to it, which reaches the cases; stacked on BF-4b-i (#1698) and A5-4b-i (#1695) | no | #1733 |
| BF-4b-ii-b-1 | the progress invariant at `bf`: `GE`/`GR` become `GEAt`/`GRAt` at a flag `bf` (`GE`, `GR` their instances at `false`, as `SrcTAt`/`TRAt` take theirs), which at `bf := true` admit a bit-field designator (`GEAt.bitField`, `GRAt.bfd`: a non-volatile integer field, `BfDOK`, of an operand that evaluates only to a designator; the composite and member are checked by `Typed.bfLvalue` and `BFAt`, not here); as an operand of a node, only as the first operand of a load, assignment, compound assignment or `++`/`--` with the facts `BFRedex` asks of it (`BfKids`, `BfAcc`, `BfShape`), and not as a sequenced operand (`BfSeq`, `GRAt.seqd`); the whole expression may itself be one, which `expr_step` excludes by its own premise; `NodeOK` is unchanged (the designator has no `RedInSlice` redex of its own); `red_GR`, `plug_GR`, `plugRet_GR` and `decomp` hold at either flag (`plug_GR` and `plugRet_GR` with the premise `IsBfD r' → IsBfD r`: a step makes no new designator), `decomp` of an expression that is not a settled designator (`BfSettled`); an unevaluated designator unfolds (`Red.unfold`), and a settled one is no redex of its own but the operand of its access, which once its other operands are evaluated is a `BFRedex` (`bfRedex_of`) and steps or is undefined (`bf_step`: `Step.exprStep`, or `Step.exprUBSome` with `RedUB.bitField`); a settled invalid designator also has a `RedUB.bitFieldAt` witness while the access's right operand runs, but progress does not need it, since the access becomes a `BFRedex` with no step; `expr_step` at `bf := true` of a full expression that is no designator; tests in `BfProgressTests`; `SInv` stays at `false` until BF-5 | no | #1748 |
| BF-4b-ii-b-2 | the decomposition at `bf`: `ExprDecomp`/`CatchUp` take the expression invariant at the typing's `bf` (`GRAt`, `GEAt`; their inversions `ge_node`, `gr_op`, `kid1` ask, at `bf := true`, that the node is no bit-field designator, and `gr_kid'` reads a designator's operand), so `LowRAt.decomp`'s and `MRAt.decomp`'s bit-field cases are reached at `bf := true` (the catch-up's are still dismissed, the accesses having code); tests in `BfDecompTests`: the catch-up and decomposition entry points (`LowRAt`, `MRAt`, `LowLAt`, `MLAt`) at `bf := true`, each access decomposed by `LowRAt.decomp` from source and by `MRAt.decomp` generically over its operands' code (which may be empty), concluding `DecompAt` over generic premises, and the invariant on the fixtures of `BfProgressTests` (the load of `s.a`, unfolded by `gr_unfoldBf`; none at `bf := false`); a concrete decomposition is BF-4b-iii's; stacked on BF-4b-ii-b-1 (#1748) | no | #1756 |
| BF-4b-iii | the run's match: `bfload_sim`, `bfstore_sim` and `bfreadback_sim` against `Red.bfLoad`, `bfAssign`, `bfAssignIndet`, `bfCompound` and `bfIncDec`; after `bfAssignIndet` the source's result is `.undef` while the read-back is a concrete int, so the expression relation must accept that refinement where an enclosing expression consumes it (e.g. `p->c = (p->b = p->a)`); also, from BF-4b-ii-b-2's review, a concrete decomposition at `bf := true`: a lowered fixture (match, typing and invariant) of an access with an operand's code pending (e.g. `p->a`, the pointer's load pending; for an assignment, the designator's code pending and then the right operand's), asserting the selected head (the operand's while its code is pending, `OwnAt.bfload` and its one instruction for a code-free `s.a`) | no | planned |
| BF-4b-iii-a | the head of a bit-field load (`BfHead.head_bfload`, `HeadOKAt` of `OwnAt.bfload`, at any `bf`): the lowered `bfload` is `Red.bfLoad` with the `bfload`'s read (`step_bfload`, `red_bfLoad_inv`), or C goes wrong: the operand during the catch-up (`Wrongs`), or the settled access, undefined (`RedUB.bitField`); where the `bfload` has no step, C goes wrong too, the settled access having no successful `C.Red` reduction (`bfload_sim`), given the units' structures agree (`hcs`) and, a premise of this stuck argument, the field's bytes at the evaluated pointer have no volatile bit (`hnv`, BF-5's); `ExprOwn`'s head lemmas take the invariant and the typing at `bf` (`tr_nodeFl`, `srcT_expr` and `nis_of_gr` at `bf`, the load's and the scalar assignment's typing read but for their designator's, `node'_load_any`, `node'_assignScalarAny`); `head_steps` (`HeadStepsAt`) stays at `false`; a concrete `head_bfload` fixture (from #1766's review: the `s.a` load with a separate volatile block, a signed read, an `.undef` read, an ambiguous pointer's commit, a fragment exposure; and the wrong cases of a null or dead pointer, a block too short for the composite and a `BFClash` footprint the IR still reads; and, from its second round, positive `BFRead` witnesses for `SemTestsBitfields`' fragment reads `bfA` and `bfB` and a positive `BFWrite` witness for the merge, so that the existing result checks there are not vacuous) is BF-4b-iii-d's, at the level of the lemmas it rests on, the full `head_bfload` instance BF-4b-iii-d-f's | no | #1766 |
| BF-4b-iii-a-2 | the heads at `bf`: `HeadStepsAt` (`GRAt`, `TRAt` at `bf`) and its provers (`cond_headsAt`, `copy_headsAt`, `ovf_headsAt`, `ptrConv_headsAt`, `va_headsAt`, with the lemmas they read: `condVoid_kids`, `node'_builtin`, `MArgsAt.catchUp`, `copy_aggSteps`), `ExprOwnMore`'s and the floating heads, and `own_headOK` at `bf`; its `OwnAt.bfload` case is `head_bfload`'s, given the access's volatile condition (`hbfv`), its `OwnAt.bfassign` case is left out by a premise (`hbfs`) until BF-4b-iii-b, and the bit-field compound assignment and `++`/`--` are combined redexes; `head_bfload`'s premise `hnv` is weakened to `BfLoadVolOK`: "`NoVolHit`, or the access touches a volatile object (`C.BFTouch`), so that C has it undefined (`RedUB.volBitField`)", the volatile witness giving `Wrongs` by that undefined access where the IR load is stuck and C has a settled `C.Red` step (where it has none, `RedUB.bitField` does) (coordinator ruling, 2026-12-26 AEDT, from #1766's second round: the unweakened `hnv` is a fact about the block the pointer resolves to, which the intake cannot give for a pointer from foreign code into a `volatile int` block); `exprMatch_step_of` calls `own_headOK` at `bf := false`, where both premises are trivial, until BF-4b-iv | no | #1774 |
| BF-4b-iii-b | the head of a bit-field store, its value determinate (`BfHead.head_bfassign`, `HeadOKAt` of `OwnAt.bfassign`, at any `bf`): the operands caught up, the lowered `bfstore` is `Red.bfAssign` with the `bfstore`'s write (`red_bfAssign_inv`), to the stored value `bfWrap bf z` with the read-back still to run (`MRAt.valBfRead`, `OwnAt.valBfRead`, a value whose `bfload` is pending, as `valSets` is for `set`s; its `bfload` determined in the written memory, `bfreadback_det`, from `bfRead_of_bfWrite_eq`), or C goes wrong (an operand; the settled store with no successful `C.Red` reduction, `RedUB.bitField`); where the `bfstore` has no step, C goes wrong too (an operand, during its catch-up, `Wrongs`; at the settled store `RedUB.bitField`, or, with a `C.Red` reduction, `bfstore_sim` under `BfLoadVolOK`'s `NoVolHit` or `RedUB.volBitField` under its `C.BFTouch`); the read-back's head (`head_valBfRead`) is a stutter, never stuck; `own_headOK`'s `OwnAt.bfassign` case is `head_bfassign`'s, given `hbfa` (the volatile condition and, **ledger 236, temporary**, that the stored value is no indeterminate one, `hni`: the indeterminate store, `Red.bfAssignIndet`, `.undef` against the read-back's integer, waits on ledger 236's answer; `hni` is an internal untrusted premise that no lemma discharges and that goes when that case is proved in `head_bfassign`); concrete store fixtures (from this PR's review: a defined store's outcome, a signed 3-bit field assigned `5` giving `-3` with the `bfstore`'s memory and the read-back pending; C rejecting a `bfstore` that steps, `8.0` into a signed 3-bit field and an unsettled write to the field; the stuck store's paths, a null, dead, short or read-only destination and, with a `C.Red` witness, the volatile branch, `RedUB.volBitField`; and the read-back's premises derived from a `BFWrite` witness, its head finishing with the same value and footprint) are BF-4b-iii-d's | no | #1785 |
| BF-4b-iii-c-1 | the bit-field compound assignment (in an integer computation type) and `++`/`--` between their lowered `bfload` and `bfstore` (`CombinedBf`, `ExprMidEnterBf`): the integer stages generalised over their final code (`CompStageW`, `compSetsW`, `compStageW_step`; `CompStage` its instance with the `store`), the bit-field stages its instance with the `bfstore` and the read-back (`BfCompStage`, `bfFin`); the state between them (`BfMidH`: C's read of the field, the stage, the memories); the entry (`enter_bfcompound`, `enter_bfincDec`: the lowered `bfload` begins the stages, or C goes wrong, `RedUB.bitField`, or with a `C.Red` reduction `bfload_sim` under `BfLoadVolOK`'s `NoVolHit` or `RedUB.volBitField` under its `C.BFTouch`); a `set` continues the stages (`bfStage_step`); the `bfstore` is `Red.bfCompound`/`Red.bfIncDec` with its write, the read-back's facts holding (`bfStage_store`, `bfIncStage_store`, `bfRead_facts`), or the redex is undefined; a stuck instruction makes it undefined (`bfStage_stuck`, `bfcompound_wrong`, `bfincDec_wrong`: `RedUB.bitField` once the read's addresses are fixed, `bfRead_placed`); an indeterminate read has no completion, so nothing here waits on ledger 236; the `MidHAt` wrapper (`MidHAt.bf`), `own_enter`'s cases, `MidOut` and `MidHAt.step` are BF-4b-iii-c-2's; stage and entry fixtures (from this PR's review: a placement-dependent fragment read through `bfRead_placed`, `INT_MAX − 3` at one placement, so that `+= 4` overflows there; the three stuck stages, an `.undef` read, a signed `INT_MAX + 1`, a read-only `bfstore`; `bfStage_store`'s success, a 5-bit `31 += 1` giving `0`, and conflict, `s.b += (s.b = 3, 4)`; `bfIncStage_store`'s postfix `31`, prefix `0` and a clash; entry with a settled non-integer right operand; and `enter_bfincDec`'s two stuck explanations, a null or short pointer and the volatile branch) are BF-4b-iii-d's | no | #1786 |
| BF-4b-iii-c-2 | the bit-field compound assignment (in an integer computation type; the floating one, `Red.bfFCompound`, is BF-7's) and `++`/`--` from their lowered `bfload` to their `bfstore`, in the expression match: `MidHAt.bf` carries `BfMidH` (`MidHAt` takes the units' structures and unions `cs`; `BfMidH` and its definitions moved below `MidStage`, to `BfStage`); `own_enter` at `bf` (`ExprMidEnterAll`, with `midEnter_holds` and `exprMatch_step_all`, as `ExprMidEnterBf` imports `ExprMidEnter`): at `bf := true`, given the volatile condition at the lowered `bfload` (`hbfv`, `BfLoadVolOK`), a step of it begins `BfMidH` or C goes wrong (`Wrongs`, as for a settled right operand that is no integer), and a `bfload` with no step (as at a null designator, where `hbfv` holds vacuously) makes C go wrong (`enter_bfcompound`, `enter_bfincDec`); `MidOut`'s done case generalised to a read-back still to run (`BfReadBack`, `MRAt.valBfRead`'s premises, `MidOut` free of `MRAt`); `BfMidH.step`, `MidHAt.step`'s bit-field case: a `set` continues the stage, the `bfstore` is C's combined step with the read-back to run or C goes wrong, and no step makes the redex undefined; the postfix forms, whose value is the `bfload`'s temporary (`MRAt.valBfRead` generalised over its result temporary `y`, its premise weakened to the memory kept and `v` in `y`; `bfIncStage_store` names the read value). No case depends on ledger 236: an indeterminate read (`.undef`) has no completion, `Red.bfCompound` and `Red.bfIncDec` asking an integer, so the stage's stuck case is `RedWrong` (`bfStage_stuck`, `bfcompound_wrong`, `bfincDec_wrong`), and the store head's `hni` (BF-4b-iii-b) is unchanged. The seams `MidStepAt`, `MidEnterAt` and `exprMatch_step_of` stay at `bf := false` until BF-4b-iv | no | #1799 |
| BF-4b-iii-d | concrete fixtures of BF-4b-iii-a to iii-c-2 (`BfHeadTests`, `BfStageTests`): the lemmas the heads, stages and entry rest on applied to concrete states, those of `SemTestsBitfields`' `struct S1` but for the fragment fixtures (L7's witnesses and C1's placement-dependent read, on `SemTestsR3`'s fragment memories, an `int` block), every premise proved for its concrete state (by computation, inversion of the semantics' relations, or the C fixtures' own facts), with the IR temporary's value, the memory, the footprint, and C's step or C going wrong. Where a lemma's conclusion is a disjunction, the fixture states the branch that holds: C's step built concretely beside the lemma's instance (L1, S1, C3's and C4's defined cases, C7's done case), C going wrong not being refuted, which would need every `RedUB` refuted; C going wrong with C's lack of a reduction (L6, S2, C3's conflict, C4's clash, C5), and, where the lemma also allows C's catch-up, that alternative excluded (L6's `step_bfload`, C5's `Ent`, C7's continuing stage); the loads (`step_bfload`, `bfload_sim`, `red_bfLoad_inv`): `s.a` beside a volatile object, a signed read, an `.undef` read replacing a determinate temporary, an ambiguous pointer's commit, a fragment exposure, the null, dead and short pointers and a clashing footprint the IR still reads, and positive `BFRead` and `BFWrite` witnesses for `SemTestsBitfields`' fragment reads and write (here, not there, `VerifiedCC/C` being trusted); the stores (`bfstore_sim`, `red_bfAssign_inv`, `bfreadback_sim`, `bfreadback_det`, `head_valBfRead`): `s.a = 5` giving −3 (GCC's conversion, C17 6.3.1.3p3) with the read-back pending, `s.a = x` with `double x = 8.0` and `s.a = s.a++` from `a = 1` (its unsettled write after the increment) that the IR stores but C rejects, the null, dead, short, read-only and volatile destinations; the stages (`bfRead_placed`, `bfStage_stuck`, `bfStage_store`, `bfIncStage_store`, `BfMidH.step`): a placement-dependent read (`INT_MAX − 3` at a placement whose low byte is `0xfc`, so that `+= 4` overflows there), an `.undef` read, an `int` overflow and a read-only backing block stuck, `s.b += 1` from 31 giving 0 and the conflict of `s.b += (s.b = 3, 4)` after its right operand (`b` holding 3), `s.b++` from 31 (postfix 31, prefix 0, after the read-back) and a clash, and `MidOut`'s done case with the read-back to run; the entry (`enter_bfcompound`, `enter_bfincDec`): a settled indeterminate right operand, a null or short pointer, a volatile object | no | this PR |
| BF-4b-iii-d-f | follow-up (coordinator ruling, 2026-12-27 AEDT: fixture strength is P3): full concrete instances of `head_bfload` and `head_bfassign` (a concrete `AtomR`, `MLAt.loc`, `GRAt`, `TRAt`), with S4's head advance asserted concretely (`HeadOKAt`'s `AdvAt` at the read-back step, `−3` and its footprint), unless BF-5's admission, which runs the heads end to end through compiled programs, makes them redundant; and, from BF-4b-iii-d's review (P3, left by the coordinator's ruling, 2026-12-27 AEDT): L4's ambiguous pointer as `IntToPtr.two` issues it (adjacent exposed blocks, `ambNext = 1`); a second placement for C1 (e.g. `0x7ffffff8`, reading `INT_MAX − 7`, where `+= 4` does not overflow); and a positive read from C1's fixed memory (`fillAddr`), so that `bfRead_placed`'s clause there is not vacuous | no | planned |
| BF-4b-iv | `bf` threaded through `LowersAt`, `sourceCheckAt`, `correctAt` and the lowering's totality, so that `correctAt` holds at `bf := true`; split into iv-a (totality at the rvalue level), iv-b (the invariants at `bf`), iv-c-1 (the seams, `sourceCheckAt`/`lowerKAt`/`LowersAt`, and the intake facts at `bf`) and iv-c-2 (the simulation, `bsimAt`, `refinesAt`, `settingAt` and `correctAt` at `bf`, with the remaining `bf := false` dismissals redone and the `InvAt`/`SettingAt` defaults dropped). In both, no proof leans on `Slice.checkAt` refusing `.bitField` (coordinator ruling, 2026-12-29 AEDT) | no | planned |
| BF-4b-iv-a | the lowering's totality at `bf := true`, at the rvalue level: `rvalue_succ`, `rvalue_succT`, `lvalue_succ` and `args_succ` at any `bf` (`IH`, `IHL`, `IHT`, `IHA` take a trailing `bf`); the four bit-field accesses lower (`node_bfLoad`, and `node_assign`, `node_compoundAssign`, `node_incDec` on a designator), a typed `Typed.bfLvalue` having the lowering's `bfAcc` at either flag (`bfAcc_at`) and the structure designator's lowering at `bf := true` (`bfBase_succ`); tests in `BfTotalTests`. *Scope (coordinator ruling, 2026-12-28 AEDT):* the `sourceCheckAt`/`lowerKAt`/`LowersAt` threading is iv-c's; the unit-level totality (`Lower.total`, `unit_ok`, and `Stmt`'s) stays at `bf := false` until BF-5, since no unit with a bit-field access passes the slice (`Slice.checkAt`) before then | no | this PR |
| BF-4b-iv-b | the invariants at `bf`: the progress invariant's definitions (`GoodSAt`, `GoodStepAt`, `GoodKAt`, `GoodCAt`, `SEAt`, `SuspOKAt`, `FrameOKAt`, `MemOKAt`, `SInvAt`, `UnitsAt` and the rest of `Progress/Inv`) take a trailing `bf`, and the progress and preservation proofs hold at any `bf`; `Static`'s mutual proof concludes `GEN` (`GEAt` at `bf` and no bare bit-field designator), its four access cases at `bf := true` from `Typed.bfLvalue` (`bfLvalue_facts`), the `bf := false` wrappers (`ge_expr`, `ge_lvalue`, …) its instances; a new conjunct, `bf = true → ¬ IsBfD e`, in `SInvAt`'s expression state, `SuspOKAt` and `SInvGR` (a settled designator is never a full expression or a suspended one; `red_isBfD`, `plug_isBfD`); the typing invariant `TInvAt` (`cstep`, `cstep₀`, `RStepA.tr`) at `bf`; the simulation's `InvAt` and `SettingAt` take `bf`, default `false`, which is `false` by construction there until BF-5 (the slice refuses `.bitField`, `Typed.check` pins `bf := false`); the scope check follows a bit-field designator's operand (`Scoped.scN`, as `.member`; the frontend emits none whose base is out of scope); tests in `BfTInvTests` and `ScopeTests` (`scN_bitField`, `checkBitField`) | yes (`Scoped.lean`) | this PR |
| BF-4b-iv-c-1 | the seams at `bf`: the intake's decision `sourceCheckAt F p bf` reads `Typed.checkAt` at `bf`; `lowerKAt F keep p bf`, `LowersFrom F R bf` and `LowersAt F R ps us bf` take it, with no default; the intake facts a lowering gives at any `bf` (`Syms`' `lowerAt_ok`, `lowerAt_scoped`, `sourceCheckAt_target` and the symbol facts; `SF.lowerAt_units`, `SF.memResAt`, the `SF.def*` facts, `sliceFacts_setting`, `objPos_init`, `autoVolOK_of_lower`, `VolFree.inSlice_of_lowers`, `objsVolOK_objs_of_lower`, the commons rewrite's `lowerKAt_rewriteProg`, `typed_rewriteProg`, and `TypedFacts`' `Typed.checkAt_*`); `SettingAt`'s `lower` at its `bf`; `bf := false` only on the compiler's path, where `Typed.check` pins it (`lowerAt`, so `lower`, `sourceCheckAt_true`, the `lowerAt` equivalences `lowersFrom_of_mapM`, `mapM_of_lowersFrom` and `lowersAt_iff_mapM`, `Statement`, `CommonsAt.lowersAt_srcAt`, `Main/Compose`), at `settingAt`/`correctAt` until iv-c-2, and in the existing fixtures `RetainedTests`, `CommonsAtTests`, `SettingVolTests` and `StepAtTests`; tests in `BfIntakeTests` | no | this PR |
| BF-4b-iv-c-2 | the simulation at `bf`: `InvAt`, `SettingAt`, `RelAt`, `MatchedAt`, `StmtIHAt`, `CallHAt`, the initialisation premises (`StrHAt`, `ZeroHAt`, …), `CallSearchAt`, `ExprFactsAt`, `StepPartsAt`, `MidStepAt` and `MidEnterAt` take `bf`, with no default (nor `SrcTAt`, `AggSrcT`, `TRAt`, `DecompAt` and `DRAt`/`DLAt`/`DCAt`; `SrcTAt.nbf` drops the bit-field disjunct at a node that is no bit-field designator); `exprMatch_step_of`, `msAt_reach`, `bsimAt`, `refinesAt`, `settingAt` and `correctAt` at `bf`; the compiler's entry point (`Final`, `Statement`) and the fixture entry points of `StmtAtTests`, `StepAtTests`, `ClosedAtTests`, `SettingVolTests` and `RetainedTests` pin `bf := false`, as do the `…`-without-the-flag abbreviations, helper lemmas false at `true` and other existing fixtures (`MatchTests`' bit-field access heads are at `true`, its read-back example and `ExprStepAtTests` at any `bf`). At `bf := true`, `correctAt` takes two premises over C's reachable states (BfSafe.lean): `BfVolSafe`, the volatile condition of each bit-field access at the pointers its designator's operand settles to (`BfVolAt`: `NoVolHit`, or the access touches a volatile object; an unrelated volatile object does not falsify it), and `BfIndetSafe`, no indeterminate right operand of a bit-field `=` (`BfIndetAt`, ledger 236), threaded through the statement simulation as `BfSafeFrom` and read at the heads (`own_headOK`'s `hbfv` and `hbfa`, `own_enter`'s `hbfv`; `head_bfassign`'s `hni` now ranges over the values C settles the right operand to; `BfLoadVolOK` takes the C designator's operand and asks only the pointers it settles to). *Note (2026-12-29 AEDT, coordinator ruling):* both premises are temporary. `BfVolSafe` cannot be dropped now (a nonvolatile `s.f` sharing a byte with a volatile `s.v` meets neither disjunct: the §2 counterexample on #999); BF-5 discharges it from the intake plus an invariant. Its witness is `bfVolAt_vol_of_inv` (the source invariant and no object of a volatile type at the state's memory, `NoVolObjs`), with `bfVolSafe_of_noVolObjs` (`NoVolObjs` at every memory C reaches) and single-memory fixtures in `BfSafeTests`. `BfIndetSafe` is witness-argued, not proved (it holds where, at every expression state C reaches, every value a bit-field `=`'s right operand settles to is determinate, including values carried through copies and assignment results, on every branch); the PR that drops `hni` after #1843's `Red.bfAssignIndet` change deletes it, and whichever of the two lands second adapts. At `bf := false` neither is asked | no | this PR |
| BF-5 | admission (section 4). *Note (2026-12-26 AEDT, coordinator ruling, from BF-4b-ii-b-1's review):* BF-5 may not admit compound assignment to a bit-field until it either refuses at intake the shape below or models the early read. In `union { signed int b:32; unsigned raw; } u = {.b = 0}; u.b += (u.raw = 2147483647u, 1);` the comma sequences the store to `raw` before its `1` but not before the compound's read (C17 6.5.17p2, 6.5.16.2p3), so C17 allows a read of 0 and the result 1. `Red.bfCompound` reads only after the right operand is a value, so it sees `INT_MAX`, and the addition, which overflows, has no step: that defined execution is lost. *Note (2026-12-26 AEDT, coordinator ruling, from BF-4b-iii-a):* BF-5 must also discharge `head_bfload`'s premise `hnv` (and that of the store heads after it): at the pointer the access's operand evaluates to, the bytes that hold the accessed field have no volatile bit (`IR.NoVolHit`, checked by whole bytes, where `C.BFTouch` checks the accessed object's designation where it names one and otherwise the field's own bits). That is a fact about the block the pointer resolves to at run time, and the intake's refusal of declarations does not give it alone: a pointer from foreign code may resolve into a `volatile int` block, where C has the access undefined (`RedUB.volBitField`) and `NoVolHit` fails. BF-4b-iii-a-2 therefore weakens `hnv` to "`NoVolHit`, or `RedUB.volBitField`", and BF-5 discharges that weaker form; it must not be planned on the strength of the intake alone | yes | planned |
| BF-6 | automatic initialisers of bit-fields: the intake lifts `slice.init` for a bit-field's path, and the lowering of `Step.initBFV`, `initBFIndet` and the zero-initialisation uses `bfstore`'s `init` form | partly (`Slice.lean`) | planned |
| BF-7 | `_Bool` bit-fields (`memberOk` exempts them from `boolHeld`); a floating compound assignment to a bit-field (`Red.bfFCompound`), if floating compound assignment is in the slice | yes | planned |
| BF-8 | enumerated bit-fields (docs/design/ENUMS.md's E5 part): `C.BFAt`, `BFRedex`, the subobjects and `memberEnumOk`; waits for the enums owner's E5 sign-off | yes (semantics) | planned |

## 4. BF-5: admission

- **The intake admits** a bit-field designator whose lvalue is not
  volatile, whose promoted type is in the slice, whose computation type
  is an integer, outside a compound literal.
- **Volatile bit-field members (a completeness limit).** The intake
  refuses a structure or union that declares a volatile bit-field
  member. That is a check of declarations: in an admitted object no
  byte that holds a field holds a volatile bit. Section 2's byte-level
  `NoVolHit` is a separate run-time obligation, about the block an
  access's pointer resolves to, which may be another object (a pointer
  from foreign code into a `volatile int`, say); see BF-5's row in
  section 3 and BF-4b-iii-a-2's weakening of `hnv`. Refusing is allowed (decision 72). BF-5 records the limit in
  COMPLETENESS.md and in its digest line.
- **Wide fields in arithmetic (a completeness limit, BF-4a).** A field
  wider than `int` that does not fill its type promotes to the
  frontend's type of the field (`IntKind.bits`: GCC's wide-field
  promotion, an implementation choice), which is outside the lowering's
  types (`Lower.styOf?`). An access whose computation, or an operand's
  promoted type, is that type is refused: `p->z++` and `p->z += 1` for
  `unsigned long z : 40` or `long z : 33`, an assignment of `p->z + 1`,
  and `p->y += p->z` or `p->y <<= p->z` with `z` such a field. Loads and
  plain assignments of such a field are lowered, as are the
  full-width `unsigned long x : 64`'s arithmetic (it keeps its type) and
  `p->z += v` with `unsigned long v` (computed in `unsigned long`; C17
  6.3.1.1p2, 6.3.1.8p1) (`LowerTestsBitfield`). BF-5 keeps the refused
  ones out at intake and records the limit in COMPLETENESS.md beside
  the volatile one.
- **`slice.bf-unseq`** (decision 72): an unsequenced pair of bit-field
  accesses, one a write, with distinct designations and the same first
  bit and width, is refused. `Touch.Same` makes two such fields of
  distinct union members conflict, a spurious undefined behaviour; the
  pair cannot occur within one structure type. BF-5 drafts an issue for
  `Touch.Same` itself.
- **Model choices recorded.** A store exposes the pointer fragments of
  the bytes it keeps bits of (`C.bfKept`). BF-5 gives this a model-choice
  row and a `__builtin_memcpy` test. The model atomically reads and
  writes a postfix bit-field update (`Red.bfIncDec`); this narrows, never
  widens, the C17 outcomes. The *Not yet kept out: Using an
  indeterminate value* exception names bit-fields.
- **docs/PROFILE.md.** BF-5 settles the row "plain `int` bit-fields are
  signed" and lists it in its trusted delta.
- **The rest of BF-5.**
  - Text: C-SEMANTICS's *Bit-fields* introduction and decision-72 lists.
  - Tests: the intake's accept and reject goldens.
  - Tracker: a `bitfields` unblocker with a classic program it alone
    blocks.
  - Layout: the GCC 14 layout cases.
  - Digest: BF-5 sends the "bit-fields admitted" wording at its stop
    round.
