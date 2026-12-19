# Variable length arrays and `alloca`: the compiler slice (milestone 9)

Status: **design note for milestone 9's VLA and `alloca` slice**
(PLAN.md, *Milestones* 9, *Further language slices*), written on
2026-12-19 before its Lean code, against `main` at `93eff4f7f` (S1b2,
#854, merged). It fixes the intermediate forms, the frame, the intake
domain and the refusals, the proof obligations, and the PR sequence
from the IR to the admission. The coordinator's rulings on this
slice (2026-12-19) are recorded in section 1. The C semantics is
merged (#157); this note does not change it, except where section 9
names the text a later PR adds to `docs/C-SEMANTICS.md`.

Inputs:
- PLAN.md (*Finite stack*, *Undefined behaviour must be justified*,
  decision 72, milestone 9);
- `docs/C-SEMANTICS.md`, *Variable length arrays and `alloca`*, with
  its *Not covered, stuck*, *Intake refusals for VLAs* and *Lifting
  `slice.vla`*, and *Restrictions of the supported domain* 1;
- `VerifiedCCSpec/C/Vla.lean`, `VerifiedCCSpec/C/Step.lean`
  (`vlaBoundS`, `vlaBoundV`, `vlaBoundUB`, `vlaAllocS`, `vlaAllocV`,
  `vlaAllocUB`, `vlaFreeS`, `vlaExitS`, `vmDeclS`, `vmStaticS`,
  `alloca`, `allocaUB`, `Cont.addBase`), and their tests
  `VerifiedCC/C/SemTestsVla.lean` and `SemTestsVlaFrontend.lean`;
- `docs/design/COMPILER-ARCH.md` (the passes and the memory bridge),
  `docs/design/SSA.md`, `docs/design/RESOURCE-FAULT.md`,
  `docs/design/HARDENING.md` (§2, §4, §5 S and P, §6, the
  prerequisites table, §8), `docs/design/SLICES.md`, `docs/PROFILE.md`
  (*`alloca`*), docs/TRUST.md §5 (*The finite stack*);
- the companions at their pins: `lean-verified-asm` `d905d0e3`
  (`X86Asm/Frame/Code.lean`, `X86Asm/Frame/Dynamic.lean`:
  `Frame.dynAlloc`, `dynAllocProg_spec`, `Frame.mark`/`release`,
  `FrameInvD`, `function_correct_dyn`), `lean-c-frontend` `92db4912`;
  lean-c-frontend#365 (`__builtin_alloca`, open).

No other compiler, verified compiler or formal C semantics was consulted.

## 1. Decisions at a glance

| # | Question | Decision |
|---|---|---|
| V1 | Mixed lifetimes (an `alloca` while a VLA is live) | **Refused at the intake** (coordinator ruling ①): `slice.vla-alloca` refuses a call of `__builtin_alloca` that lexically follows a VLA declaration inside that VLA's scope (section 3.2). The model choice of docs/PROFILE.md (later `alloca` storage survives the VLA's scope) is unchanged; no admitted program reaches it. A VLA release is then always a plain restore of its stack mark |
| V2 | Staging | The storage-free variably modified forms (`vlaBound`, `vmDecl`, `vmStatic`, `vlaSizeof`, `vlaBoundExpr`, the `vmPtr*` nodes) and VLA objects (`vlaAlloc`, `vlaFree`, `vlaExit`) are admitted **together**, in one TRUSTED PR (7b, ruling ②). Lifting the driver profile undefines `__STDC_NO_VLA__`, so a partial admission would refuse programs that today take their fallback |
| V3 | `alloca`'s source form | **Wait for lean-c-frontend#365's own node** and its repin (ruling ③). No driver-supplied embedder declaration. PR 7c re-specifies `Step.alloca`, `Step.allocaUB` and `IsAlloca` against that node |
| V4 | Frame pointer | **Only in functions with a dynamic allocation** (ruling ④): `%rbp` is the frame pointer there and leaves that function's allocatable set; static functions keep today's frame and all six callee-saved registers (section 5.2) |
| V5 | Volatile VLAs | **Refused at first admission** (ruling ⑤): `slice.vla-volatile` refuses a VLA object whose element type, at any depth, is `volatile`-qualified (its volatile ranges depend on the run-time size, `Step.vlaAllocV`'s `volRanges ... s.toNat`) |
| V6 | IR form of a VLA | a **dynamic slot**: a slot with no static size, created by an instruction with a run-time byte count and freed by `free`, as the C semantics binds the local at `vlaAllocV` and frees it at `vlaFreeS`/`vlaExitS` (section 4) |
| V7 | IR form of `alloca` | an instruction defining a pointer temporary, whose block joins the activation's live list in the C semantics' order (`Cont.addBase`) and dies at the return |
| V8 | Where the dynamic discipline is checked | a proved checker on `Cfg`, `Cfg.DynOk` (section 4.3), run by `Compile.checkLinearised`: dynamic slots are freed last-in first-out, and an `alloca` runs only where no dynamic slot is live. Lowering of accepted units passes it (totality) |
| V9 | Allocation sequence | `lean-verified-asm`'s `Frame.dynAlloc` shape: every page probed, the block below the outgoing-argument area, a size that would wrap traps (`ud2`); S2a (section 7) |
| V10 | Alignment | 16 for every admitted dynamic block: `vlaAlign al = max al 16` with `al ≤ 16`, since explicit alignment stays refused (`slice.align`); `allocaAlign` is 16. The sequence is proved for `2 ^ k`, `k ≥ 4`, so a later widening of `slice.align` needs no new proof there |
| V11 | Zero bytes | the instruction allocates `vlaBytes n = max n 1` bytes, rounded up to 16; a zero request gets a block of its own (`alloca_zero_unique`, `vla_alloc_empty_ok`) |
| V12 | Stack-bound certificate | **not in this slice now** (coordinator). Its design PR (PR 8) states it in a separate `VerifiedCCSpec/StackBound.lean`; any change to the fault disjunct of `RefinesAt` is `VerifiedCCSpec/Correctness.lean` text and goes to the coordinator for Kim's ledger before it is written |

No PR of this slice changes the text of `VerifiedCCSpec/Correctness.lean`.
The trusted statement it changes is S1b2's `StackFrontierStatement`
(`VerifiedCCSpec/Hardening.lean`), in 7b (section 7).

## 2. What exists

* **Semantics** (merged, #157): the rules listed under *Inputs*. A VLA
  `x` is bound at `vlaAllocV` to a block of `vlaBytes s` bytes at
  `vlaAlign al`, read-only if `vlaConst`, with `volRanges` at the
  run-time size; `vlaFreeS` frees the block's arrays at the block end;
  `vlaExitS` pushes them on the continuation as a block left by the jump
  it wraps, so the jump frees them (a `return` after evaluating its
  value). `alloca` allocates `vlaBytes n` bytes at 16 and adds the block
  to the activation's outermost block (`Cont.addBase`); only the return
  frees it. An allocation no placement holds is undefined
  (`vlaAllocUB`, `allocaUB`; *Restrictions* 1). `Step.alloca` matches the
  embedder builtin node (`IsAlloca`, `allocaDecl`).
* **Refusals.** `Driver.frontendProfile` refuses VLA syntax
  (`profile.vla`; the driver also defines `__STDC_NO_VLA__`,
  `Driver/Args.lean`); `slice.vla` (`VerifiedCCSpec/Frontend/Slice.lean`)
  refuses every VLA node; the pinned frontend refuses
  `__builtin_alloca` in elaboration (`unsupported.builtin`), and
  `slice.builtin` refuses an embedder builtin.
* **IR: nothing dynamic.** `SlotDecl.size` is a static `Nat`
  (`IR/Types.lean`); `Lc.Stmt.scope` and `Lc.Stmt.goto`'s path list
  static slots; `Cfg.Inst` is `op`, `alloc`, `free` of static slots
  (`IR/Cfg.lean`); the flat semantics gives each activation one frame
  `[B - size, B)` and runs it at `B - size` (`IR/Cfg/Flat.lean`,
  `Bridge/Layout.lean`, `FrameLayout`); `Mx` addresses a slot by its
  frame offset (`Mx.Base.slot`); emission addresses the frame from
  `%rsp` (`Backend/X64/Frame.lean`), with `%rbp` allocatable
  (`Alloc.allocatable`).
* **Back-end building blocks**, in the companion, not yet used by lvcc's
  own emission (`Frame.lean` is "lane E's own, until the asm
  library's"): `Frame.dynAlloc` and `dynAllocProg_spec` (the probe loop
  moves `%rsp` from `C` to `((C - N) & -2^k) - O`, clobbering `%r11`
  and the flags; a size that would wrap traps), `dynResult`
  (`lea O(%rsp), dst`), `mark_spec`/`release_spec` (`%rsp` saved in and
  restored from an `%rbp` slot), `FrameInvD` (static slots from `%rbp`,
  untouched by an allocation), `function_correct_dyn`.
* **Hardening.** S1a, S1b1 and S1b2 have landed (#792, #834, #854):
  `StackProbed`, `emit_stackProbed`, `compileObj_stackProbed`,
  `StackFrontierStatement` and its proof, all over static frames. 7a
  (this slice's first TRUSTED PR, section 10) records the
  `-fstack-clash-protection` setting in both unit notes and installs the
  driver gate that refuses a dynamic allocation under it, vacuous until
  7b.
* **Stack-bound certificate**: none (docs/TRUST.md §5).

## 3. The source domain

### 3.1 What 7b and 7c admit

7b lifts `profile.vla` (and the driver's `__STDC_NO_VLA__`) and
`slice.vla` for the nodes listed in V2, and keeps:

* every dedicated refusal of *Intake refusals for VLAs*
  (`vlaExitRetStmtExpr`, `ExprNode.vmPtrDiffFixed`, the packed and
  flexible-member refusals of `Slice.compShallowOk`), with their tests
  and mutants;
* the general refusals that already apply to these programs: statement
  expressions and compound literals (`slice.expr`), explicit alignment
  (`slice.align`), a volatile pointer to a VLA (`slice.type`), and the
  others of the intake;
* a VLA whose element type the frontend does not size
  (`vla_alloc_unknown_stuck`: no step, so stuck): refused under
  `slice.vla` with its own message, since the no-stuck theorem covers
  the admitted domain;
* the new refusal `slice.vla-volatile` (V5).

7c admits `__builtin_alloca` in lean-c-frontend#365's form, with the
new refusal `slice.vla-alloca` (V1). `__builtin_alloca_with_align` and
`__builtin_alloca_with_align_and_max` stay refused (the frontend
refuses them, or 7c refuses its nodes for them).

### 3.2 `slice.vla-alloca`

**Rule.** In a compound statement, a `vlaAlloc` starts the scope of its
array, which ends at the block's end (C17 6.2.1p4, 6.2.1p7). A call of
`__builtin_alloca` anywhere in a statement after that `vlaAlloc` in the
same statement list, at any depth (nested blocks, loop and `if`
bodies, the expressions of later declarators and their initialisers,
the `vlaBound`s of later VLAs), is refused. An `alloca` before the
`vlaAlloc` (also in the array's own bound expressions, which are
evaluated before its allocation) is admitted.

**Why lexical suffices.** A jump into the scope of an identifier of
variably modified type is a constraint violation (6.8.6.1p1,
6.8.4.2p2), which the frontend rejects (lean-c-frontend#150, fixed in
the pin by #169), so a point at which a VLA is live is lexically after
its declaration inside its scope. A refused program is exactly one in
which an `alloca` can run while a VLA is live.

**Code and message.** `slice.vla-alloca`: "a call of `__builtin_alloca`
in the scope of a variable length array, after its declaration, is
outside the slice: the array's storage is released at the end of its
scope, and the semantics keeps the `alloca` storage until the function
returns". Test: a reject fixture
`tests/intake/reject/vla-alloca.c` (an `alloca` in a nested block after
`int a[n];`), the accept fixtures for an `alloca` before the
declaration and in its bound, and an `IntakeTests` declaration for each
nesting the rule lists; one mutant.

### 3.3 `slice.vla-volatile`

**Rule.** A `vlaAlloc` whose array's element type, at any depth of its
dimensions, is `volatile`-qualified (the frontend puts the qualifier on
the innermost element, as for `vlaConst`) is refused. **Code and
message.** `slice.vla-volatile`: "a variable length array of
volatile-qualified elements is outside the slice". Test:
`tests/intake/reject/vla-volatile.c`, an `IntakeTests` declaration for
`volatile int a[n]` and for `volatile int a[2][n]`; one mutant.

### 3.4 Prerequisites of lifting `slice.vla`

docs/C-SEMANTICS.md (*Lifting `slice.vla`*, and the *Variable length
arrays and `alloca`* row of the decision-72 table) lists five VLA cases
with no dedicated refusal, and a model restriction. 7b cannot merge
until each has its fix or its own refusal:

| Case | Needs | Tracking |
|---|---|---|
| 1. a builtin between a VLA pointer update's read and its deferred store | the fix of #319, or a refusal that counts the VLA updates | #319 (open) |
| 2. a volatile VLA pointer's `p += e` | kept out independently by `slice.type` (the `int (*volatile p)[n]` guard) | none |
| 3. the non-volatile `sizeof *p` elision | the frontend's fix (lean-c-frontend#219, closed by decision 55, option a) and its repin | the repin, a separate predecessor PR |
| 4. **blocker:** the early read of a pointer held as an integer's representation (`heldBytes`) | #320 | #320 (open) |
| 5. **blocker:** the early read barred by a builtin in `e` (`RExpr.earlyOk`) | #320 | #320 (open) |
| a type name's bound above `SIZE_MAX` (`Red.vlaBoundL`) | a refusal of such a bound, or a wider hidden bound | new refusal in 7b |
| the outer bound's evaluation with the model's restrictions (an enumerated read, #416; an x87 value; an indeterminate operand) | already listed as less defined; the enumerated read is #416 | #416 (open) |

These are C semantics or intake work, independent of the compiler
PRs 1 to 6, which proceed behind the refusals. Section 10 orders them.

## 4. The intermediate forms

### 4.1 `Lc`

* `Sty.size`, a new abbreviation for `.int .b64 false` (`size_t`, as
  `Sty.offset` is `ptrdiff_t`).
* `SlotDecl` gains `dyn : Bool` (default `false`). A dynamic slot has
  `size = 0` in its declaration and never appears in a `scope`'s list
  or a `goto` path: its instance is made by an instruction.
* `Stmt.dynAlloc (s : SlotId) (n : Expr .size)`: a new instance of the
  dynamic slot `s` of `vlaBytes n` bytes at `vlaAlign (align s)`, with
  `s`'s writability and no volatile bytes (V5), indeterminate; the
  placement condition as `vlaAllocV`'s (`Mem.Consistent`), undefined
  without one, as `vlaAllocUB`. The size expression's value is
  computed by the lowering before it (the canonical size expression of
  `Stmt.vlaAlloc`, as a full expression); an inexact or too large size
  (`VlaSizeOk` false) is undefined in C, so the lowering need not
  check it (section 6, PR 3).
* `Stmt.dynFree (ss : List SlotId)`: the end of the instances of
  `ss`, `vlaFreeS`'s `m.freeAll` in the same order.
* `Stmt.dynExit (ss : List SlotId) (j : Stmt)`: `vlaExitS`: the
  instances of `ss` become a `Cont.scope` frame and `j` runs; `j`'s
  exit, `goto` or `ret` frees them as it frees the scopes it leaves, a
  `ret` after evaluating its value.
* `Instr.alloca (x : Temp .ptr) (n : Expr .size)`: `Step.alloca`'s
  block, its pointer in `x`. The block joins the activation's outermost
  scope frame (C's `Cont.addBase`: appended to the outermost
  `endBlock`'s list), so only the return frees it; `allocaUB` without a
  placement. As in C, the instruction is a call for sequencing (the
  lowering evaluates the operand first, `alloca_settles`).

The C-to-`Lc` simulation keeps the memories equal (COMPILER-ARCH.md
§3.1): each new form performs exactly its C rule's `Mem` operation.

### 4.2 `Cfg`

* `Inst.dynAlloc (s : SlotId) (n : Expr .size)`: as in `Lc`; the
  instance becomes `slots s` and is put at the front of `live`.
* The existing `Inst.free ss` frees dynamic instances too (it erases
  them from `live`).
* `Instr.alloca` is a shared instruction (`IR/Instr.lean`), with its
  step in `InstrSem`; its block is put in `live` at the position
  `Cont.scopes` gives the C block (the outermost frame's end).
* `Term.ret` frees `live`, which now contains the live dynamic instances
  and the `alloca` blocks, in C's order.
* Linearisation: `dynAlloc` is one instruction; `dynFree ss` is
  `free ss`; `dynExit ss j` is `free ss` before `j`'s own frees for an
  exit or a `goto`, and nothing for a `ret` (`Term.ret` frees `live`).

### 4.3 `Cfg.DynOk`, a proved checker

`Cfg.DynOk f` holds when there is a map from each block to a list of
dynamic slots (the *dynamic stack* at its entry) such that, along each
block's instructions and on each edge:

* `dynAlloc s` pushes `s` (and `s` is not already on the stack);
* `free ss` with a dynamic slot in `ss` pops exactly the dynamic slots
  of `ss`, which must be a top segment of the stack;
* `alloca` occurs only where the stack is empty (V1's refusal, seen in
  the IR);
* every edge's target has the source's stack at the edge.

It is decided by a forward dataflow over the blocks (the stack at an
entry is unique, so the analysis is a single pass in block order with a
consistency check), with a soundness proof, and is run by
`Compile.checkLinearised` (after SSA construction too). Lowering an
accepted unit yields a function that passes it (PR 3's totality part):
the frontend's `vlaFree`/`vlaExit` follow the lexical scopes, no jump
enters a VLA's scope, and `slice.vla-alloca` refuses an `alloca` in one.

What it gives the back end: a `free` of dynamic slots restores the
mark of the first-allocated slot it frees, and that releases exactly
the slots it names (they are the top segment of the stack), never an
`alloca` block (none is allocated while a dynamic slot is live).

### 4.4 The flat semantics and the memory bridge

* `FAct` gains `sp`, the activation's current stack pointer, and a
  mark for each live dynamic instance. In an activation with no
  dynamic instruction, `sp = B - size` always (an invariant, so the
  existing proofs read `sp` through one lemma).
* `dynAlloc s n` and `alloca x n`: with `N = round16 (vlaBytes n)`
  and `O` the frame's outgoing-argument area (`FrameLayout.outArea`, new),
  the block is at `((sp - N) & -16)`, the new `sp` is that minus `O`;
  for `dynAlloc` the old `sp` is `s`'s mark. If the new `sp` is below
  `FL.stackLo`, the step is the stack fault (`fault`), as a call's frame
  that does not fit is today. The block's bytes become program memory
  (no longer free stack, so the environment's use of the stack below
  `sp` cannot reach them).
* `free ss` with dynamic slots: `sp` becomes the mark of the slot of
  `ss` allocated first (by `Cfg.DynOk`, the bottom of the popped
  segment).
* A call's frame base is computed from `sp`, not from `B - size`.
* The bridge (`Bridge/*`) relates the block-semantics instance to the
  flat address: the new block's address range is fresh stack, inside
  the modelled stack and disjoint from every live block's, so the
  revealed placement extends to one `Mem.Consistent` admits (the
  block side's `∃ pl` premise of `vlaAllocV`/`alloca` is then met by the
  flat step; when it is not, the block side is undefined and the
  refinement asks nothing). `alloca(0)` and a VLA of zero bytes have
  their own 16 bytes, so their bases differ from every other live
  block's (`alloca_zero_unique`).

### 4.5 `Mx`

* `Instr.dynAlloc (dst mark size : VReg) (align : Nat)`: `mark := %rsp`,
  then the flat step above, `dst :=` the block's address.
* `Instr.alloca (dst size : VReg)`: the same at 16, with no mark.
* `Instr.release (mark : VReg)`: `%rsp := mark`.
* Selection: `Cfg.dynAlloc s n` defines two virtual registers per
  dynamic slot (one static definition each, so SSA form holds: a VLA
  declaration is one instruction), and every `Expr.slot s` of a dynamic
  slot becomes the register holding its address; `free ss` with
  dynamic slots becomes `release` of the bottom slot's mark. The rules
  and the coverage check (SSA.md, *Rules*) gain these cases.
* `Mx.Func.dynamic f`: `f` contains a `dynAlloc` or `alloca`.
* `Live`, `Regalloc` and `Destruct` treat the new instructions by their
  registers (`Instr.vregs`), with no other change.

## 5. Emission

### 5.1 Frames

A static function's frame, prologue and epilogue are unchanged. A
dynamic function (`Mx.Func.dynamic`) has the companion's dynamic frame
(`FrameConfig.dynamic`): after the saves, `%rbp` is set to a fixed
offset from the frame base, and every slot, spill, save and edge-buffer
access is `%rbp`-relative; the outgoing-argument area stays
`%rsp`-relative, and stays at `%rsp` below the dynamic area (the
allocation puts each block above it, V9). The epilogue restores `%rsp`
from `%rbp` before the restores. A static slot's alignment is at most 16
(the intake's), so no realignment is needed (the companion refuses a
dynamic area with over-aligned slots).

### 5.2 The allocatable set (ruling ④)

`Alloc.allocatable` stays the list of six. A new
`allocatableFor (f : Mx.Func) : List Reg64` is `allocatable` without
`%rbp` when `f.dynamic`, else `allocatable`. `Assignment.Valid a f`'s
`regs` field becomes `a.loc v = .reg r → r ∈ allocatableFor f`; `place`
colours into `allocatableFor f` (the heaviest `|allocatableFor f|`
ranks to registers, the rest to spill slots). `place_valid`'s statement
is unchanged in form, `(place f).Valid f`, for every `f`; its proof
follows `allocatableFor f` instead of the constant list (its `Nodup`
fact holds for both lists). `spillAll_valid` is unchanged. Emission's
`RegsOk` and the save and restore of callee-saved registers read
`allocatableFor f`; a dynamic function saves `%rbp` always, as the
frame pointer.

### 5.3 The sequences

* **Allocation** (`dynAlloc`, `alloca`): the size register raised to 1
  if zero, then `Frame.dynAlloc`'s `dynAllocProg` at `k = 4` and the
  function's `O`, then `dynResult`; `mark` first for `dynAlloc` (a
  `mov` of `%rsp` into the mark's location). The scratch is `%r11`,
  emission's own.
* **Release**: `mov mark, %rsp` (from its register or spill slot).
* **Epilogue**: `%rsp` from `%rbp`, then the restores and `ret`.

The release and the epilogue write `%rsp` by `mov`/`lea`, and the probe
loop's `and` and `sub` by a register: none is a `StackProbed` form
(HARDENING.md §3), which is why S2a keeps them behind an entry point
`emit` does not call, and why 7b adds the no-dynamic-allocation premise
to `emit_stackProbed`, `compileObj_stackProbed` and
`StackFrontierStatement` (section 7).

## 6. Proof obligations, by pass

* **Lowering** (PRs 2 and 3; `Proof/Lower`): the simulation for each
  storage-free node (the stride as a run-time `ptrAdd` of scale 1 and
  a run-time division for `vmPtrDiff`, with C's wrapped `size_t`
  stride: `c17-120`), for `vlaBound` (the store of the converted
  positive value; the non-positive and out-of-range values are
  undefined in C, `vlaBoundUB`), and for the dynamic forms of section
  4.1 against `vlaAllocV`, `vlaFreeS`, `vlaExitS` and `alloca`, the
  memories equal; totality on the admitted units, including
  `Cfg.DynOk` of their lowering.
* **Linearisation and SSA** (PR 1): the new instructions and
  `dynExit`'s frees; `Cfg.DynOk` kept by SSA construction.
* **Bridge** (PR 4): section 4.4; the dynamic block's placement; the
  stack fault where the flat `sp` would pass `stackLo`; the release and
  `ret` restore the flat stack exactly; environment interleavings (a
  call out from a dynamic frame; a callback in while one is live).
* **Selection** (PR 5): `Mx` refines the flat semantics for the new
  forms; the rules' soundness and coverage.
* **Emission** (S2a, PR 6): the machine refines `Mx` for dynamic frames:
  the size and alignment arithmetic (`dynTarget`, `dynBlock_le`,
  `dynBlock_aligned`), exact page boundaries, a non-fitting allocation
  reaching the witnessed guard fault (a stack access, PLAN.md *Finite
  stack*), the `ud2` path reachable only where the source is undefined
  (a size above the stack pointer cannot be placed, *Restrictions* 1),
  the release and the epilogue, and the two lifetime rules (a VLA's
  release frees exactly its segment; an `alloca` block lives to the
  return), with `Cfg.DynOk`'s consequence (section 4.3) in place of a
  release over a live `alloca` block.

## 7. Hardening

HARDENING.md's S2a is PR 6 here. The admission PR it names is 7b (and
7c for `alloca`); its plumbing landed early as 7a. 7b:

* makes the dynamic sequences reachable from `emit`;
* adds the no-dynamic-allocation premise to `emit_stackProbed` (an `Mx`
  premise: no `Mx.Func.dynamic` function in the unit), and to
  `compileObj_stackProbed` and `StackFrontierStatement` (the AST
  predicate 7a defines in `VerifiedCCSpec`, the same one the driver
  gate uses). This changes the text of S1b2's trusted statement in
  `VerifiedCCSpec/Hardening.lean`, not `Correctness.lean`;
* wires 7a's gate to the real allocations (no code change if 7a's
  predicate already covers the admitted forms; 7c retargets its `alloca`
  case to #365's node);
* installs the protector's refusal of dynamic allocations if P3 has not
  landed first (HARDENING.md prerequisites, P3).

S2b then lifts the gate and the premise; P4 lifts the protector's
refusal. The mixed VLA/`alloca` case HARDENING.md asks S2a and S2b to
keep is refused at the intake (V1), so S2a proves the release never
frees an `alloca` block from `Cfg.DynOk`, and S2b's restoration form
needs only the VLA rule.

## 8. Decision 72

Nothing this slice admits is less defined than C17:

* a VLA size that is not positive, or that `size_t` cannot hold, is
  undefined in C17 (6.7.6.2p5, 6.5p5): `vlaBoundUB`;
* a size whose block cannot be placed in the address space is
  *Restrictions* 1, not less defined (C17 1p2: the standard does not
  specify a program whose data exceeds the capacity of the system). A
  size that can be placed but does not fit the stack is defined in the
  source, and the target may only end in a witnessed guard fault after a
  matching prefix (PLAN.md *Finite stack*): so every page is probed
  whatever the `-fstack-clash-protection` setting, and S2a proves the
  fault is reached;
* the `PTRDIFF_MAX` cap of `VlaSizeOk` (C-SEMANTICS.md, *Exact sizes*:
  "C17 does not make the declaration of a larger array undefined") is
  covered by the same restriction, since such a block cannot be placed
  under the 2^47 top of the address space; 7b adds that sentence there,
  in decision 72's form (coordinator ruling);
* `alloca` is GNU: its baseline is GCC's manual, not C17. The model is
  more defined than GCC (a unique pointer for `alloca(0)`; storage that
  survives a VLA's scope), which costs nothing here since the second is
  refused (V1);
* the refusals `slice.vla-alloca` and `slice.vla-volatile` narrow the
  domain; a refusal is never less defined. Both get rows in
  docs/COMPLETENESS.md;
* the cases of section 3.4 that are less defined are 7b's
  prerequisites, each fixed or refused before the lift.

Each PR's body carries its own decision-72 list (what it admits, and
for each case either "C17's own", "Restrictions 1" or the refusal).

## 9. Text for the other documents

**docs/C-SEMANTICS.md**, *Intake refusals for VLAs*, two new entries
(7b and 7c):

* **A variable length array of volatile elements**
  (`slice.vla-volatile`; tests/intake/reject/vla-volatile.c): its
  volatile bytes depend on the run-time size (`Step.vlaAllocV`'s
  `volRanges`), which the compiler's volatile-event correspondence does
  not yet cover. Not less defined: the semantics is C17's; the refusal
  narrows the compiler's domain.
* **An `alloca` in a VLA's scope** (`slice.vla-alloca`;
  tests/intake/reject/vla-alloca.c): the semantics keeps `alloca`
  storage until the function returns, also when it is allocated after a
  VLA's declaration (the model choice above, `alloca_after_vla_exit`),
  while the compiled code releases a VLA's storage by restoring the
  stack pointer saved before it, which would release the later `alloca`
  storage too. The intake refuses an `alloca` that lexically follows a
  VLA declaration inside its scope; since no jump enters that scope
  (6.8.6.1p1), these are exactly the programs in which an `alloca` can
  run while a VLA is live. Not less defined: the semantics is unchanged
  and GCC frees such storage at the VLA's scope end, so a program that
  relies on either outcome is outside the GNU baseline.

**docs/design/SLICES.md**, a new section *VLAs and `alloca` (milestone
9)* (7b, with the `alloca` part in 7c): the nodes admitted (V2), the
refusals kept and added (section 3), the IR forms (section 4), and the
note that the compiler PRs came before the admission, behind the
refusals, because emission's dynamic sequences fall outside
`StackProbed` until S2b.

## 10. The PRs

Each is about a day's review or less. **TRUSTED** marks a PR that
changes the trusted base (title prefix, label as the trusted-base rule
asks).

| PR | Scope | Trusted files | Proof obligations | Tests | Needs |
|---|---|---|---|---|---|
| 0 | this note; HARDENING.md's S2a and §4 row pointed here | none | none | none | nothing |
| 7a | **TRUSTED.** The `-fstack-clash-protection` setting in the ordinary and frozen unit notes, reconstructed on replay; the AST predicate "has a dynamic allocation" in `VerifiedCCSpec`; the driver gate refusing one under the flag (vacuous) | `VerifiedCCSpec` (the predicate), the driver gate, the note formats | the predicate decidable; replay reconstructs the setting | gate tests on hand-built ASTs (refused with the flag, accepted without), note round-trips; one mutant | nothing; in parallel with 0 |
| 1 | IR forms and their semantics (sections 4.1, 4.2), `Cfg.DynOk` and its soundness, linearisation, SSA; selection refuses the forms (`internal`) | none | `Linearise.correct`, `Ssa.correct`, `Cfg.Ok` kept; `Cfg.DynOk` sound | `IR/Lc/SemTests`, `IR/Cfg/SemTests`, `LineariseTests`, `SsaTests`, checker tests (a non-LIFO free, an `alloca` under a live slot) | 0 |
| 2 | lowering of the storage-free forms | none | section 6, lowering | `LowerTests` | 1 |
| 3 | lowering of the VLA objects and of the embedder `alloca` (so the proof is ready for 7c's node) | none | section 6, lowering; `Cfg.DynOk` of the lowering | `LowerTests` | 1 |
| 4a | the flat semantics' dynamic area (section 4.4) | none | existing flat proofs through `sp` | `Bridge/FlatTests` | 1 |
| 4b | the bridge for the dynamic area | none | section 6, bridge | bridge tests | 4a |
| 5 | `Mx` forms, selection, `Live`, `Regalloc`, `Destruct`, `allocatableFor`, `place` (section 5.2); `emit` still refuses dynamic functions | none | selection's refinement; `place_valid` | `Mx/SemTests`, `SelectTests`, `RegallocTests` | 4b |
| 6a | **= S2a, part 1.** the dynamic frame and the sequences, behind a non-`emit` entry | none | the sequences' specs (section 6, emission) | the sequences' exact steps across several pages, a wrapping size, zero | 5 |
| 6b | **= S2a, part 2.** `Emit.correct` for dynamic frames | none | section 6, emission | emission tests | 6a |
| pre-7b | the section 3.4 items: #320's fix (TRUSTED, C semantics), #319's fix or a refusal, the repin with lean-c-frontend#219, the `SIZE_MAX` type-name bound's refusal | per item | per item | per item | independent of 1–6 |
| 7b | **TRUSTED: VLA admission** (sections 3.1, 7): `profile.vla`, `__STDC_NO_VLA__` and `slice.vla` lifted for V2's nodes; `slice.vla-volatile`; `emit` reaches 6; the premise on `emit_stackProbed`, `compileObj_stackProbed`, `StackFrontierStatement`; the protector refusal if P3 has not landed; the decision-72 sentence of section 8; docs (C-SEMANTICS.md, SLICES.md, COMPLETENESS.md, TRUST.md, DRIVER.md) | `VerifiedCCSpec/Frontend/Slice.lean`, `Typed.lean`, `VerifiedCCSpec/Hardening.lean`, `Driver/Frontend.lean`, `Driver/Args.lean` | totality on the widened intake; no-stuck for the admitted nodes | accept and reject fixtures; lean-c-frontend's milestone 10 VLA programs end to end (milestone 9's exit tests); mutants for each new or changed intake rule; tests/run.sh's intake and driver areas | 6b, 7a, pre-7b |
| 7c-0 | repin lean-c-frontend to #365 | as a repin | the pin checks | the pin's | #365 merged |
| 7c | **TRUSTED: `alloca` admission**: `Step.alloca`, `allocaUB`, `IsAlloca` re-specified to #365's node, their semantics tests moved; 7a's predicate retargeted; `slice.vla-alloca`; admission | `VerifiedCCSpec/C/Step.lean`, `VerifiedCCSpec/C/Vla.lean`, `VerifiedCCSpec/Frontend/Slice.lean`, the predicate | lowering of the new node (PR 3's proof, re-targeted) | `alloca` in loops, nested blocks and call arguments; `alloca(0)`; the refusal's fixtures | 7b, 7c-0 |
| 8 | stack-bound certificate: design, then statement and proof | `VerifiedCCSpec/StackBound.lean` (new) | per its design | per its design | later (V12) |

On the milestone 11 side: S2b needs S1b2, 6b and 7b, and lifts 7a's
gate and 7b's premise for VLAs; for `alloca` it also needs 7c. P4 needs
P3 and 7b (and 7c for `alloca`). Milestone 11's exit criteria (HARDENING.md §7)
then ask for S2b and P4 if 7b lands before milestone 11 closes.
