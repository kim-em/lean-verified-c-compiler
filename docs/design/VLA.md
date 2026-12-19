# Variable length arrays and `alloca`: the compiler slice (milestone 9)

Status: **design note for milestone 9's VLA and `alloca` slice**
(PLAN.md, *Milestones* 9, *Further language slices*), written on
2026-12-19 before its Lean code, against `main` at `93eff4f7f` (S1b2,
#854, merged). It fixes the intermediate forms, the frame, the intake
domain and the refusals, the proof obligations, and the PR sequence
from the IR to the admission. The coordinator's rulings on this
slice (2026-12-19) are recorded in section 1. The C semantics is
merged (#157); this note does not change it. Section 9 gives the text
later PRs add to `docs/C-SEMANTICS.md` and `docs/design/SLICES.md`.

Inputs:
- PLAN.md (*Finite stack*, *Undefined behaviour must be justified*,
  decision 72, milestone 9);
- `docs/C-SEMANTICS.md`, *Variable length arrays and `alloca`*, with
  its *Not covered, stuck*, *Excluded, wrong until the frontend is
  fixed*, *Intake refusals for VLAs* and *Lifting `slice.vla`*, the
  decision-72 table, and *Restrictions of the supported domain* 1;
- `VerifiedCCSpec/C/Vla.lean`, `VerifiedCCSpec/C/Step.lean`
  (`vlaBoundS`, `vlaBoundV`, `vlaBoundUB`, `vlaAllocS`, `vlaAllocV`,
  `vlaAllocUB`, `vlaFreeS`, `vlaExitS`, `vmDeclS`, `vmStaticS`,
  `alloca`, `allocaUB`, `Cont.addBase`, `VlaSizeOk`, `VlaSizeKnown`),
  `VerifiedCCSpec/C/Expr.lean` (`Red.vmPtrAdd`, `Red.vmPtrDiff`,
  `Red.vmStride`, `Red.allocaUnfold`), and the tests
  `VerifiedCC/C/SemTestsVla.lean` and `SemTestsVlaFrontend.lean`;
- `docs/design/COMPILER-ARCH.md` (the passes and the memory bridge),
  `docs/design/SSA.md`, `docs/design/RESOURCE-FAULT.md`,
  `docs/design/HARDENING.md` (§2, §4, §5 S and P, §6, the
  prerequisites table, §8), `docs/design/SLICES.md`, `docs/PROFILE.md`
  (*`alloca`*), docs/TRUST.md §5 (*The finite stack*);
- the companions at their pins: `lean-verified-asm` `d905d0e3`
  (`X86Asm/Frame/Code.lean`, `X86Asm/Frame/Dynamic.lean`),
  `lean-c-frontend` `92db4912` (its `tests/interp/progs/vla_*.c`);
  lean-c-frontend#365 (`__builtin_alloca`, open);
- GCC's manual, *Variable Length Arrays* and *Other Builtins*
  (`__builtin_alloca`).

No other compiler, verified compiler or formal C semantics was consulted.

## 1. Decisions at a glance

| # | Question | Decision |
|---|---|---|
| V1 | Mixed lifetimes (an `alloca` while a VLA of the same activation is live) | **Refused at the intake** (coordinator ruling ①): `slice.vla-alloca` refuses a call of `__builtin_alloca` that lexically follows a VLA declaration inside that VLA's scope (section 3.2). The model choice of docs/PROFILE.md (later `alloca` storage survives the VLA's scope) is unchanged; no admitted program reaches it. A VLA's release is then a plain restore of its stack mark |
| V2 | Staging | The storage-free variably modified forms (`vlaBound`, `vmDecl`, `vmStatic`, `vlaSizeof`, `vlaBoundExpr`, the `vmPtr*` nodes) and VLA objects (`vlaAlloc`, `vlaFree`, `vlaExit`) are admitted **together**, in one TRUSTED PR (7b, ruling ②). Lifting the driver profile undefines `__STDC_NO_VLA__`, so a partial admission would refuse programs that today take their fallback |
| V3 | `alloca`'s source form | **Wait for lean-c-frontend#365's own node** and its repin (ruling ③). No driver-supplied embedder declaration. PR 7c re-specifies `Red.allocaUnfold`, `Step.alloca`, `Step.allocaUB` and `IsAlloca` against that node |
| V4 | Frame pointer | **Only in functions with a dynamic allocation** (ruling ④): `%rbp` is the frame pointer there and leaves that function's allocatable set; static functions keep today's frame and all six callee-saved registers (section 5.2) |
| V5 | Volatile VLAs | **Refused at first admission** (ruling ⑤): `slice.vla-volatile` refuses a VLA object whose element type, at any depth, is `volatile`-qualified (its volatile ranges depend on the run-time size, `Step.vlaAllocV`'s `volRanges ... s.toNat`) |
| V6 | IR form of a VLA | a **dynamic slot**, declared apart from the static slots (`Func.dyns`), created by an instruction with a run-time byte count and freed by `free`, as the C semantics binds the local at `vlaAllocV` and frees it at `vlaFreeS`/`vlaExitS` (section 4) |
| V7 | IR form of `alloca` | an instruction defining a pointer temporary, whose block is freed by the return, in the C semantics' order (`Cont.addBase`) |
| V8 | Where the dynamic discipline is checked | a proved checker on `Cfg`, `Cfg.DynOk` (section 4.3), run by `Compile.checkLinearised`: one allocation site per dynamic slot, uses only while the slot is live, frees last-in first-out, the function entered with none live, and an `alloca` only where none is live. Lowering of accepted units passes it (totality) |
| V9 | Allocation sequence | lvcc's own, in the shape of its prologue's `grow`: the request rounded up, the outgoing-argument area added, then steps of at most 4096 bytes, **each followed by a probe at the new `%rsp`**, the last one included; no wrapping test and no `ud2` (section 5.3). The block is **above** the outgoing-argument area at the new `%rsp`. The companion's `Frame.dynAlloc` is not used: its last partial step is not probed and its wrapping test traps where the source may be defined (section 5.3) |
| V10 | Alignment | 16 for every admitted dynamic block: `vlaAlign al = max al 16`, and the intake's alignment check for a VLA is `checkAlign`'s `align ≤ 16` branch (`QualType.object?` does not recognise a VLA type), so `al ≤ 16`; `allocaAlign` is 16. With `%rsp` 16-aligned and every step a multiple of 16, the sequence needs no mask. An alignment above 16 needs a masking step and its proof, outside this slice |
| V11 | Zero bytes | the block of a request of `n` bytes has `vlaBytes n = max n 1` bytes (`vla_alloc_empty_ok`, `alloca_zero_unique`); the reservation is that rounded up to 16, so the block's base is distinct from every other live dynamic block's |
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
  it wraps (innermost), so the jump frees them first, and a `return`
  frees them after evaluating and checking its value. `alloca`
  allocates `vlaBytes n` bytes at 16 and adds the block to the
  activation's outermost block (`Cont.addBase`); only the return frees
  it. An allocation no placement holds is undefined (`vlaAllocUB`,
  `allocaUB`; *Restrictions* 1); one whose exact size nothing computes
  (`VlaSizeKnown` false) has no step. `Red.allocaUnfold` and
  `Step.alloca` match the embedder builtin node (`IsAlloca`,
  `allocaDecl`).
* **Refusals.** `Driver.frontendProfile` refuses VLA syntax
  (`profile.vla`; the driver also defines `__STDC_NO_VLA__`,
  `Driver/Args.lean`); `slice.vla` (`VerifiedCCSpec/Frontend/Slice.lean`)
  refuses every VLA node; the pinned frontend refuses
  `__builtin_alloca` in elaboration (`unsupported.builtin`), and
  `slice.builtin` refuses an embedder builtin. `Frontend.Typed` and
  `Proof.Progress.Scoped` have no case for the VLA statements (their
  checks are false on them), and `Slice`'s type recognisers
  (`QualType.object?` and the pointer checks) do not know VLA types.
* **IR: nothing dynamic.** `SlotDecl.size` is a static `Nat`
  (`IR/Types.lean`), and `progExtra` (`Compile/Pipeline.lean`) and
  `FrameLayout.WF` (`Bridge/Layout.lean`) ask every slot for a positive
  size and a static offset; `Lc.Stmt.scope` and `Lc.Stmt.goto`'s path
  list static slots; `Cfg.Inst` is `op`, `alloc`, `free` of static
  slots (`IR/Cfg.lean`); `Cfg.Term.ret` frees the activation's `live`
  list; the flat semantics gives each activation one frame `[B - size,
  B)` and runs it at `B - size`, and `Mx`'s semantics derives the stack
  pointer the same way (`Mx.Act.sp`, `Act.inSlot`, `Act.reserved`,
  `Backend/X64/Mx/Sem.lean`); `Mx` addresses a slot by its frame offset
  (`Mx.Base.slot`); emission addresses the frame from `%rsp`
  (`Backend/X64/Frame.lean`), with `%rbp` allocatable
  (`Alloc.allocatable`), and derives its CFI from that fixed frame
  (`Emit.funcItems`).
* **Companion building blocks** (not used by lvcc's own emission,
  `Frame.lean` being "lane E's own, until the asm library's"):
  `Frame.dynAlloc` and `dynAllocProg_spec`, `Frame.mark`/`release`,
  `FrameInvD`, `function_correct_dyn`, its frame-pointer CFI. This slice
  takes the frame-pointer anchor from it (section 5.1), not the
  allocation sequence (V9) nor its checked frame configuration, which
  refuses frames whose offsets do not fit 32 bits where lvcc's
  emission has a general lowering (COMPILER-ARCH.md §2).
* **Hardening.** S1a, S1b1 and S1b2 have landed (#792, #834, #854):
  `StackProbed`, `emit_stackProbed` (under `RegsOk` for the
  assignment), `compileObj_stackProbed`, `StackFrontierStatement` and its
  proof, all over static frames. The recording of the
  `-fstack-clash-protection` setting in the unit notes, its replay, and
  the driver gate are planned as 7a (section 10), in progress; until it
  merges the setting lives only in `Codegen`.
* **Stack-bound certificate**: none (docs/TRUST.md §5).

## 3. The source domain

### 3.1 What 7b and 7c admit

7b lifts `profile.vla` (and the driver's `__STDC_NO_VLA__`) and
`slice.vla` for the nodes listed in V2. Admitting them needs more than
removing the refusals (pre-7b, section 10):

* **Types.** `Slice`'s type checks gain the variably modified types:
  arrays with a variable dimension at any depth, mixed with fixed ones
  (`int a[2][n][3]`), pointers to them (`int (*p)[n]`), and
  variably modified typedef names (`typedef int Row[n]; static Row *p;`,
  `vmStatic`), with the element and composite-member restrictions of
  today's object and pointer checks applied through the variable
  dimensions (C17 6.7.6p3, 6.7.6.2p2, p4–p5).
* **`Typed` and `Scoped`.** `Frontend.Typed` states the typing facts of
  the VLA statements and nodes the lowering's proof uses (the bound's
  type `size_t`, the canonical size expression's type, the strides),
  and `Proof.Progress.Scoped` the declaration lifetimes of the arrays
  and the saved bounds; both decided by their checks, so that
  `sourceCheck` never reports an internal error on an admitted unit.
* **The decision-72 passes.** `d72Stmt`, `Stmt.addrLocals` and
  `ExprNode.facts` (`slice.builtin-rmw`, `slice.call-order`,
  `slice.union-addr`, `slice.union-unseq`) are taught the VLA
  statements' expressions (`vlaBound`, `vlaAlloc`, the `ret` of a
  `vlaExit`; the `Slice.lean` lifting comment) and the VLA updates' own
  read and write facts, so that, for example, `int a[(i++ +
  __builtin_add_overflow(5, 0, &i), 2)];` reaches the same checks as
  the full expression would elsewhere (C17 6.5p2, 6.5.2.2p10, 6.5.2.4p2,
  6.5.16.2p3). 7c adds the `alloca` node's call sequencing to them.

7b keeps:

* every dedicated refusal of *Intake refusals for VLAs*
  (`vlaExitRetStmtExpr`, `ExprNode.vmPtrDiffFixed`, the packed and
  flexible-member refusals of `Slice.compShallowOk`), with their tests
  and mutants;
* the general refusals that already apply: statement expressions and
  compound literals (`slice.expr`), a volatile pointer to a VLA
  (`slice.type`), an alignment above 16 (`slice.align`, V10), and the
  others of the intake;
* a VLA whose element type the frontend does not size
  (`vla_alloc_unknown_stuck`: no step): refused under `slice.vla` with
  its own message, so that every admitted `vlaAlloc` has
  `VlaSizeKnown` (the no-stuck theorem covers the admitted domain);

and adds `slice.vla-volatile` (V5) and the refusals of section 3.4.
The tests that assert the blanket refusal (`vla_nodes_forbidden` in
tests/lean/IntakeTests.lean) and its two mutants
(docs/design/MUTATIONS.md) are replaced in 7b by positive admission
tests and targeted refusal tests, with new mutants.

7c admits `__builtin_alloca` in lean-c-frontend#365's form, with the
new refusal `slice.vla-alloca` (V1). `__builtin_alloca_with_align` and
`__builtin_alloca_with_align_and_max` stay refused (the frontend
refuses them, or 7c refuses its nodes for them).

### 3.2 `slice.vla-alloca`

**Rule.** In a compound statement, a `vlaAlloc` starts the scope of its
array, which ends at the block's end (C17 6.2.1p4, 6.2.1p7). A call of
`__builtin_alloca` anywhere in a statement after that `vlaAlloc` in the
same statement list, at any depth, is refused: in nested blocks, loop
and `if` bodies, later declarators and their initialisers, and the
`vlaBound`s of later VLAs (in `int a[n]; { int b[(__builtin_alloca(4),
n)]; }` the call precedes `b`'s allocation but follows `a`'s, and is
refused). An `alloca` that is in no VLA's scope is admitted, including
one in a VLA's own bound expressions when no earlier VLA's scope
contains them (they are evaluated before that array's allocation,
C17 6.7.6.2p5).

**What it guarantees.** It is a lexical over-approximation, one way:
every program in which an `alloca` can run while a VLA *of the same
activation* is live is refused. A jump into the scope of an identifier
of variably modified type is a constraint violation (6.8.6.1p1,
6.8.4.2p2), which the frontend rejects (lean-c-frontend#150, fixed in
the pin by #169), so a point of an activation at which one of its VLAs
is live is lexically after the declaration inside its scope. Some
refused programs never run the call (`int a[n]; if (0)
__builtin_alloca(1);`): a refusal narrows the domain and is allowed. An
`alloca` in a function called while a VLA is live is in another
activation and its own frame, and is admitted.

**Code and message.** `slice.vla-alloca`: "a call of `__builtin_alloca`
in the scope of a variable length array, after its declaration, is
outside the slice: the compiled code releases the array's storage by
restoring the stack pointer saved before it, which would release the
later `alloca` storage that the semantics keeps until the function
returns". Tests: a reject fixture `tests/intake/reject/vla-alloca.c`;
accept fixtures for an `alloca` before the declaration, in its bound,
and in a called function; an `IntakeTests` declaration asserting the
code for each nesting the rule lists and for the inner-bound case
above; one mutant.

### 3.3 `slice.vla-volatile`

**Rule.** A `vlaAlloc` whose array's element type, at any depth of its
dimensions, is `volatile`-qualified (the frontend puts an array type's
qualifiers on its innermost element, C17 6.7.3p9, as `vlaConst` reads
them) is refused. **Code and message.** `slice.vla-volatile`: "a
variable length array of volatile-qualified elements is outside the
slice". Tests: `IntakeTests` declarations asserting this code (not
only a rejection) on frontend-produced ASTs for `volatile int a[n]`,
`volatile int a[2][n]` and a `volatile`-qualified array typedef, with
the same declarations without `volatile` accepted; the `int
(*volatile p)[n]` refusal (`slice.type`) stays a separate case; one
mutant.

### 3.4 Prerequisites of lifting `slice.vla`

docs/C-SEMANTICS.md (*Lifting `slice.vla`*, *Excluded, wrong until the
frontend is fixed*, and the *Variable length arrays and `alloca`* row of
the decision-72 table) lists the cases that only `slice.vla` keeps out.
7b cannot merge until each has its disposition:

| Case | Disposition | Tracking |
|---|---|---|
| 1. a builtin between a VLA pointer update's read and its deferred store | #319's fix, or a refusal that counts the VLA updates (with the decision-72 passes of section 3.1) | #319 (open) |
| 2. a volatile VLA pointer's `p += e` | kept out independently by `slice.type` (the `int (*volatile p)[n]` guard) | none |
| 3. the non-volatile `sizeof *p` elision | the frontend's fix (lean-c-frontend#219, closed by decision 55, option a) and its repin; until the repin, a refusal | the repin, a separate predecessor PR |
| 4. **blocker:** the early read of a pointer held as an integer's representation (`heldBytes`) | #320 | #320 (open) |
| 5. **blocker:** the early read barred by a builtin in `e` (`RExpr.earlyOk`) | #320 | #320 (open) |
| a positive bound above `SIZE_MAX` (`Red.vlaBoundL`, `Step.vlaBoundUB`) | C17 asks only a positive evaluated bound (6.7.6.2p5); a typedef, a parameter or a type name can carry one without allocating or taking `sizeof`. Only a bound expression of a type wider than 64 bits can have such a value, so 7b refuses a bound expression of type `__int128` or `unsigned __int128` in every bound form (a declarator, a typedef, a type name, a parameter, an adjusted-away outer parameter bound) | new refusal in 7b |
| the outer parameter bound evaluated on entry (`Param.outerBound`, C17 6.7.6.3p7, 6.9.1p10) with the model's restrictions | an enumerated read has no step (#416): kept out by the intake's type checks, which admit no object of enumerated type, and 7b asserts it for a bound expression (an `IntakeTests` declaration), adding a refusal if one is not; an x87 value: kept out by `slice.type` (`long double` values); an indeterminate operand: the general entry for indeterminate values (*Bytes and the uninitialised-read rule*, #574), which applies to every expression and is not VLA-specific | #416, #574 (open) |
| a `register` VLA (`register int a[n]; a[0] = 1;`, whose decay C17 6.3.2.1p3 makes undefined; the frontend keeps no `register` mark) | more defined than C17, not less: the decay is defined here. 7b records it in decision 72's form ("*More defined than C17 (6.3.2.1p3): forbids* nothing the compiler does") and moves it out of *Excluded, wrong until the frontend is fixed* | 7b's text |

These are C semantics, frontend or intake work, independent of the
compiler PRs 1 to 6, which proceed behind the refusals. Section 10
orders them.

## 4. The intermediate forms

### 4.1 `Lc`

* `Sty.size`, a new abbreviation for `.int .b64 false` (`size_t`, as
  `Sty.offset` is `ptrdiff_t`).
* `Func.dyns : List DynDecl`, the function's dynamic slots, apart from
  its static `slots` (so `progExtra`'s positive sizes and
  `FrameLayout.WF`'s static offsets stay about static slots only;
  `Lc.Ok` and `Cfg.Ok` ask the identifiers of `slots` and `dyns` to be
  distinct). A `DynDecl` has an identifier and `writable` (false for a
  `vlaConst` array); its alignment is 16 (V10) and it has no volatile
  bytes (V5). A dynamic slot never appears in a `scope`'s list or a
  `goto` path.
* `Stmt.dynAlloc (s : SlotId) (n : Expr .size)`: a new instance of `s`
  of `vlaBytes n` bytes at 16, indeterminate, with the placement
  condition as `vlaAllocV`'s (`Mem.Consistent`), undefined without one,
  as `vlaAllocUB`. The lowering computes `n` before it, as the full
  expression of `Stmt.vlaAlloc`'s canonical size. The lowering's
  simulation covers C's defined allocation steps (`vlaAllocV`); where
  `VlaSizeOk` fails with `VlaSizeKnown` (an inexact size, or one above
  `PTRDIFF_MAX`) C is undefined and nothing is asked; `VlaSizeKnown`
  holds for every admitted `vlaAlloc` (section 3.1), so there is no
  stuck case.
* `Stmt.dynFree (ss : List SlotId)`: the end of the instances of
  `ss`, `vlaFreeS`'s `m.freeAll` in the same order.
* `Stmt.dynExit (ss : List SlotId) (j : Stmt)`: `vlaExitS`: the
  instances of `ss` become a `Cont.scope` frame, innermost, and `j`
  runs; `j`'s exit or `goto` frees them first, as it frees the scopes
  it leaves, and a `ret` frees them first after evaluating and checking
  its value.
* `Instr.ptrAddDyn (x : Temp .ptr) (p : Expr .ptr) (k : Expr .offset)
  (stride : Expr .size)` and `Instr.ptrDiffDyn (x : Temp .offset) (p q :
  Expr .ptr) (stride : Expr .size)`: `Red.vmPtrAdd` and `Red.vmPtrDiff`
  exactly, with their premises (for `ptrDiffDyn`: the same object,
  `SameVmSize`, a positive stride dividing the byte difference exactly,
  a result representable in `ptrdiff_t`, and the pointer-ambiguity
  update of an ordinary `ptrDiff`), over the wrapped `size_t` stride
  (`c17-120`), provenance-preserving (no `ptrToInt`, so `p - p` exposes
  nothing). The lowering evaluates both operands, then the stride
  expression (`vmStride`, `Red.vmStride`: an operand may save a bound
  the stride reads, `((int (*)[n])p) + 1`). `vmPtrCompoundAssign` and
  `vmPtrIncDec` use `ptrAddDyn` with their load and store, in their C
  order (`Red.vmCompoundStride`, `Red.vmIncDecStride`).
* `Instr.alloca (x : Temp .ptr) (n : Expr .size)`: `Step.alloca`'s
  block, its pointer in `x`. The block joins the activation's outermost
  scope frame (C's `Cont.addBase`: appended to the outermost
  `endBlock`'s list), so only the return frees it, in that order;
  `allocaUB` without a placement. As in C, the instruction is a call for
  sequencing: the lowering evaluates the operand first and settles its
  accesses (`alloca_settles`).

The C-to-`Lc` simulation keeps the memories equal (COMPILER-ARCH.md
§3.1): each new form performs exactly its C rule's `Mem` operations, in
its order (`Mem.freeAll` gives each freed block its own `died` stamp,
so the order of frees is observable in the memory).

### 4.2 `Cfg`

* `Func.dyns` as in `Lc`.
* `Inst.dynAlloc (s : SlotId) (n : Expr .size)`: as in `Lc`; the
  instance becomes `slots s` and is put at the front of `live`.
* The existing `Inst.free ss` frees dynamic instances too (it erases
  them from `live`).
* `Instr.ptrAddDyn`, `Instr.ptrDiffDyn` and `Instr.alloca` are shared
  instructions (`IR/Instr.lean`), with their steps in `InstrSem`;
  `alloca`'s block is put in `live` at the position `Cont.scopes`
  gives the C block (after every other instance of the outermost
  scope).
* `Term.ret (v : Option AExpr) (first : List SlotId)`: after the value
  is evaluated and checked (and, for a return to the environment,
  converted to its ABI value while the objects are alive), the
  instances of `first` die first, in order, then the rest of `live` in
  its order. Linearisation puts in `first` the dynamic slots of the
  `dynExit`s around the `ret`, innermost first, so that in `int a[n]; {
  int x = 1; return x; }` `a` dies before `x`, as `vlaExitS` frees it.
  A `ret` with no `dynExit` around it has `first = []`, today's rule.
* Linearisation: `dynAlloc` is one instruction; `dynFree ss` is
  `free ss`; `dynExit ss j` is `free ss` before `j`'s own frees for an
  exit or a `goto`, and `ss` prepended to `first` for a `ret`.

### 4.3 `Cfg.DynOk`, a proved checker

`Cfg.DynOk f` asks, for the blocks reachable from the entry:

* **one site:** each dynamic slot has exactly one `dynAlloc` in the
  function, and no static `alloc` or `scope` names a dynamic slot;
* **a stack per point:** there is a map from each reachable block to a
  list of dynamic slots, its *dynamic stack* at entry, with the entry
  block's `[]`, such that along the block's instructions
  `dynAlloc s` pushes `s` (not already on it), a `free ss` naming
  dynamic slots pops exactly them, which must be the top segment, and a
  `Term.ret`'s `first` is a top segment; each edge's target has the
  source's stack at the edge;
* **uses while live:** every `Expr.slot s` of a dynamic slot occurs
  where `s` is on the stack;
* **`alloca` alone:** an `Instr.alloca` occurs only where the stack is
  empty (V1's refusal, seen in the IR).

With the one site and the entry's `[]`, a slot on the stack at a point
was pushed by its one `dynAlloc` on every path from the entry to it, so
that site dominates every use and every free of the slot: selection's
registers for it have one definition, dominating their uses (SSA form,
section 4.5).

The checker is a worklist from the entry block, which records each
block's stack when first reached and compares it at every other edge
into the block (joins and back edges); it decides the predicate above,
and its soundness proof gives `Cfg.DynOk f` when it accepts. Blocks not
reachable from the entry are not checked (no execution runs them;
linearisation leaves dead code after a `return`, whose frees would not
match). It is run by `Compile.checkLinearised` (after SSA construction
too, which keeps it). Lowering an accepted unit yields functions that
pass it (PR 3's totality part): the frontend's `vlaFree` and `vlaExit`
follow the lexical scopes, no jump enters a VLA's scope, a declaration
is lowered once, and `slice.vla-alloca` refuses an `alloca` in a VLA's
scope.

What it gives the back end: a `free` of dynamic slots restores the mark
of the bottom slot it frees, and that releases exactly the slots it
names (the top segment), never an `alloca` block, none being allocated
while a dynamic slot is live.

### 4.4 The flat semantics and the memory bridge

The flat activation (`IR/Cfg/Flat.lean`) and `Mx`'s (`Mx.Act`) gain:

* `sp`, the current stack pointer, which `Mx.Act.sp`, `Act.reserved`
  and every call and callback read in place of `base - frame.size`; in
  an activation with no dynamic instruction it stays `base -
  frame.size` (an invariant, so the existing proofs read `sp` through
  one lemma);
* for each live dynamic instance, its block's exact extent `[a, a +
  vlaBytes n)` and its mark (the `sp` before its allocation), and for
  each live `alloca` block its extent;
* the bytes between `sp` and the frame that are not a live block's
  extent are reserved (the back end's: the rounding padding, the
  outgoing-argument area, released space until reused), as the frame's
  non-slot bytes are today.

The steps:

* `dynAlloc s n` and `alloca x n`: with `N = round16 (vlaBytes n)` and
  `O` the function's outgoing-argument area (`FrameLayout.outArea`,
  new: `Frame.outAreaOf`, 128 if the function calls out, else 0), the
  new `sp` is `sp - N - O` and the block's extent starts at `sp - N`
  (above the new `[sp, sp + O)`); for `dynAlloc` the old `sp` is `s`'s
  mark. If the new `sp` is below `FL.stackLo`, the step is the stack
  fault (`fault`), as a call's frame that does not fit is today.
* `free ss` with dynamic slots: `sp` becomes the mark of the bottom slot
  of the popped segment (section 4.3); their extents end.
* `Term.ret` and a return into a caller: the caller's `sp` is the one
  it had at the call, restored with its marks and extents (a suspended
  activation keeps them).
* A call's frame base is computed from the caller's current `sp`. For a
  call out, the environment's unlisted window (`Open.envBound`: the
  return slot and `Open.argWindow`, 128 bytes, above it) is `[sp, sp +
  128)` plus the return slot, inside the outgoing-argument area, so it
  is disjoint from every live block's extent and from every mark's
  home; the proof states that disjointness for every suspended
  activation too (a callback in runs below the caller's `sp`).

The bridge (`Bridge/*`) has three cases for an allocation:

* **the flat allocation fits** (`sp - N - O ≥ FL.stackLo`): its extent
  is fresh stack, disjoint from every live block's, so the revealed
  placement extends to one that `Mem.Consistent` admits, which is the
  block side's `∃ pl` premise of `vlaAllocV` or `alloca`, and the two
  sides step together;
* **the block side can place the block but the flat stack cannot hold
  it**: the flat side faults; the refinement allows that witnessed
  stack fault after the matching prefix (PLAN.md *Finite stack*;
  RESOURCE-FAULT.md), and the bridge proves the prefix matches;
* **the block side cannot place it** (`vlaAllocUB`, `allocaUB`): the
  source is undefined and nothing is asked.

The block side keeps each block's writability (a `vlaConst` array is
read-only) and its exact size: a one-past pointer and the bytes a
callback or a return's snapshot can see are those of the exact extent,
not of the rounded reservation (C17 6.5.6p8, 6.7.3p6). `alloca(0)` and
a VLA of zero bytes get a one-byte block and a 16-byte reservation, so
their bases differ from every other live dynamic block's; as for any
block, a zero-sized static object or a one-past address may still
coincide with such a base (`alloca_zero_unique`'s docstring).

### 4.5 `Mx`

* `Instr.dynAlloc (dst mark size : VReg)`: reads `size`, then sets
  `mark` to `%rsp` and runs the flat step above, then `dst` to the
  block's address. Its semantics reads `size` before writing either
  destination, so a register shared by `size` and a destination (which
  `Regalloc.instrPairs` allows when `size` dies there) is correct by
  the semantics, and emission must preserve that (section 5.3).
* `Instr.alloca (dst size : VReg)`: the same with no mark.
* `Instr.release (mark : VReg)`: `%rsp := mark`.
* Selection: `Cfg.dynAlloc s n` defines two virtual registers for `s`,
  its address and its mark, each with one static definition (`DynOk`'s
  one site, dominating every use: SSA form holds), and every
  `Expr.slot s` of a dynamic slot becomes the address register; `free ss`
  with dynamic slots becomes `release` of the bottom slot's mark. The
  rules and the coverage check (SSA.md, *Rules*) gain these cases and
  `ptrAddDyn`/`ptrDiffDyn`.
* `Mx.Func.dynamic f`: `f` contains a `dynAlloc` or an `alloca`.
* `Live`, `Regalloc` and `Destruct` treat the new instructions by their
  registers (`Instr.vregs`), with no other change.

## 5. Emission

### 5.1 Frames

A static function's frame, prologue, epilogue and CFI are unchanged. A
dynamic function (`Mx.Func.dynamic`) takes the companion's anchor
(`FrameInvD`): its prologue starts with `push %rbp; mov %rsp, %rbp`, so
`%rbp` is the entry `%rsp` minus 8 and the saved `%rbp` is at `B - 16`
(a reserved word of its frame); then lvcc's probed `grow` and the other
saves, at their offsets below `B - 16`. In the body every slot, spill,
save and edge-buffer access is `%rbp`-relative, at the same frame
offsets, through emission's general lowering of large offsets (no
32-bit limit is added: a frame with `char big[1UL << 31]` and a VLA
compiles); the outgoing-argument area stays `%rsp`-relative. The
epilogue reloads the saves from `%rbp`-relative addresses, then `mov
%rbp, %rsp; pop %rbp; ret`. The CFI: after `mov %rsp, %rbp`,
`.cfi_def_cfa_register %rbp` (CFA `%rbp + 16`) until the epilogue's `mov
%rbp, %rsp`, then `%rsp`-based again for the `pop` and the `ret`; the
saves are described at their CFA offsets as today. A static slot's
alignment is at most 16, so no realignment is needed.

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

* **Allocation** (`dynAlloc`, `alloca`): the size is copied into a
  scratch register of emission's own (a caller-saved register no
  sequence here otherwise uses), so the size's home is never written
  (`unsigned long n = 0; use(__builtin_alloca(n)); return n;` returns
  0); the scratch is raised to 1 if zero, rounded up to 16 and has `O`
  added; for `dynAlloc` the mark is then written (`mov %rsp` into its
  home); then, while more than 4096 bytes remain, `sub $4096, %rsp`
  and the probe `cmp byte [rsp], 0`; then `sub` of the rest and the
  probe again, also when the rest is a whole page; then the result `lea
  O(%rsp)` into `dst`'s home. Reading the size into the scratch first
  makes a register shared by the size and the mark or the result
  harmless.
* **Why every step is probed.** Each step moves `%rsp` by at most 4096
  bytes and is followed by an access at the new `%rsp`; the guard is at
  least 4096 bytes wide (`Open.guardMin`), so if the reservation
  crosses `stackLo` some probe faults in the guard, by a stack access,
  before `%rsp` leaves it: the witnessed fault the flat step's `fault`
  stands for. An unprobed last step could move `%rsp` into the guard
  without a fault (the companion's sequence does, for a final partial
  page), and the program could then release or return normally where
  the flat semantics has faulted.
* **Why there is no wrapping test.** The scratch arithmetic wraps only
  for a request above `2 ^ 64 - 16 - O`, which no placement holds
  (*Restrictions* 1: the source is undefined). Any other request,
  however large against the current `%rsp`, is walked down page by page
  and faults in the guard before `%rsp` could wrap (the guard lies
  between `%rsp` and address 0), so there is no trap path (`ud2` is a
  `.trap`, not the guard fault the refinement permits).
* **Release**: `mov` of the mark's home into `%rsp`.
* **Epilogue**: as in 5.1.

The allocation loop's `sub` of a register, the release and the
epilogue's `mov %rbp, %rsp` are not `StackProbed` forms (HARDENING.md
§3), which is why S2a keeps them behind an entry point `emit` does not
call, and why 7b adds the no-dynamic-allocation premise to
`emit_stackProbed`, `compileObj_stackProbed` and
`StackFrontierStatement` (section 7).

## 6. Proof obligations, by pass

* **Lowering** (PRs 2 and 3; `Proof/Lower`): the simulation for each
  storage-free node (`ptrAddDyn`, `ptrDiffDyn` and the updates in
  their C order, section 4.1, including zero and high-bit strides), for
  `vlaBound` (the store of the converted positive value; a
  non-positive or out-of-range value is undefined in C, `vlaBoundUB`),
  and for the dynamic forms of section 4.1 against `vlaAllocV`,
  `vlaFreeS`, `vlaExitS` and `alloca`, the memories equal, frees in
  C's order; totality on the admitted units, including `Cfg.DynOk` of
  their lowering and `VlaSizeKnown` of every admitted `vlaAlloc`. Until
  7b the intake refuses these programs, so the proofs are stated for
  `Lower.unit` (the lowering after `sourceCheck`), and the tests call
  `Lower.unit` on frontend-produced ASTs directly.
* **Linearisation and SSA** (PR 1): the new instructions, `dynExit`'s
  frees, `Term.ret`'s `first`; `Cfg.DynOk` kept by SSA construction.
* **Bridge** (PRs 4a and 4b): section 4.4's three cases; the extents,
  the padding and the marks; the release and the returns restore the
  flat stack exactly; environment interleavings (a call out from a
  dynamic frame whose window the environment writes; a callback in
  while a dynamic block is live, reading it through a pointer).
* **Selection** (PR 5): `Mx` refines the flat semantics for the new
  forms; the rules' soundness and coverage; `place_valid` with
  `allocatableFor`.
* **Emission** (S2a, PRs 6a and 6b): the machine refines `Mx` for
  dynamic frames: the prologue's anchor, the `%rbp`-relative accesses
  with large offsets, the size arithmetic (zero, rounding, `O`), exact
  page boundaries (an allocation ending exactly at `stackLo`, a last
  step into the guard, a whole-page prefix followed by such a step),
  the probes reaching the witnessed guard fault whenever the
  reservation crosses `stackLo`, the release and the epilogue, the
  CFI, and the two lifetime rules (a VLA's release frees exactly its
  segment; an `alloca` block lives to the return), with `Cfg.DynOk`'s
  consequence (section 4.3) in place of a release over a live `alloca`
  block.

## 7. Hardening

HARDENING.md's S2a is PRs 6a and 6b here. The admission PR it names is
7b (and 7c for `alloca`), with its plumbing in 7a. 7b:

* makes the dynamic sequences reachable from `emit`, for every dynamic
  `Mx` form (VLA and `alloca` allocations, the release and the dynamic
  epilogue: `emit` takes any `Mx.Unit`, so an `alloca` is reachable
  through it from 7b, before 7c admits its source);
* adds the no-dynamic-allocation premise to `emit_stackProbed` (an `Mx`
  premise: no `Mx.Func.dynamic` function in the unit, beside `RegsOk`),
  and to `compileObj_stackProbed` and `StackFrontierStatement` (the AST
  predicate 7a defines in `VerifiedCCSpec`, the one the driver gate
  uses). This changes the text of S1b2's trusted statement in
  `VerifiedCCSpec/Hardening.lean`, not `Correctness.lean`;
* uses 7a's gate unchanged if 7a's predicate covers the admitted forms
  (7c retargets its `alloca` case to #365's node);
* keeps P4's rule for the protector (HARDENING.md §5, P4): P3's driver
  gate refuses a dynamic allocation under a protection mode, and until
  P4 `compileObj` under a protection mode emits a dynamic function
  unprotected, its canary invariant claimed for protected functions
  only; if P3 has not landed, 7b installs that gate.

S2b needs S1b2, S2a and 7b. It covers every dynamic `Mx` form, the
`alloca` allocation and the dynamic epilogue of a function with no VLA
included, so it does not wait for 7c; it lifts 7a's gate and 7b's
premise. P4 needs P3 and 7b, with the same coverage. The mixed
VLA/`alloca` case HARDENING.md describes stays a witness of the source
semantics (`alloca_after_vla_exit`); for the compiler it is a rejection
fixture (`slice.vla-alloca`), and the positive emission witness of the
`alloca` rule is an `alloca` allocated before a VLA, surviving the
VLA's release (`p = alloca(1); { int a[n]; use(a); } use(p);`, also
after a backward `goto` and a loop exit).

## 8. Decision 72

Nothing this slice admits is less defined than C17:

* a VLA size that is not positive, or that `size_t` cannot hold, is
  undefined in C17 (6.7.6.2p5, 6.5p5): `vlaBoundUB`, `vlaAllocUB`; a
  positive bound above `SIZE_MAX` is not, and is refused (section 3.4);
* a size whose block cannot be placed in the address space is
  *Restrictions* 1, not less defined (C17 1p2: the standard does not
  specify a program whose data exceeds the capacity of the system). A
  size that can be placed but does not fit the stack is defined in the
  source, and the target may only end in a witnessed guard fault after a
  matching prefix (PLAN.md *Finite stack*): so every step is probed
  whatever the `-fstack-clash-protection` setting, and S2a proves the
  fault is reached (section 5.3);
* the `PTRDIFF_MAX` cap of `VlaSizeOk` (C-SEMANTICS.md, *Exact sizes*:
  "C17 does not make the declaration of a larger array undefined") is
  covered by the same restriction, since such a block cannot be placed
  under the 2^47 top of the address space; 7b adds that sentence there,
  in decision 72's form (coordinator ruling);
* the cases of section 3.4 that are less defined are 7b's
  prerequisites, each fixed or refused before the lift; the `register`
  VLA is more defined, a cost recorded in 7b;
* `alloca` is GNU: its baseline is GCC's manual, not C17. The model is
  more defined than GCC's manual promises (a unique pointer for
  `alloca(0)`), which the coordinator accepted;
* the refusals `slice.vla-alloca`, `slice.vla-volatile` and those of
  section 3.4 narrow the domain; a refusal is never less defined. Each
  gets a row in docs/COMPLETENESS.md.

Each PR's body carries its own decision-72 list (what it admits, and
for each case either "C17's own", "Restrictions 1" or the refusal).

## 9. Text for the other documents

**docs/C-SEMANTICS.md**, *Intake refusals for VLAs*, two new entries
(7b and 7c):

* **A variable length array of volatile elements**
  (`slice.vla-volatile`; tests/lean/IntakeTests.lean): its volatile
  bytes depend on the run-time size (`Step.vlaAllocV`'s `volRanges`),
  which the compiler's volatile-event correspondence does not yet
  cover. Not less defined: the semantics is C17's; the refusal narrows
  the compiler's domain.
* **An `alloca` in a VLA's scope** (`slice.vla-alloca`;
  tests/intake/reject/vla-alloca.c): the semantics keeps `alloca`
  storage until the function returns, also when it is allocated after a
  VLA's declaration (the model choice above, `alloca_after_vla_exit`),
  while the compiled code releases a VLA's storage by restoring the
  stack pointer saved before the array's allocation, which would also
  release `alloca` storage allocated after it. The intake refuses an
  `alloca` that lexically follows a VLA declaration inside its scope;
  since no jump enters that scope (6.8.6.1p1), every program in which
  an `alloca` can run while a VLA of the same activation is live is
  refused (with some in which it cannot). Not less defined: the
  semantics is unchanged, and a refusal narrows the domain.

**docs/design/SLICES.md**, a new section *VLAs and `alloca` (milestone
9)* (7b, with the `alloca` part in 7c): the nodes admitted (V2), the
type, `Typed` and `Scoped` extensions and the refusals kept and added
(section 3), the IR forms (section 4), and the note that the compiler
PRs came before the admission, behind the refusals, because emission's
dynamic sequences fall outside `StackProbed` until S2b.

## 10. The PRs

Each is about a day's review or less. **TRUSTED** marks a PR that
changes the trusted base (title prefix, label as the trusted-base rule
asks).

| PR | Scope | Trusted files | Proof obligations | Tests | Needs |
|---|---|---|---|---|---|
| 0 | this note; HARDENING.md's references to milestone 9's admission synchronised | none | none | none | nothing |
| 7a | **TRUSTED.** The `-fstack-clash-protection` setting in the ordinary and frozen unit notes, reconstructed on every replay path (`replayDriverOptions`, `CheckImage.replaySidecar`); the AST predicate "has a dynamic allocation" in `VerifiedCCSpec`; the driver gate refusing one under the flag, on every path (vacuous) | `VerifiedCCSpec` (the predicate), the driver gate and its callers, the note formats | the predicate decidable; each replay path reconstructs the setting | gate tests on hand-built ASTs on each path (refused with the flag, accepted without), note round-trips; one mutant | nothing; in parallel with 0 |
| 1 | IR forms and their semantics (sections 4.1, 4.2: `Func.dyns`, `dynAlloc`, `dynFree`, `dynExit`, `ptrAddDyn`, `ptrDiffDyn`, `alloca`, `Term.ret`'s `first`), `Cfg.DynOk` and its checker's soundness, linearisation, SSA; selection refuses the forms (`internal`) | none | `Linearise.correct`, `Ssa.correct`, `Cfg.Ok` kept; the checker sound | `IR/Lc/SemTests`, `IR/Cfg/SemTests`, `LineariseTests`, `SsaTests`; the death order of `int a[n]; { int x = 1; return x; }`; checker tests (a non-LIFO free, an `alloca` under a live slot, two allocation sites of one slot, a use before the allocation, the entry block `free [s]; dynAlloc s; jump entry`, a back edge with another stack) | 0 |
| 2 | lowering of the storage-free forms (on `Lower.unit`) | none | section 6, lowering | `LowerTests` on frontend-produced ASTs | 1 |
| 3 | lowering of the VLA objects, and of the embedder `alloca` (its proof retargeted in 7c) | none | section 6, lowering; `Cfg.DynOk` of the lowering | `LowerTests` | 1, 2 (the canonical size reads the saved bounds) |
| 4a | the flat semantics' and `Mx` semantics' dynamic state (section 4.4: `sp`, extents, marks, the outgoing area) | none | the existing flat and `Mx` proofs through `sp` | `Bridge/FlatTests`, `Mx/SemTests` | 1 |
| 4b | the bridge for the dynamic area | none | section 6, bridge | bridge tests, including the call-out window and a callback reading a live block | 4a |
| 5 | `Mx` forms, selection, `Live`, `Regalloc`, `Destruct`, `allocatableFor`, `place` (section 5.2); `emit` still refuses dynamic functions | none | selection's refinement; `place_valid` | `SelectTests`, `RegallocTests` (a size sharing a register with the mark) | 4b |
| 6a | **= S2a, part 1.** the dynamic frame (anchor, `%rbp`-relative accesses, epilogue, CFI) and the sequences, behind a non-`emit` entry | none | the sequences' specs (section 6, emission) | the sequences' exact steps across several pages, an allocation ending exactly at `stackLo`, a last step into the guard, a whole-page prefix then such a step, zero with its size live afterwards, a large static frame with a VLA; the CFI through a call in a dynamic frame | 5 |
| 6b | **= S2a, part 2.** `Emit.correct` for dynamic frames | none | section 6, emission | emission tests; the surviving-`alloca` witness of section 7 on hand-built `Mx` | 6a |
| pre-7b-1 | **TRUSTED.** #320's fix (C semantics) | `VerifiedCCSpec/C` | per its issue | per its issue | independent of 1–6 |
| pre-7b-2 | #319's fix, or the refusal that counts the VLA updates (**TRUSTED** either way) | `VerifiedCCSpec/C` or `Frontend/Slice.lean` | per its issue | per its issue | independent |
| pre-7b-3 | repin lean-c-frontend with #219's fix (`sizeof *p` evaluated) | as a repin | the pin checks | the pin's | independent |
| pre-7b-4 | **TRUSTED.** `Slice`'s variably modified types, `Typed` and `Scoped` for the VLA statements, the decision-72 passes over them (section 3.1), while `slice.vla` still refuses the nodes | `VerifiedCCSpec/Frontend/Slice.lean`, `Typed.lean`, `Scoped.lean` | the existing intake proofs kept | `IntakeTests` (each new type form, each pass over a bound and a `vlaExit` return) | independent |
| 7b | **TRUSTED: VLA admission** (sections 3.1, 3.3, 3.4, 7): `profile.vla`, `__STDC_NO_VLA__` and `slice.vla` lifted for V2's nodes; `slice.vla-volatile`, the `__int128` bound refusal; `emit` reaches 6; the premise on `emit_stackProbed`, `compileObj_stackProbed`, `StackFrontierStatement`; the protector gate if P3 has not landed; the decision-72 and `register` sentences of sections 3.4 and 8; `vla_nodes_forbidden` and its mutants replaced; docs (C-SEMANTICS.md, SLICES.md, COMPLETENESS.md, TRUST.md, DRIVER.md) | `VerifiedCCSpec/Frontend/Slice.lean`, `Typed.lean`, `Scoped.lean`, `VerifiedCCSpec/Hardening.lean`, `Driver/Frontend.lean`, `Driver/Args.lean` | totality and no-stuck on the widened intake | accept and reject fixtures; lean-c-frontend's VLA programs (`tests/interp/progs/vla_*.c`; milestone 9's exit tests) end to end, each listed with its expected outcome, and for one the slice still refuses (`vla_scopes.c`'s statement expression) a derived fixture without that part, with the upstream observations for the rest; mutants for each new or changed intake rule; tests/run.sh's intake and driver areas | 6b, 7a, pre-7b-1 to 4 |
| 7c-0 | repin lean-c-frontend to #365 | as a repin | the pin checks | the pin's | #365 merged |
| 7c | **TRUSTED: `alloca` admission**: `Red.allocaUnfold`, `Step.alloca`, `Step.allocaUB` and `IsAlloca` re-specified to #365's node, their semantics tests moved; 7a's predicate retargeted; `slice.vla-alloca`; the decision-72 passes' sequencing of the node; admission | `VerifiedCCSpec/C/Expr.lean`, `VerifiedCCSpec/C/Step.lean`, `VerifiedCCSpec/C/Vla.lean`, `VerifiedCCSpec/Frontend/Slice.lean`, the predicate | lowering of the new node (PR 3's proof, retargeted) | `alloca` in loops, nested blocks and call arguments, with a side-effecting argument; `alloca(0)`; the surviving-`alloca` case end to end; the refusal's fixtures | 7b, 7c-0 |
| 8 | stack-bound certificate: design, then statement and proof | `VerifiedCCSpec/StackBound.lean` (new) | per its design | per its design | later (V12) |

On the milestone 11 side: S2b needs S1b2, 6b and 7b and covers every
dynamic form (section 7); P4 needs P3 and 7b. Milestone 11's exit
criteria (HARDENING.md §7) then ask for S2b and P4 if 7b lands before
milestone 11 closes.
