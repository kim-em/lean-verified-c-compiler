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
Clause numbers follow docs/C-SEMANTICS.md's convention: ISO/IEC
9899:2011 (N1570) numbering, cited as C17 (so 6.7.3p9 for qualified
array types and 6.7.3p6 for modifying a `const` object, which N2176
numbers p10 and p7).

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
- the companions at their pins: `lean-verified-asm` `4bd7a3c3`
  (`X86Asm/Frame/Code.lean`, `X86Asm/Frame/Dynamic.lean`),
  `lean-c-frontend` `cd0ea7c50` (#749's bump; its `tests/interp/progs/vla_*.c`);
  lean-c-frontend#365 (`__builtin_alloca`), implemented upstream as 0a61b58d (PR #377), in lvcc's pin since #978 (`a467f1b8`);
- GCC's manual, *Variable Length Arrays* and *Other Builtins*
  (`__builtin_alloca`).

No other compiler, verified compiler or formal C semantics was consulted.

## 1. Decisions at a glance

| # | Question | Decision |
|---|---|---|
| V1 | Mixed lifetimes (an `alloca` while a VLA of the same activation is live) | **Refused at the intake** (coordinator ruling ①): `slice.vla-alloca` refuses a `Builtin.alloca` node (whatever its spelling: `__builtin_alloca` or a bare GNU `alloca`) that lexically follows a VLA declaration inside that VLA's scope (section 3.2). The model choice of docs/PROFILE.md (later `alloca` storage survives the VLA's scope) is unchanged; no admitted program reaches it. A VLA's release is then a plain restore of its stack mark |
| V2 | Staging | The storage-free variably modified forms (`vlaBound`, `vmDecl`, `vmStatic`, `vlaSizeof`, `vlaBoundExpr`, the `vmPtr*` nodes) and VLA objects (`vlaAlloc`, `vlaFree`, `vlaExit`) are admitted **together**, in one TRUSTED PR (7b, ruling ②). Lifting the driver profile undefines `__STDC_NO_VLA__`, so a partial admission would refuse programs that today take their fallback |
| V3 | `alloca`'s source form | **lean-c-frontend#365's own node**, `Builtin.alloca (align max)` (landed as 0a61b58d, PR #377), and its repin (ruling ③), made by #978 (`a467f1b8`), which also did 7c-0. No driver-supplied embedder declaration. From the repin until 7c the driver passes `--reject=alloca` and the intake refuses the node in the bodies it checks (the #880 inline bodies in `sharedFunctions` stay unchecked, as for every construct). PR 7c-1 re-specifies `Red.allocaUnfold`, `Step.alloca`, `Step.allocaUB` and `IsAlloca` against the node, 7c-2 lowers it, and 7c admits plain `alloca` (`align` and `max` absent, a bare GNU `alloca` included); the `_with_align` and `_with_align_and_max` forms stay refused (a dedicated `slice.builtin` case) until a later PR models them: their alignment, and `max`, which is a hint (GCC does not enforce `size ≤ max`, and #365 records it unenforced); the frontend's interpreter gives them function lifetime, while GCC's manual permits their release at block exit |
| V4 | Frame pointer | **Only in functions with a dynamic allocation** (ruling ④): `%rbp` is the frame pointer there and leaves that function's allocatable set; static functions keep today's frame and all six callee-saved registers (section 5.2) |
| V5 | Volatile VLAs | **Refused at first admission** (ruling ⑤): `slice.vla-volatile` refuses a VLA object whose element type, at any depth, is `volatile`-qualified (its volatile ranges depend on the run-time size, `Step.vlaAllocV`'s `volRanges ... s.toNat`) |
| V6 | IR form of a VLA | a **dynamic slot**, declared apart from the static slots (`Func.dyns`), created by an instruction with a run-time byte count and freed by `free`, as the C semantics binds the local at `vlaAllocV` and frees it at `vlaFreeS`/`vlaExitS` (section 4) |
| V7 | IR form of `alloca` | a statement of `Lc` and an instruction of `Cfg` with their own steps (not a shared `InstrSem` instruction: the step adds the block to the activation's cleanup, `Cont.addBase`), defining a pointer temporary; the return frees the block, in the C semantics' order |
| V8 | Where the dynamic discipline is checked | a proved checker on `Cfg`, `Cfg.DynOk` (section 4.3), run by `Compile.checkLinearised` after unreachable blocks are pruned: one allocation site per dynamic slot, direct slot operands only while the slot is live, frees last-in first-out, the function entered with none live, and an `alloca` only where none is live. Lowering of accepted units passes it (totality): the intake checks the source facts it rests on (the slice's VLA structure check, section 3.1), since the totality domain has no frontend `WellTyped` premise. `Mx`'s semantics tracks the same dynamic stack, and a `release` whose operand is not a live mark, or that would cross a live `alloca` block, is undefined there |
| V9 | Allocation sequence | lvcc's own, in the shape of its prologue's `grow`: under the default policy, the request rounded up to 16 and the outgoing-argument area added (under `-fstack-clash-protection`, whole pages by S2b's shared calculation, V11), then steps of at most 4096 bytes, **each followed by a probe at the new `%rsp`**, the last one included; no wrapping test and no `ud2` (section 5.3). The block is **above** the outgoing-argument area at the new `%rsp`. The companion's `Frame.dynAlloc` is not used: its last partial step is not probed and its wrapping test traps where the source may be defined (section 5.3) |
| V10 | Alignment | 16 for every admitted dynamic block: `vlaAlign al = max al 16`, and the intake's alignment check for a VLA is `checkAlign`'s `align ≤ 16` branch (`QualType.object?` does not recognise a VLA type), so `al ≤ 16`; `allocaAlign` is 16. With `%rsp` 16-aligned and every step a multiple of 16, the sequence needs no mask. An alignment above 16 needs a masking step and its proof, outside this slice |
| V11 | Zero bytes | the block of a request of `n` bytes has `vlaBytes n = max n 1` bytes (`vla_alloc_empty_ok`, `alloca_zero_unique`); under the default policy the object reservation is that rounded up to 16 (16 bytes for `alloca(0)`), and the stack pointer moves by that plus `O` (under `-fstack-clash-protection` the reservation is whole pages, by S2b's shared calculation, HARDENING.md §5, S2b; sketch: PRs 4a and S2b fix the exact byte counts), so the block's base is distinct from every other live dynamic block's |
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
  (`VlaSizeKnown` false) has no step. `Red.allocaUnfold`,
  `Step.alloca` and `Step.allocaUB` match the frontend's plain node,
  `Builtin.alloca none none` (`IsAlloca`; 7c-1).
* **The frontend's node (pinned since #978).** lean-c-frontend#365 landed
  in the frontend's main as 0a61b58d (PR #377): `__builtin_alloca`,
  `__builtin_alloca_with_align` and `__builtin_alloca_with_align_and_max`
  become `Builtin.alloca (align max)`, with storage until the function
  returns; under the GNU dialects a bare `alloca` is that builtin when
  declared with GCC 14's prototype rule, also when declared without a
  prototype (`extern void *alloca();` called with one integer
  argument) and through GNU's permissive implicit declaration, while a
  declaration of another type leaves an ordinary call; and a new
  profile class,
  `--reject=alloca`, refuses them and makes `__has_builtin(__builtin_alloca)`
  0. lvcc's pin includes it since #978 (`a467f1b8`), which did 7c-0:
  the driver's profile passes `--reject=alloca` (`Driver/Frontend.lean`),
  the intake refuses `.builtin (.alloca ..)` (`slice.builtin`), and
  `SemTestsVlaFrontend.frontend_alloca` pins the native node, the
  profile refusal and the intake refusal.
* **Refusals.** `Driver.frontendProfile` refuses VLA syntax
  (`profile.vla`; the driver also defines `__STDC_NO_VLA__`,
  `Driver/Args.lean`); `slice.vla` (`VerifiedCCSpec/Frontend/Slice.lean`)
  refuses every VLA node; the driver's profile refuses
  `__builtin_alloca`, its aligned forms and GCC's `alloca` spelling
  (`profile.alloca`), and `slice.builtin` refuses both the native
  `Builtin.alloca` node and an embedder builtin. `Frontend.Typed` has no
  case for the VLA statements (its check is false on them), while
  `Scoped.check` (`VerifiedCCSpec/Frontend/Scoped.lean`) skips them by a
  permissive fallback, so a bound naming a local outside its scope
  would pass it; `Slice`'s type recognisers (`QualType.object?` and the
  pointer checks) do not know VLA types; the composite walkers
  (`compStmt`, `compNode`) skip the VLA statements and nodes; and the
  decision-72 passes skip the VLA statements at their statement-level
  entry points and omit the VLA updates' own facts (`ExprNode.facts`
  already descends into a `vlaBoundExpr` and a VLA pointer update's
  operands and stride; section 3.1).
* **IR: nothing dynamic.** `SlotDecl.size` is a static `Nat`
  (`IR/Types.lean`); `progExtra` (`Compile/Pipeline.lean`) asks every
  slot for a positive size, and `FrameLayout.WF` (`Bridge/Layout.lean`)
  every slot for a static offset at its alignment; `Lc.Stmt.scope` and `Lc.Stmt.goto`'s path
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
  the driver gate landed as 7a (#879, section 10): `CUnit.dynAllocGate`
  over `VerifiedCC.C.hasDynAlloc`, vacuous for every compiled body; what
  it refuses today is an unchecked inline body in `sharedFunctions`
  (#880), which a frozen AST or a supplied AST record can carry, holding
  either allocation form: a VLA allocation or a
  `Builtin.alloca none none` node (DRIVER.md records the refusal; 7c-1
  retargeted the predicate from the embedder route to the native node).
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
  dimensions (C17 6.7.6p3, 6.7.6.2p2, p4–p5). Two further views are
  covered. The fixed-row subarrays of a VLA (`a[0][0]` of `int a[2][n][3]`
  has the fixed type `int[3]`): their designators, decay, pointers and
  strides, through `checkConv` and the pointer checks, building on the
  fixed multidimensional rules #778 added (arrays of arrays and
  pointers to rows: their types, decay and lowering), with a store and
  a read through every dimension tested (C17 6.3.2.1p3, 6.5.2.1p2–p3).
  And
  the erased types the frontend gives a lifted declaration (`static Row
  *p` becomes a global whose type is a pointer to an incomplete array;
  a prototype may carry `[*]`): the recognisers accept those, and the
  places that need a complete type or an evaluable bound say so (C17
  6.7.6.2p2, p4, p6), with the lifted global and its use tested. The
  allowance is limited to the lifted backing declarations and their VM
  views (reached through the `vmPtr*` nodes and VM casts); every other
  use of a pointer-to-incomplete-array type keeps today's refusal,
  since by type alone the lifted global is indistinguishable from an
  ordinary `int (*p)[]`, and lifting that refusal would admit a
  non-runtime route into #783's flexible-member entry (a foreign
  result designating an empty flexible member taken as `int (*p)[]`,
  then `*p != 0`: C17 6.7.2.1p18, 6.3.2.1p3 allow forming the element
  pointer, while the decay rule asks an element's bytes) that section
  3.4 gives no disposition. If the AST cannot tell the two apart, the
  independent refusal of decaying or dereferencing an incomplete-array
  pointee outside a VM view stays until #885's non-runtime fix is on
  main. The allowance is tied to the `vmStatic` marker and names both
  backing forms: a pointer to an incomplete array (`static Row *p`) and
  a `[*]` declaration type (`static int (*p)[n][m];` has backing type
  `int (*)[*][*]`, accepted in `checkGlobal`, not only in prototypes;
  C17 6.7.6.2p4, p6). System-header pruning (`Slice.prune`) must keep the backing global of a retained `vmStatic` marker: `C.stmtRefs` (`VerifiedCCSpec/C/Program.lean`) does not count the marker as a reference, so a body whose only mention of the lifted static is its marker would lose the global, and the frontend checker would reject the pruned body (an unknown static object) before the widened intake runs, on the ordinary and the frozen path alike (frozen intake re-checks after pruning). pre-7b-4 adds the dependency from the marker to its global (C17 6.7.6.2p2 permits the static pointer), tested with `static inline int h(int n) { typedef int Row[n]; static Row *p; return n; }` in a system header and `h(1)` called from the main file (`p` reached only through its marker): in pre-7b-4, where `profile.vla` and `slice.vla` still refuse it, elaborated outside the driver profile, asserting that `Slice.prune` keeps the marker-only backing global and that the pruned AST passes `checkWellTyped`; in 7b, accepted through ordinary and frozen intake, beside the fixture that uses the lifted global. Tests: the lifted static (accepted), the
  two-dimensional lifted static used through its saved bounds
  (accepted), a fixed array of VM pointers (`static int (*p[2])[n];`,
  whose backing object the frontend's `staticVMType?` makes an array of
  pointers to incomplete rows, with its `vmStatic` marker, a write and
  a read of `p[0]` through the VM view; accepted, C17 6.7.6.2p2), and
  the ordinary `int (*p)[]` spelling (refused).
  A variably modified type can reach the intake with no VLA statement
  or node (`int g(int (*)[*]); ... g(0);`), so pre-7b-4 keeps a
  holdback of its own: the new recognisers report `slice.vla` for a
  variably modified type until 7b removes the holdback. Pre-7b-4 tests
  the recognisers directly and that the intake still refuses the
  VM-only AST; 7b's tests accept it.
* **`Typed` and `Scoped`.** `Frontend.Typed` states the typing facts of
  the VLA statements and nodes the lowering's proof uses (the hidden
  bound object's type `size_t` and, under `vla := true`, for both
  setter forms, a recorded alignment equal to the access alignment,
  `Typed.boundObjOk`,
  the canonical allocation size and the
  stride expressions' type `size_t`),
  and `Scoped` the declaration lifetimes of the arrays and the saved
  bounds, with a traversal of the VLA statements and of the VLA
  expression constructors (`Scoped.scN` falls through to `true` on
  `vlaBoundExpr`, `vlaSizeof` and the `vmPtr*` nodes today, so a
  `vlaBoundExpr` whose size reads a local of an ended block would pass;
  tested with `Scoped.check` directly, beside an in-scope control, C17
  6.2.1p4, p7, 6.2.4p6) in place of the
  permissive fallback; both decided by their checks, so that
  `sourceCheck` never reports an internal error on an admitted unit.
  A VM parameter has two views: in `int f(int n, int (*p)[n])` the
  pinned frontend gives the signature a `[*]` view and the body a view
  with the saved bound. `Typed.func` and `Typed.argList` compare
  parameter types through `QualType.slice?`, so pre-7b-4 defines that
  projection to map both views to the same slice type (the bound
  erased, C17 6.7.6.2p6, 6.7.6.3p15), tested directly on a definition
  and on an actual call.
  `Typed.func` has two checks of its own on that path, in both of its
  branches (with and without floats): its positive static `C.objSize`
  over every entry of `FunctionBody.locals`, which lists a VLA binder,
  applies the binder partition (a VLA binder's size is its canonical
  allocation size, not a static one), and its own `Typed.stmtScoped`,
  which returns `false` on the VLA statements, gains them, a VLA
  entering scope at its `vlaAlloc` (shared with `Frontend.Scoped`'s
  traversal or updated with it). Pinned: the frontend-produced `int
  f(int n) { int a[n]; a[0] = 1; return a[0]; }` through `Typed.check`
  and `Scoped.check` in pre-7b-4, and through `sourceCheck` in 7b (C17
  6.2.4p6–p7, 6.7.6.2p5).
  *As built (pre-7b-4b), a departure from the text above:* `Typed`'s
  VLA facts are behind a flag, `vla`, of `Typed.checkAt` (and of
  `Typed.func`, `stmt`, `expr` and the other walkers), off by default,
  and the pinned example passes `Typed.checkAt true p (vla := true)`;
  `Typed.check` stays `checkAt true p` at `vla := false`, which refuses
  the VLA statements and nodes, until 7b. The VM parameter views are
  likewise not a change to `QualType.slice?`, but a separate projection,
  `Slice.QualType.vmSlice?`, equal to `slice?` on a type that is not
  variably modified (`VerifiedCC.Proof.WellTyped.vmSlice_eq`), which
  `Typed` uses only with `vla`. The reason: progress (`C.progress`, under
  `UnitsAt`, which is `Typed` and `Scoped`) and the lowering simulation
  (`SimStmtMain.not_typed_of`) discharge the VLA statements by `Typed`
  refusing them, and a VM-aware `slice?` would change the types the
  existing proofs read (an lvalue of a VLA type would decay to a slice
  pointer). 7b turns the flag on in `Typed.check` together with the
  proofs that cover the VLA statements.
  Left to 7b by pre-7b-4b, each an obligation of the lifting PR
  (docs/C-SEMANTICS.md, *Lifting `slice.vla`*, items 6 to 10): a call of
  a declared, undefined function with a VM parameter fails `Typed` with
  `vla` (`usedDeclsOk` and `sliceSig` use `slice?`); a VM pointer in a
  condition, `&&`, `||`, `?:`, a comma or `&` meets `Typed`'s non-VLA
  arms; a VLA of structures or unions has no slice type (`vlaArr?`'s
  elements are `elem?`'s); `checkGlobal` refuses the lifted global of a
  `vmStatic` marker as `slice.type` (it does not use `liftedObject?`);
  and `Typed.jumps` does not check a `vlaExit`'s jump against its
  `break` and `continue` context. A
  bound expression has any promoted integer type (`int n` in `int
  a[n]`), not `size_t`: `Typed` states that, and the positivity and
  range check is on the promoted value before its conversion to the
  hidden object's `size_t` (`Step.vlaBoundV`, `vlaBoundUB`; C17
  6.7.6.2p5), for declarators and type names alike (a negative `int`
  bound is tested before its conversion).
* **The VLA structure check.** The main theorems' totality domain
  (`TotalIntakeStatement`, `Accepted`) has no frontend `WellTyped`
  premise, so `Cfg.DynOk` of the lowering (section 4.3) cannot rest on
  the frontend's own rejections; and `TotalWTStatement` assumes
  `WellTyped ∧ InSlice ∧ Bounds ∧ Names`, not `Scoped`, and the
  frontend's `WellTyped` does not imply these facts (it allows an
  ordinary assignment to a bound object between its `vlaBound` and its
  `vlaAlloc`). So the check is part of `Slice`'s own check (in
  `InSlice`, which both totality statements assume; `Scoped` keeps only
  its lexical facts), and it is decided on the AST: each VLA's `vlaAlloc` occurs once and
  binds a distinct local, as a direct statement of its owning block's
  list (as the frontend emits it; not an `if` arm or a loop body
  alone, so that `if (c) vlaAlloc a; ... vlaFree [a]` is refused: its
  false edge reaches the free with no binding, and the two stacks
  differ at the join), so every edge into a point carries the same set
  of live VLAs (C17 6.8.2p1, 6.8.4.1p1); each bound a `vlaAlloc` needs
  is in scope there and definitely set by its own setter, which may be
  in an enclosing block (`typedef int Row[n]; { Row a; ... }`) or at
  function entry (a parameter's bound; C17 6.7.8p3, 6.9.1p10); no `goto` or `switch` label lies after a
  `vlaAlloc` in its scope unless the jump comes from inside that scope
  (no jump into a VLA object's scope; that is what the mixed-lifetime
  argument needs. A jump into the scope of another variably modified
  identifier, `typedef int Row[n]; goto L; Row *p; L: ;`, is a
  constraint violation, C17 6.8.6.1p1, 6.8.4.2p2, that the frontend
  rejects; the check also refuses a jump past a represented `vmDecl` or
  `vmStatic` marker); the end of each block with VLAs is its
  `vlaFree` of exactly them, in order; and the cleanup is checked per
  edge, for every marker and every edge: for each jump (a `goto`, a
  `break`, a `continue`, a `return`, a switch dispatch) the list of
  VLAs it leaves is computed from the scopes, and the cleanups along
  the edge must free exactly those, innermost first, by the
  composition of the cleanups along it: a `vlaExit` wrapper around the
  jump for the VLAs the jump leaves up to the loop exit, then, for a
  `break` out of a `for` whose declaration is a VLA, the frontend's
  wrapper block's terminal `vlaFree` after the loop for the
  declaration's VLA (so `for (int a[n]; ; ) { int b[n]; a[0] = 1; b[0]
  = 2; break; }` gives `vlaExit [b] break` then `vlaFree [a]`: both
  forms on one edge, an accepted fixture checking the two lists and
  `b`'s death before `a`'s, C17 6.2.4p7, 6.8.5p5, 6.8.6.3p2);
  every `vlaExit` must match its edge's list and wrap a jump (not
  another `vlaExit`), so an extra `vlaExit [a]` around a `goto` that
  stays in `a`'s scope, or around a non-jump, is refused (C17 6.2.4p7,
  6.8.5p5, 6.8.6.1p1, 6.8.6.2p2, 6.8.6.3p2). Tests: those two extra
  markers; `int f(int n) { int x = 42; { int a[n]; a[0] = 1; goto L; }
  L: return x; }`, where the jump frees `a` and keeps the current
  instance of `x` (C17 6.2.4p6–p7, 6.8.6.1p1: the lowering's
  `setPaths` descends into `dynExit`, and the test asserts both block
  identities across the jump); the `for`-declaration `break`, a `continue` that keeps `a`
  live, a `goto` past the wrapper's cleanup, and the condition-false
  exits (`for (int a[n]; 0; ) { use(a); }`, whose body never runs, and a
  condition that becomes false after one iteration), each asserting
  the restored stack pointer through the next allocation's address
  (C17 6.8.5p5, 6.8.5.3p1, 6.2.4p7); every use of a VLA is in
  its scope after its `vlaAlloc`; a `vlaAlloc`'s alignment `al` equals
  its local's `LocalVar.align` (which `Slice.checkLocal` checks), as
  the frontend's own checker requires, and is at most 16 (V10), which
  `Slice.checkAlign` imposes (the frontend accepts `_Alignas(32) int
  a[n];`, which the slice refuses); each hidden
  bound object's current instance is set by its `vlaBound` on every path
  to each read of its bytes (the canonical size and a stride read them;
  a type that only carries the bound reads nothing, so `int a[2][n];
  return (0 ? (int (*)[n])a : a) != 0;`, whose unchosen arm's fresh
  bound is never set, is accepted, C17 6.2.7p3 and section 8, beside a
  hand-built allocation whose canonical size reads an unset bound,
  rejected), switch dispatch and back edges included. Pinned also: `sizeof *(0 ? (int (*)[++n])0 : 0)`, whose unselected
  arm #386's producer drops unmarked while the runtime size reads that
  arm's never-set bound (C17 6.5.3.4p2, 6.5.15p4, 6.2.7p3). The marker
  scan and the retained-designator refusal miss it, and this rule
  refuses it: the effective AST is pinned with its unset-bound
  diagnostic, beside the accepted null-designator case whose bound is
  set. The fact is per
  instance: it is cleared where the binding ends or is recreated (a jump
  out of the block, whose `gotoLeave` frees the instance, and the
  re-entry, whose `Enter` makes a fresh indeterminate object, C17
  6.2.4p6, 6.8.6.1p2) and kept on edges that keep the instance (a jump
  within the block); the backward-goto exemption below uses the same
  fact. Tests: a hand-built block that sets `b`, jumps out before its
  VLA and jumps back to a label between the setter and the `vlaAlloc`,
  rejected, beside the skipped-setter fixture and a control jumping
  within the block, accepted; and nothing else writes it: the
  object is named only by its setters and its readers in those
  positions (no ordinary assignment, no `&b`, no other use), which
  makes the check syntactic and decidable (the
  setter is a `vlaBound` statement or, inside an expression, a
  `vlaBoundExpr` node, as in `((int (*)[n])p) + 1`, whose stride reads
  the bound its operand saved; the check follows the expression's
  evaluation paths, a conditional's arms and repeated evaluation
  included, with a test that the stride reads the operand's bound); and a
  VLA's binder is not in its block's ordinary local list (which
  `AllocLocals` would size on block entry, before the `vlaAlloc`).
  The declarations are partitioned by binder: every ordinary binder of
  the function has a static size, and every VLA object has exactly one
  `vlaAlloc` and is in no ordinary binder list anywhere in the
  function (C17 6.2.4p6–p7). Every `vlaFree` is the unique terminal
  cleanup of its owning block, listing exactly the VLAs that block
  allocated, innermost first; no `vlaFree` occurs elsewhere (not
  early in the block, not under an `if`, not in a block that allocates
  none), since `Step.vlaFreeS` would end the instance at the first
  marker (C17 6.2.4p7). The lowering theorem carries these as its
  premise. An allocated object's type is checked dimension by dimension:
  every dimension traversed to size it is fixed or backed by a
  definitely set run-time bound, and the terminal element is sized; a
  `[*]` or incomplete dimension is refused there (the frontend's
  canonical size builder has a zero fallback for such a length, and
  `vlaExact` gives `none`, so neither `vlaAllocV` nor `vlaAllocUB`
  applies), while prototype and pointer views keep `[*]` (C17
  6.7.6.2p4). Tests (pre-7b-4): a `vlaAlloc` of type `int[*]`, and one
  with an incomplete outer length above a variable inner dimension,
  both refused; an early `vlaFree` before the terminal
  one, a `vlaFree` under an `if`, a stray runtime-sized binder with no
  `vlaAlloc`, a valid allocation whose name also occurs in another
  block's binder list, a VLA of an enclosing block's typedef, and one
  using a bound saved at function entry.
  Tests: while the blanket `slice.vla` refusal still applies (and
  `sourceCheck` stops before `Typed` and `Scoped` on a slice
  rejection), each structure fixture asserts a structure-specific
  diagnostic or calls the checker directly, with a valid control at
  that boundary: an ordinary assignment to a bound object and its `&b`,
  a missing setter on one incoming edge, a misordered cleanup, an early
  cleanup, a duplicate binder, a mismatched alignment and a `[*]`
  allocation; 7b repeats them through `compileObj` once the blanket refusal is
  lifted, naming for each the check it exercises (below), with
  positive controls for both of its totality premises. PR 3
  proves that these facts imply `Cfg.DynOk` of the lowering and
  `VlaSizeKnown` of each allocation. Hand-built AST tests, each
  naming the check it exercises (the direct `InSlice`/`sourceCheck`
  structure diagnostic; the frontend `WellTyped` result where that
  rejects first; with positive controls for both of `compileObj`'s
  totality premises): a `vlaAlloc`
  as an `if` arm with the free after the `if`, a mismatched
  alignment, a jump over a `vlaBound` to a label before its
  `vlaAlloc`, a VLA binder in the ordinary local list.
* **Backward jumps.** (The exemption below reuses the structure
  check's definite-set facts for both setter forms, the `vlaBound`
  statement and the `vlaBoundExpr` node, pinned by the VM-only back
  edge `int f(int n) { L: (void)sizeof(int[n]); if (--n > 0) goto L;
  return 0; }`, C17 6.7.6.2p5, 6.8.6.1p1.) `Slice.sites` (`slice.goto-back`) treats a block
  as holding an uninitialised object when one of its locals has no
  `.init`, and the frontend's hidden bound objects are set by
  `vlaBound`, not `.init`: so `void f(int n) { L: (void)g(); int a[n];
  a[0] = n; if (--n > 0) goto L; }` would be refused although its
  cleanup is right; and `int f(int n) { int a[n]; L: a[0] = n; if (--n
  > 0) goto L; return a[0]; }`, whose back edge stays in `a`'s scope,
  re-runs no setter. The check treats a hidden bound object as
  initialised at the target when the jump either re-runs its `vlaBound`
  before any read or keeps it set (its target after the `vlaBound`,
  inside the scope it holds), keeping the guard for ordinary
  uninitialised locals; tests assert acceptance of both back edges.
* **The ordinary traversal.** `Slice.checkStmt` and `checkNode` run
  `checkExpr` on every expression the VLA statements and nodes newly
  reach (bounds, canonical sizes, strides, a `vlaExit`'s wrapped
  return), with their symbol references kept in `Result.refs` for the
  used-declaration checks; so `extern long double g(void); int f(void)
  { int a[(g(), 1)]; return sizeof a; }`, whose bound is an integer,
  still meets the normal expression and ABI checks of the call (C17
  6.7.6.2p5). A fixture has an unsupported call or type reachable only
  through each such operand.
* **The composite walkers.** `compStmt` and `compNode` are extended to
  the VLA statements (`vlaBound`, `vlaAlloc`, `vlaExit`) and nodes
  (`vlaBoundExpr`, `vlaSizeof`, the four `vmPtr*` nodes), so the packed,
  flexible-member and member checks reach an operand that only a newly
  admitted node contains (`int a[p->n]` with `p` a pointer to a packed
  structure; `sizeof(int[p->n])`; the value of a `vlaExit` return), with a
  fixture for each.
* **The decision-72 passes.** `d72Stmt`, `Stmt.addrLocals` and
  `ExprNode.facts` (`slice.builtin-rmw`, `slice.call-order`,
  `slice.union-addr`, `slice.union-unseq`) have two separate gaps.
  `ExprNode.facts` already visits several VLA expression operands (a
  `vlaBoundExpr`'s size and remainder, a `vmPtrCompoundAssign`'s
  operands and stride), but omits the updates' own read and write
  facts; and the statement-level entry points skip the VLA statements
  (`vlaBound`, `vlaAlloc`, the `ret` of a `vlaExit`; the `Slice.lean`
  lifting comment). Both are filled, and the tests exercise each
  (today `(void)sizeof(int[(i++ + __builtin_add_overflow(5, 0,
  &i), 2)]);` is already refused with `slice.builtin-rmw`, since the
  ordinary expression statement reaches `d72Full` and `ExprNode.facts`
  descends into the `vlaBoundExpr` operands, while the same bound in a
  declarator, `int a[(i++ + __builtin_add_overflow(5, 0, &i), 2)];`,
  is a `vlaBound` that the statement-level pass skips: the declarator
  is the statement-traversal gap's oracle (pre-7b-4). The VLA updates'
  read, write and alias facts are pre-7b-4's in either merge order,
  since `slice.call-order` and the other passes need them whatever
  #319's outcome (`int a[2][n]; int (*p)[n] = a; return (p++, 0) +
  (one() && p != a);` with `one()` returning 1: C17 allows the update
  before the call body and the read after it,
  6.5.2.2p10, 6.5.2.4p2, 6.5.13p4, while the model checks the sibling
  footprints; likewise `p += 1`, 6.5.16.2p3), each with a
  `slice.call-order` test for `vmPtrIncDec` and for
  `vmPtrCompoundAssign`. Only the #319-specific diagnostic, the
  builtin-between-read-and-store refusal, is pre-7b-2's and exists only
  if the refusal option is chosen; its oracles are #319's witness shape
  `((p++, 0) + (__builtin_memcpy(&p, &q, 8), 0), 1)` and the same with
  `p += 1`, a type-correct copy unsequenced with the update (a comma
  chain `(p++, __builtin_memcpy(&p, &q, 8), 1)` orders the update first,
  6.5.17p2, and tests only fact collection), each asserting
  `slice.builtin-rmw` (an overflow builtin cannot store to a VLA
  pointer: its result destination must point to an integer type, so
  GCC and the frontend reject `__builtin_add_overflow(1, 0, &p)` before
  the slice sees it)), so that the declarator
  reaches the same checks as the full expression would elsewhere (C17 6.5p2, 6.5.2.2p10, 6.5.2.4p2,
  6.5.16.2p3). 7c adds the `alloca` node's call sequencing to them.

7b keeps:

* every dedicated refusal of *Intake refusals for VLAs*, the two
  `slice.vla` users among them (`vlaExitRetStmtExpr`, a VLA-wrapped
  return containing a statement expression, and
  `ExprNode.vmPtrDiffFixed`, a fixed-stride `Row **` subtraction, C17
  6.5.6p3, 6.7.6.2p6, each keeping its diagnostic beside 7b's five new
  `slice.vla` cases; the section 9 rewrite preserves both), the packed and
  flexible-member refusals of `Slice.compShallowOk`), with their tests
  and mutants;
* the general refusals that already apply: statement expressions and
  compound literals (`slice.expr`), a volatile pointer to a VLA
  (`slice.type`), an alignment above 16 (`slice.align`, V10), and the
  others of the intake;
* a VLA whose element type the frontend does not size
  (`vla_alloc_unknown_stuck`: no step, a missing composite-table
  entry): refused under `slice.vla` with its own message by a
  dedicated classifier in 7b (the element type's size known from the
  unit's composite table), with an `IntakeTests` oracle asserting that
  message on an AST with the entry missing, and a lemma that the
  classifier's acceptance gives `VlaSizeKnown` in every reachable state
  at an admitted `vlaAlloc`, so that the no-stuck theorem covers the
  admitted domain. The element type alone does not give it: for `int
  a[n]` the terminal `int` is sized even where the hidden bound has no
  binding or its bytes are indeterminate, and `vlaExact` is `none`
  there. So the lemma's premises are also the structure check's: every
  allocated dimension is fixed or backed by a hidden bound, and that
  bound is set by its `vlaBound` on every path to the allocation, so
  the setter has stored the evaluated bound's bytes (C17 6.7.6.2p5);
  an oracle with one path's setter removed is refused by the structure
  check, not the classifier;

and adds `slice.vla-volatile` (V5) and the refusals of section 3.4.
Fixtures that assert today's refusals change with it:
`tests/intake/reject/stmt-expr-vla-return.c` expects `profile.vla`,
which 7b lifts, and asserts the dedicated return diagnostic instead,
with a control that tells it from the generic statement-expression
refusal; the driver-profile fixture of tests/run.sh that requires
`__STDC_NO_VLA__=1` exercises the VLA branch instead, both in verified
compilation and in the host `.i` pass (C17 6.10.8.3p1).
The existing element restrictions stay (positive fixed lengths, no
empty composites), so a VLA of zero bytes (`int a[n][0]`, a GNU
spelling) stays refused; the backend's one-byte normalisation (V11) is
exercised by `alloca(0)` (7c) and by the back end's own tests. The
tests that assert the blanket refusal are replaced in 7b by positive
admission tests and targeted refusal tests, with new mutants: in
tests/lean/IntakeTests.lean `vla_nodes_forbidden`, `vla_nodes_rejected`,
the positive-size VLA and VM-pointer assertions that expect
`slice.vla`, and `vla_ret_stmt_expr_rejected`'s use of the blanket
message as its control; in docs/design/MUTATIONS.md the two blanket
mutants are retired, and the two statement-expression mutants keep
exercising their own diagnostic.

7c admits plain `alloca` in lean-c-frontend#365's form
(`Builtin.alloca none none`: `__builtin_alloca`, and a bare GNU
`alloca` declared by a prototype, without one, or implicitly), with the
new refusal `slice.vla-alloca` (V1); its driver fixtures cover
`__builtin_alloca` and a bare `alloca` declared with and without a
prototype, and a declaration of another type that stays an ordinary
call. The implicitly declared spelling needs the frontend's GNU mode
with `-fpermissive`, which the driver refuses, so it is a frontend or
AST-only fixture, and the driver's `-fpermissive` refusal is named
(C17 6.5.1p2, 6.5.2.2p6). `__builtin_alloca_with_align` and
`__builtin_alloca_with_align_and_max` stay refused (a dedicated
`slice.builtin` case for their nodes). Two driver consequences:

* **Feature probes.** #365 gates the three `__has_builtin` queries
  together, and the host `.i` pass uses GCC's builtin table (GCC
  answers 1 for all three in GNU17). So 7c drops `--reject=alloca`
  entirely and both preprocessing paths answer 1 for all three: a
  source guarded by `__has_builtin(__builtin_alloca_with_align)`
  selects the variant call on both paths, and the intake refuses it
  with its located diagnostic (a refusal, consistent across the paths,
  never a different branch). DRIVER.md records it; tests pin all three
  answers on both paths and the guarded source's refusal. The
  convergence covers these three named builtins only: the bare
  `__has_builtin(alloca)` answers 1 in GCC's GNU17 (0 with
  `-fno-builtin-alloca`) and 0 in the verified preprocessor, so `#if
  __has_builtin(alloca)` can select different branches on the two
  paths. 7c's DRIVER.md text says so, and a test pins the bare-name
  outcome on both paths beside the three.
* **`-fno-builtin` and `-fno-builtin-alloca`.** The driver accepts
  them with the promise of a generic external call to the named
  function (GCC emits `call alloca` for a bare `alloca` under them),
  while the frontend's recogniser looks at the dialect, linkage and
  type only. 7c refuses a bare-`alloca` node (its spelling field) under
  either setting, in compilation and in the syntax-and-intake verdict
  alike (`-fsyntax-only`, which calls `frontendSlice` directly, runs the
  same gate, pinned; `--emit-c-unit=`'s option parser, whose allowlist
  is separate from `--check-image`'s, refuses the flag with its own
  diagnostic, pinned; a `<alloca.h>` `alloca(1)`, which expands to the
  explicit builtin, is admitted under both settings, beside a
  macro-free matching declaration that gets the gate diagnostic; where the gate and `slice.vla-alloca` both apply, both refuse the unit; sketch: PR 7c fixes the exact fixture, including which diagnostic is reported, on the source and replay paths), unless the frontend gains a setting that keeps the
  ordinary call, which the driver then passes. The refusal is a driver
  gate re-checked on replay from the effective setting (`noBuiltinAlloca`,
  computed from the parsed `Codegen.noBuiltin` and `noBuiltinFns`, so
  `-ffreestanding` sets it in GNU17 without a literal `-fno-builtin`,
  `-fno-builtin -fhosted` clears it, and `-fno-builtin-alloca -fhosted`
  keeps it. The verified frontend refuses an effective freestanding
  mode before elaborating, so that implication is tested in the parser
  alone, with the existing freestanding diagnostic asserted end to end;
  the two hosted combinations are tested through compile and replay), which 7c adds to
  the ordinary and frozen unit notes and the AST record's configuration
  (written by their producers, read by `replayDriverOptions`, the frozen
  replay and `CheckImage.replaySidecar`, which has no object note); a
  record lacking the field, or disagreeing with its note, is refused,
  as for 7a's setting. 7c bumps both unit-note format versions (ordinary
  and frozen; HARDENING.md §6's rule: a note made before the field
  existed has the older version and is refused by the dispatcher, no
  default value; the AST record keeps its version, the setting being a
  gate input as 7a's is, and requires the member by name),
  tested with one genuine previous-format note per decoder, refused as
  an older format, beside a current-format note missing the field,
  refused as malformed. The frozen command (`--compile-frozen`, `FrozenArgs`, `Frozen.Settings`) keeps refusing both flags at argument parsing, so its effective setting is false and is recorded as such (a frozen AST's nodes already reflect its producer's elaboration); tests: the frozen command's refusal of the flags, and a frozen replay with the setting false; a call spelled `__builtin_alloca` is the builtin under both,
  as in GCC. Tests on the compile path and on record replay. The explicit-source `--check-image --c-unit=` path keeps its option allowlist, which admits neither flag, so it runs with the default setting (the builtin), documented in DRIVER.md (HARDENING.md S2a), with a test that the flag there gets the option-refusal diagnostic, not the gate's.

### 3.2 `slice.vla-alloca`

**Rule.** In a compound statement, a `vlaAlloc` starts the scope of its
array, which ends at the block's end (C17 6.2.1p4, 6.2.1p7); the
frontend puts a `for` statement's declaration and its loop in a block
of their own, so `for (int a[n]; c; step)` is such a block, its
condition, increment and body after the `vlaAlloc`. A call of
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
every program in which an `alloca` that the AST keeps can run while a
VLA *of the same activation* is live is refused (an `alloca` inside
`__builtin_expect`'s hint is kept by the pinned frontend, in a
statement expression the slice refuses, so it reaches neither the
model nor the compiled code; #358's route, section 3.4). A jump into the scope of an identifier
of variably modified type is a constraint violation (6.8.6.1p1,
6.8.4.2p2), which the frontend rejects (lean-c-frontend#150, fixed in
the pin by #169) and, for an AST that did not come through the
frontend's checker, the slice's VLA structure check refuses as far
as the AST represents it (section 3.1): for the VM declarations the
AST keeps and the VLA objects' lifetimes `Cfg.DynOk` needs, not for a
declaration the frontend erases (`typedef int Row[n]; goto L; typedef
Row Alias; L: return 0;` is the frontend's to reject, C17 6.8.6.1p1;
the lexical rule over the retained VLA objects is unaffected), so a point of an activation at which one of its VLAs
is live is lexically after the declaration inside its scope. Some
refused programs never run the call (`int a[n]; if (0)
__builtin_alloca(1);`): a refusal narrows the domain and is allowed. An
`alloca` in a function called while a VLA is live is in another
activation and its own frame, and is admitted, for functions the
frontend otherwise supports (a GNU nested function, `void f(int n) {
int a[n]; void g(void) { use(__builtin_alloca(1)); } g(); }`, fails
at the pinned frontend's parser, C17 6.8.2p1, 6.9p1).

The rule matches the `Builtin.alloca` constructor, not its spelling
field, so a bare GNU `alloca` call (`extern void *alloca(unsigned
long); int a[n]; use(alloca(1));`) is refused as `__builtin_alloca` is;
a reject fixture has that bare call.

**Code and message.** `slice.vla-alloca`: "a call of `alloca`
in the scope of a variable length array, after its declaration, is
outside the slice: the compiled code releases the array's storage by
restoring the stack pointer saved before it, which would release the
later `alloca` storage that the semantics keeps until the function
returns". The walk enters a statement expression's own statement list as a compound statement, so a VLA declared inside it starts a lifetime there (`({ int a[n]; use(a); use(__builtin_alloca(1)); 0; })` gets `slice.vla-alloca`, asserted beside the generic statement-expression refusal, with a control allocating before the declaration; C17 6.2.4p7). When an aligned variant is in a VLA's scope (`int a[n]; use(__builtin_alloca_with_align(1, 128));`) both diagnostics are collected, `slice.vla-alloca` and the aligned-variant refusal, pinned beside the same variant outside a VLA scope. Tests: `do { int a[n]; use(a); } while ((use(__builtin_alloca(1)), 0));` accepted (the body's VLA dies before the condition, C17 6.2.4p7, 6.8.5.2p1), and the same call moved into the body after the declaration refused; `int f(int n) { int a[n]; return __builtin_alloca(1) != 0; }`, whose return the frontend wraps in `vlaExit`, refused with `slice.vla-alloca` (the call runs while `a` is live, C17 6.2.4p7, 6.8.6.4p3), with the same return after an inner VLA block has ended accepted; a reject fixture `tests/intake/reject/vla-alloca.c`;
accept fixtures for an `alloca` before the declaration, in its bound
(a single-bound declaration, `int a[(__builtin_alloca(4), n)];`: the
two-bound `int a[(__builtin_alloca(4), n)][m];` is allowed by this
rule but gets the bound-order diagnostic of section 3.4),
in a called function (including a recursive call of the same
function: `n == 0` allocates and uses one `alloca` byte in an early arm,
while `n > 0` declares a VLA, calls `f(0)` and reads the array after the
call, asserting the inner byte and the outer array's value, C17
6.2.4p7), and at a label before the declaration that a
backward `goto` from inside the scope re-runs (the jump has freed the
array); an `IntakeTests` declaration asserting the code for each
nesting the rule lists, for the inner-bound case above, for a `for`
declaration's increment, condition and body, and for a `case` of a
`switch` wholly inside the scope; an accept fixture for a call in the
first VLA's own bound; an accept fixture for an ordinary function named `alloca`
(`alloca(unsigned int)`, with a matching definition) called inside a
VLA's scope; accept fixtures for an `alloca` after the
VLA's scope has ended by fallthrough (`{ int a[n]; use(a); }
use(__builtin_alloca(1));`) and by a loop exit; and a pinned diagnostic for an `alloca` inside
an already refused statement expression, so that the mutant's oracle
is `slice.vla-alloca` itself and not a generic `slice.expr`; one
mutant.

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
(*volatile p)[n]` refusal (`slice.type`) stays a separate case. The
check of the `vlaAlloc` statement emits `slice.vla-volatile`
independently of the local-declaration type check (`sliceQuals`,
`slice.type`), which may also refuse the declaration; `sourceCheck`
collects both for the tested declarations (it collects what its passes
return; a declaration nested in an already refused node may get fewer
diagnostics, which the tests do not use). The tests assert that
`slice.vla-volatile` is reported, and its mutant (the rule removed) is
killed by its absence; one mutant.

### 3.4 Prerequisites of lifting `slice.vla`

docs/C-SEMANTICS.md (*Lifting `slice.vla`*, *Excluded, wrong until the
frontend is fixed*, and the *Variable length arrays and `alloca`* row of
the decision-72 table) lists the cases `slice.vla` keeps out, some of
which another refusal also keeps out (the volatile VLA pointer's `p +=
e`, `slice.type`, C17 6.5.16.2p3). 7b cannot merge until each case that
needs a disposition before the lift has one, an existing independent
refusal included:

| Case | Disposition | Tracking |
|---|---|---|
| 1. a builtin between a VLA pointer update's read and its deferred store | #319's fix, or a refusal that counts the VLA updates (pre-7b-4 owns the traversal and the updates' read, write and alias facts in either case; pre-7b-2 owns only the #319-specific diagnostic and its oracle, if the refusal is chosen) | #319 (open) |
| 2. a volatile VLA pointer's `p += e` | kept out independently by `slice.type` (the `int (*volatile p)[n]` guard) | none |
| 3. the non-volatile `sizeof *p` elision | the frontend's fix (lean-c-frontend#219, closed by decision 55, option a), in the effective pin since #749's bump (cd0ea7c50 has 95117f83 as an ancestor). The elision leaves no AST trace for a refusal to match, so `slice.vla` stays until pre-7b-3 checks the pinned AST for the evaluated operand and tests a discarded `sizeof *p` with live, null, dangling and whole-allocation one-past `p` (#749 ran none of these checks and left the #219 text of C-SEMANTICS.md unchanged) | pre-7b-3, a predecessor PR, no repin needed |
| 4. **blocker:** the early read of a pointer held as an integer's representation (`heldBytes`) | #320 | #320 (open) |
| 5. **blocker:** the early read barred by a builtin in `e` (`RExpr.earlyOk`) | #320 | #320 (open) |
| a positive bound above `SIZE_MAX` (`Red.vlaBoundL`, `Step.vlaBoundUB`) | C17 asks only a positive evaluated bound (6.7.6.2p5); a typedef, a parameter or a type name can carry one without allocating or taking `sizeof`. Only a bound expression of a type wider than 64 bits can have such a value, so 7b refuses a bound expression of type `__int128` or `unsigned __int128` in every bound form (a declarator, a typedef, a type name, a parameter, an adjusted-away outer parameter bound), with its own message and a direct test of its classifier (the generic integer-type checks may also refuse the expression), and a positive `unsigned long` bound as the control | new refusal in 7b |
| the outer parameter bound evaluated on entry (`Param.outerBound`, C17 6.7.6.3p7, 6.9.1p10) with the model's restrictions | an enumerated read has no step (#416): kept out by the intake's type checks, which admit no object of enumerated type, and 7b asserts it for a bound expression (an `IntakeTests` declaration), adding a refusal if one is not; an x87 value: kept out by `slice.type` (`long double` values); an indeterminate operand: the general entry for indeterminate values (*Bytes and the uninitialised-read rule*, #574), which applies to every expression and is not VLA-specific | #416, #574 (open) |
| an indeterminate value in a bound (`unsigned n; leave_unchanged(&n); int a[(n & 1u) + 1u];`: C17 gives an unspecified value and a positive bound, 3.19.2–3, 6.2.6.1p5, 6.3.2.1p2; the model gives `mixed`), and in a parameter bound, a type-name bound, or a value read from a VLA element | the VLA spellings of the general entry (*Bytes and the uninitialised-read rule*, `c17-147`, #574), which no syntactic refusal short of refusing common programs keeps out: admitted by 7b (coordinator ruling): the entry's C-SEMANTICS.md reachability text names the VLA route, with a pinning test; the fix issue carries a comment that the fix must cover VLAs and `alloca` too; listed in section 8 for the merge digest | #574 (open) |
| a conversion to a pointer to a VLA type from a less aligned pointee (`char a[8]; (int (*)[n])a`: defined where the placement aligns `a`, C17 6.3.2.3p7; `Conv.ptrToPtr` asks the alignment over every permitted placement) | the VLA spellings of the alignment entry (`c17-129`, blocking: #925). No syntactic refusal covers them: comparing the cast's pointee alignments misses `char a[8]; void *v = a; int *p = v; int (*q)[n] = (int (*)[n])p;` (equal nominal alignments, while `Mem.Aligned` asks every placement) and the conversion from `void *` (`int (*q)[n] = v;`, unchecked). The evaluated `int (*q)[n] = v; (void)sizeof *q;` (#219's evaluated operand decays, which asks the same question) is refused by the non-name designator refusal below. The casts are admitted by 7b (coordinator ruling): the entry's C-SEMANTICS.md reachability text names the VLA route, with a pinning test; the fix issue carries a comment that the fix must cover VLAs and `alloca` too; listed in section 8 for the merge digest | #925 (open) |
| bound order that changes definedness: the pinned frontend evaluates a declarator's bounds innermost first, so in `int a[set()][get()];` (`set` sets a zero flag and returns 1, `get` returns the flag) the model checks a zero bound and is undefined, while C17 allows `set()` first and a valid `int[1][1]` (6.8p4, 6.5.2.2p10, 6.7.6.2p5); likewise a typedef declarator, `sizeof(int[set()][get()])`, a parameter declarator's bounds evaluated on entry (6.9.1p10), and a cast whose operand sets what its type name's bound reads | a refusal in 7b (a dedicated case of `slice.vla`), conservative on the AST, since the frontend's fixed order can change definedness through any side effect that C17 lets intervene between bound reads, or between a bound and a cast operand, even where every bound is read-only (`static int n;` with `set()` setting `n = 1`: in `return sizeof(int[1-n][n]) + set();` C17 allows `1-n`, then `set()`, then `n`, both bounds 1, while the frontend reads `n` first; in `return ((int (*)[n])*q != 0) + set();` with `set` also clearing `q`, C17 allows `*q`, `set()`, then the bound). The rule works on evaluation groups: a run of bound setters with nothing else between them (consecutive `vlaBound` statements, which the AST cannot tell apart from separate declarators: an unused `typedef int Row[set()][get()];` leaves two and no typedef marker, as two successive one-bound typedefs can; all of a function's parameter bounds evaluated on entry), and a full expression containing a `vlaBoundExpr`, with its cast's or compound literal's operand and its sibling evaluations. A group is refused when it contains a side effect anywhere (a call, an effectful builtin node such as `__builtin_memcpy` or an overflow builtin's store, an assignment, an increment or decrement, a volatile access), unless it is exactly one bound setter whose own bound expression holds every side effect and no other source evaluation that can interleave with the setter is in the group (`int a[f()];`, or a full expression `sizeof(int[f()])` alone, or only consumed by an operator of its result: an explicit scalar cast of the `sizeof`, as in `return (int)sizeof(int[f()]);`, consumes the result after the bound is evaluated, C17 6.5p1, 6.5.4, 6.5.3.4p2, so it is not a sibling, while a cast whose operand can change the bound is, and stays refused). The compiler-generated consumers of the saved bound are not siblings: the `vlaSizeof` that computes the size from it and a declarator's allocation from it, which the frontend emits after the setter and which have no source side effect. A sibling is any other source evaluation of the group: another bound, a cast's or compound literal's operand, or another operand of the enclosing full expression (C17 6.5.3.4p2, 6.7.6.2p5, 6.8p4). The exception also requires that the setter's expression contain no evaluated type-name bound itself: the exception checks the setter's operand recursively, since a nested `vlaBoundExpr` is evaluated before its cast operand while C17 lets the operand's effects come first (`int a[1 + ((int (*)[n])(set(&n), (void *)0) == 0)];` with `n == 0` and `set` storing 1, length 2 in C17; refused, as are the one-bound typedef and the single adjusted-away parameter bound of the same shape, evaluated on entry, 6.9.1p10; `int a[set(&n)];` the positive control; C17 6.5.4, 6.5.2.2p10, 6.7.6.2p5). Tests, each asserting the bound-order message: `int a[set()][get()];` and its typedef, `sizeof` and parameter forms, the two-typedef run, `int n = 0; int a[(__builtin_add_overflow(1, 0, &n), 1)][n];` (no ordinary call or assignment), the two cast cases (`(void)(int (*)[n])(set(&n), (void *)0);`; `(int (*)[set()])*p` with `set` clearing `p`, 6.5.3.2p4), and the two read-only cases above; lean-c-frontend's `vla_bound_interleave.c` (`sizeof(int[f() + g()])` with a sibling `h()`) refused, with an accepted derivative that moves `h()` to its own statement (its `sizeof(int[f() + g()])` is one setter followed by its generated `vlaSizeof`), and `return (int)sizeof(int[f()]);` accepted, both positives pinned on their lowered shape (a `vlaBoundExpr`, then the `vlaSizeof` reading the saved bound), under an execution oracle allowing every call order C17 6.5.2.2p10 permits (6.8p4, 6.5.4, 6.7.6.2p5) | 7b's text |
| an evaluated `sizeof` operand over shorter live storage: `char a[2]; char (*p)[n] = (void *)&a; return sizeof *p;` with `n = 3` (C17 6.3.2.1p3 exempts the operand of `sizeof` from decay, and 6.5.3.4p2, p4 compute the size from the type, reading no byte); after #219 the frontend evaluates the designator through `.arrayDecay`, and `Red.arrayDecay` asks `Mem.Resolve` for the full three-byte extent and reaches `.wrong` | a refusal in 7b (a dedicated case of `slice.vla`): an evaluated `sizeof` whose operand is a retained VLA-typed designator (one the AST keeps as a discarded decay) other than a named VLA object (whose full extent is live by construction), until the frontend or the semantics represents the evaluated designator without the decay's extent check. Designators the frontend still erases after #219 are outside the rule: the null designators `sizeof *(0 ? p : 0)` and `sizeof ((0 ? p : 0)[0])` (with `int (*p)[n]`, `n == 1`; C17 6.5.3.4p2 evaluates them and 6.5.3.2p4 makes the null dereference undefined) leave a `vlaSizeof` with no decay and no bound, so the marker does not see them either: they are more defined than C17, recorded in section 8 in decision 72's form (*forbids* a pass from treating such a `sizeof` as undefined), with the named-array zero index (`sizeof b[0]`), which is safe. Tests: both null spellings accepted with the size, beside the retained `sizeof *p` refused and the safe named zero index; the short-backing case refused, a named VLA's `sizeof` accepted; the pre-7b-3 C-step matrix gains the live short-backing case | 7b's text |
| an optional `sizeof` bound (`c17-119`'s less-defined arm): `sizeof(int (*[n])[m])` with `n = 1`, `m = 0` is one pointer's size, independent of `m`, and C17 6.7.6.2p5 allows skipping `m`; the pinned lowering evaluates `m` and the model rejects zero | a refusal in 7b (a dedicated case of `slice.vla`): a variable bound below a pointer derivation in the type name or operand type of `sizeof`, where it cannot affect the result; and, in an evaluated `sizeof` operand, any bound setter other than those of the operand's own type (`int a[n]; return sizeof *((void)(int (*)[m])0, &a);` with `n = 1`, `m = 0`: the operand has type `int[n]`, the cast's bound cannot affect the result, C17 6.5.3.4p2, 6.5.17p2, 6.7.6.2p5). Tests: both, each with a bound whose evaluation changes definedness. This refusal and the evaluated non-name designator refusal (the row above) both use `slice.vla`, so each has its own message, both are evaluated on the retained AST without short-circuit, and the tests assert the message (and test the optional-bound classifier directly). The rule also recognises an erased bound: in `int n = 0; (void)sizeof(int (*)[++n]); return 1 / n;` (C17 6.7.6.2p5 allows evaluating `++n`) the frontend emits a constant `sizeofType` whose operand type has `[*]` under a pointer, with no setter, which the pin keeps; that refusal is tested, paired with the `_Alignof` refusal below, pinning the lowered shape (the frontend lowers an evaluated operand to a comma with a discarded decay before `vlaSizeof`). The bound can also be erased with the whole operand: in `int f(void) { int n = 0; (void)sizeof(((int (*)[++n])0) == 0); return 1/n; }` the operand has type `int`, `sizeofValue` records a constant `sizeofType int`, and `ToAst` drops the expression with its cast, so the AST has no setter and no pointer type to see (C17 6.7.6.2p5 allows evaluating the bound, making `f` return 1); today `profile.vla` refuses it during elaboration. So 7b needs the refusal before erasure, on every path: a profile class protects only source compilation, while an AST elaborated outside the driver's profile (a frozen record, `--compile-frozen` and its replay) would keep a VLA and lose the erased bound. The prerequisite of 7b is therefore a lean-c-frontend request for a marker that survives elaboration and serialisation (the `sizeof` node records that a variably modified type name was erased from its operand), which the slice refuses, and its consumer repin in lvcc (with any AST compatibility handling and a test on the effective pin); and, since an older producer saves a plain `sizeofType int` with no marker, frozen intake from pre-7b-5 (the marker's consumer PR, so 7b inherits it; the single activation point) accepts only a marker-capable document, refusing every older frozen input, VLA or not. Marker capability is evidence on the raw document, checked before decoding or normalisation: the producer (lean-c-frontend #386) writes a mandatory document-level `"capabilities"` field containing `"sizeof-erased-vm"` (the request's second option; the AST format version is unchanged), whose absence marks a pre-marker document (the frontend has kept format version 1 through additions such as #365, and one more optional field at version 1 would leave a new unmarked document and an old one that erased the bound indistinguishable). This refuses every pre-marker input since a pre-marker producer can erase the only VLA-related construct (`int f(void) { int n = 0; (void)sizeof(((int (*)[++n])0) == 0); return 1 / n; }` freezes as a plain `sizeofType int` with no VLA) (tests: a genuine pre-marker frozen input whose only VLA-related construct was erased, refused on `--compile-frozen` and on sidecar replay; one with the erased bound and a VLA, refused; the new producer's marked input, refused by the marker; the new producer's unmarked input with no erasure, accepted; and, since a genuine pre-marker sidecar also carries the old frontend pin, which `AstRecord.checkParsed` refuses before reading either AST document, a current-envelope record (current pins, consistent document digests) holding a pre-marker document, asserting the capability diagnostic itself; the capability check sits at the raw-document boundary in `checkParsed`, shared by `--check-ast-record` and standalone sidecar replay, so one fixture covers both); tests pin this scalar-result case beside the pointer-result case, on the source and frozen paths (with `char a[k]; a[0] = 1;` and `return a[0] / n;` so that the frozen AST keeps a VLA). `_Alignof`'s operand is unevaluated (6.5.3.4p3) and the frontend discards its bound statements, but #386 marks `_Alignof` nodes whose variably modified bound was erased as well, and the slice refuses the marker on both operators, by a scan that reaches every operand, including those `Slice.checkNode` validates through `memcpyLen?` rather than `checkExpr` (`__builtin_memcpy(d, s, sizeof(((int (*)[++n])0) == 0)); return 1 / n;` from `n == 0` keeps the marked `sizeofType` in the size operand; refused with the marker diagnostic, an ordinary `sizeof(int)` copy the control) (one intake outcome, asserted on the source and frozen paths for `_Alignof(int (*)[m++])`); the control that `m` stays unchanged lives at the frontend boundary (an elaboration test that the AST has no bound setter, with #386's marker). The evaluated VLA *expression operand* stays #219's (case 3). A third erasure leaves no `sizeof` node at all: dimension folding. In `int f(int n) { int m = 0; int a[n][sizeof(int (*)[++m])]; a[0][0] = 1; return a[0][0] / m; }` with `n == 1`, the frontend at 870a92d5 folds the inner dimension into `ArrayLen.fixed` (its docs/AST.md counts it among the integer constant expressions it folds) and drops `++m` with no marker, while C17 6.7.6.2p5 leaves the size expression's evaluation unspecified as in any `sizeof` operand, so an execution evaluating it returns 1 and the model divides by zero (6.5.5p5); likewise a block-scope typedef's dimension (6.7.8p3) and a definition's parameter dimension evaluated on entry (6.9.1p10). The retained VLA keeps only `n`'s setter, so neither the marker scan nor the optional-bound classifier sees it: pre-7b-5 therefore also needs the evidence through folding (lean-c-frontend #403: a serialised marker on the folded dimension, or a refusal before folding on every producer path), which the slice refuses where the producer serialises a marker (if #403 refuses before folding instead, ordinary source compilation ends at the producer's diagnostic and the slice sees no such document). Either way, a #386-only producer declares `"sizeof-erased-vm"` and still folds the dimension unmarked, so #403's producer evidence is a further capability in the same field (its name fixed by #403), required wherever `"sizeof-erased-vm"` is checked (both replay documents, the detached comparison AST and certificate ingestion), with a genuine #386-only input refused beside the pre-#386 input and the fully capable control; tests, for the declarator, typedef and parameter forms, following #403's disposition: if it refuses before folding, the producer diagnostic on the source form and the capability diagnostic on the genuine #386-only frozen form; if it serialises a marker, the slice's marker diagnostic on both paths; an ordinary fixed dimension (`int a[n][4]`) accepted as the control | 7b's text; lean-c-frontend #403 |
| a foreign row pointer into an empty flexible member (`int rows[][3]` at the end of an announced block): a foreign function returns its first row's pointer through `void *`, the unit takes it as `int (*p)[n]` with `n = 3` and evaluates `*p != 0`; C17 6.7.2.1p18 allows forming it without accessing an element, while `decayExtent` asks the runtime row's bytes | a new spelling of the flexible-member entry (#783), independent of #925; no syntactic refusal sees the foreign provenance. admitted by 7b (coordinator ruling): the entry's C-SEMANTICS.md reachability text names the VLA route, with a pinning test; the fix issue carries a comment that the fix must cover VLAs and `alloca` too; listed in section 8 for the merge digest. #783's fix (in progress) makes a non-VLA decay ask for no bytes, but VLA decay keeps `vlaExact`, so this route stays less defined after it: #885 (#783's fix) retires `c17-153` and adds `c17-160`, a *more defined* entry for one-past and partial decays of non-runtime types; it does not cover this case (`decayExtent` keeps `vlaExact` for every run-time-length type) and records it only as text: case 6 of *Lifting `slice.vla`*, the flexible-member bullet under *Intake refusals for VLAs*, and an `IntakeTests` guard pinning the diagnostics of `void *row(void); int f(int n) { typedef int Row[n]; Row *p = row(); return *p != 0; }`. So 7b adds its own less-defined row (the next free anchor at the time, `c17-162` or later; 161 is #752's) with an issue, and points the text present when it lands at it (#885's case 6 and the flexible-member bullet if #885 landed first, else the current `c17-153` text and the bullet), unless a fix of the run-time decay has already landed on main, in which case it updates the cross-references to that fix; if #885 lands second, #885 preserves the reference to 7b's row in the text it replaces (7b itself makes no `decayExtent` change, which is outside its trusted files); pinning tests: a foreign result and a callback argument with the enclosing block's provenance | #783 (open) |
| pointer bytes that outlive a new dynamic object: `unsigned char bytes[8]; int *p = 0; { int a[n]; p = a; __builtin_memcpy(bytes, &p, 8); } return bytes[0] + 1;` (C17 6.2.6.1p4, 7.24.1p3 keep the copied byte; the model made it undefined once `a` died until C2a of #267's indeterminate-read fix, `Mem.intByte`), the related read of the pointer object's own representation (`c17-144`, 6.2.4p2, 6.2.6.1p4–p5), and `alloca`'s spelling (the allocating function copies the representation into caller-owned storage and returns) | the scalar copied-byte read is defined since C2a (6.2.6.1p4, 7.24.1p3), so the planned pinning tests, the VLA's exit (7b) and the allocating function's return (7c), separately, are to be positive: `bytes[0] + 1` steps to the copied byte plus one; what remains are the boundary observations of such a byte (a return's snapshot, the shared view, an aggregate argument's view: `c17-143`, C2b) and the pointer-valued reload's provenance (#514), the entries' C-SEMANTICS.md reachability text naming the VLA route (and 7c the `alloca` route); admitted by 7b (coordinator ruling); the fix issue carries a comment that its fix must cover VLAs and `alloca` too; listed in section 8 for the merge digest | #514 (open), C2b |
| two copies of one indeterminate byte: `__builtin_memcpy` of one byte of `unsigned char a[n]` (7b) or of an `alloca` block (7c) into two one-byte arrays, then `1u / (left[0] == right[0])`: C17 gives 1 (6.2.6.1p4, p6, 7.24.2.1p2), the model can choose different bytes | the VLA and `alloca` routes of the indeterminate-copy entry (`c17-149`, #719); the plan admits them on the conditions of the four entries above, confirmed by the coordinator; pinning tests: the VLA and the `alloca` route | #719 (open) |
| an indeterminate pointer passed by value: `int *p = 0; { int a[n]; p = a; } return ignore(p);` with `ignore` discarding its parameter (C17 6.2.4p2, 6.2.6.1p5, 6.5.2.2p4, 6.8.6.4p3), and a pointer value retained after its `alloca` block's lifetime ended with the allocating function, later passed by value | the VLA (7b) and `alloca` (7c) routes into *Restrictions* 2 (`Passable` rules out the call; and the return routes, `int *f(int n) { int *p = 0; { int a[n]; p = a; } return p; }` with a caller discarding the result, which `Step.retIndetUB` takes to `.wrong` for an internal call and the ABI check for an external return, C17 6.2.4p2, 6.8.6.4p3, and the `alloca` pointer saved through an out-parameter and returned by the caller after the allocating function returns; pinned at the return boundary), a by-value use distinct from #514's representation bytes; the plan admits them on the conditions of the four entries above, confirmed by the coordinator; the fix issue (#905) says the fix must cover VLAs and `alloca` too; pinning tests: the VLA and the `alloca` route | #905 (open) |
| VLA pointer operations on a foreign startup pointer: a foreign unit defines `static int a[2][2]; int (*row)[2] = a;`, the compiled unit declares `extern int (*row)[2];` and evaluates `((int (*)[n])row + 1) != 0` with `n = 2` (C17 6.5.6p8, 6.7.6.2p6 give the second row); *Restrictions* 7 lets the loaded bytes of `row` reconstruct an aligned address with empty provenance, `a` having no source block, so the cast steps and `Red.vmPtrAdd` has no `Mem.PtrAdd` rule; likewise `vmPtrDiff` on two such pointers and `vmPtrCompoundAssign`, `vmPtrIncDec` after saving the converted pointer | new routes into *Restrictions* 7 and its TRUST boundary, admitted by 7b on the terms of the four-entry ruling (coordinator ruling: confirmed, as for *Restrictions* 2): the entry's C-SEMANTICS.md reachability text names the VLA route, with a pinning test (the addition case); listed in section 8 for the merge digest; no fix issue: the reachability text cites the *Restrictions* 7 and TRUST.md passages | 7b's text (*Restrictions* 7, TRUST.md) |
| an initialiser list whose layout order hides a bound: `long r[2] = { (long)sizeof(int[n]), (finish(), 0) };` with `n == 0` and `finish` terminating the program (C17 6.7.9p23 allows the second initialiser first, so `finish` can end the program before the invalid bound is evaluated; `Step.initEarly` keeps it behind the first, because the second initialiser's implicit `int`-to-`long` conversion satisfies `convAtWrite`; the first has an explicit cast) | a new route into the initialiser-order entry (#812); the bound-order rule sees one full expression and the existing initialiser checks have no trigger for this layout. Admitted by 7b on the terms of the four-entry ruling (coordinator ruling: confirmed): the entry's C-SEMANTICS.md reachability text names the VLA route, with a pinning test (the case above, and `(finish(), 0L)` as the control for the implicit conversion); the fix issue carries a comment that the fix must cover VLAs; listed in section 8 for the merge digest | #812 (open) |
| VLA pointer operations on a foreign result into storage no announcement describes: a foreign function returns `rows + 2` from its private `static const int rows[2][2]`, the unit binds it to `const int (*p)[n]` with `n == 2` and evaluates `p[-1][0]` (C17 6.5.6p8, 6.7.6.2p6); read-only foreign data cannot be announced, `OfAbi.ptr` rebuilds a pointer with empty provenance and `Red.vmPtrAdd` has no rule; likewise `vmPtrDiff` on two such results and `vmPtrCompoundAssign`, `vmPtrIncDec` (`p -= 1`, `--p`) | new routes into *Restrictions* 8 and its TRUST boundary (a run-time foreign result, apart from *Restrictions* 7's startup pointers and #783's flexible member). Admitted by 7b on the terms of the four-entry ruling (coordinator ruling: confirmed), as for *Restrictions* 7: reachability text naming the VLA route, a pinning test (the foreign-result addition), the fix issue (#915) saying the fix must cover VLAs and `alloca`, listed in section 8 | #915 (open) |
| `__builtin_expect` (#358) on VLA routes: a VLA element through the call boundary (`int a[n]; a[0] = 1; a[0] = __builtin_expect(a[0]++, 1L); return a[0];`, GCC 11.5 returns 1, C17 6.5.2.2p10, 6.5.16p3 under the profile's reading of builtins as callees); a VLA bound setter in the hint (`int n = 1; (void)__builtin_expect(x, ((void)sizeof(int[n++]), 1L)); return n;`, GCC evaluates the hint and returns 2, 6.5.3.4p2, 6.7.6.2p5); and an `alloca` in the hint while a VLA is live (`(void)__builtin_expect(x, (use(__builtin_alloca(8)), 0L));`, GCC runs both calls) | refused on both paths, not admitted (coordinator ruling, 22 Dec, ledger 188 E a, superseding the 20 Dec admission, whose premise was a frontend that dropped the hint and the boundary): the pinned frontend (lean-c-frontend#400) keeps a `__builtin_expect` with a side effect in an operand, the hint first, with a call's sequence points, as a statement expression, which `slice.expr` refuses in a frozen AST produced by the current pin as on the source path (a frozen AST from an earlier revision that erased the boundary stays under #358's *Not yet kept out*, its refusal being #1395), so none of the three reaches the model or the compiled code (and the `alloca` stays in the AST that `slice.vla-alloca` reads); the ordinary source path refuses them earlier by `profile.vla` (the `alloca` one also by `profile.alloca`) until 7b and 7c lift those. Tests: tests/driver/frozen-ast.sh's three #358 cases (`slice.expr` at the builtin's line, nothing written, the bound setter's by it alone), beside the scalar reject fixtures tests/intake/reject/expect-sequenced.c, expect-hint.c and expect-hint-fold.c; 7b adds the VLA element and the bound setter as source-path reject fixtures (`expect: slice.expr`) when it lifts `profile.vla`, and 7c the `alloca` one when it lifts `profile.alloca`. No test pins a divergent outcome: the planned frozen pin of the bound setter's 1 beside GCC's 2 is dropped, the route being refused. #358 stays open for the admitted case with no side effect in either operand (`x += (x = 1, __builtin_expect(2L, 2L))`), which no VLA route widens | #358 (open) |
| a live pointer whose bytes are rewritten with the same value: `int a[2][n]; int (*p)[n] = a + 1;`, its most significant byte (already zero on the address profile) replaced by an ordinary zero byte through the slice's one-byte `memcpy`, then `p - a` (C17 6.2.6.1p4, 7.24.2.1p2, 6.5.6p9 give 1); the model's TS 6010 reading rebuilds the pointer without provenance, its representation no longer being the original fragments and `a` never exposed, so `SameObj` fails; likewise addition and the updates through `Mem.PtrAdd`. All objects are live and the byte determinate, so neither #514 nor the indeterminate-value entries cover it | new routes into the representation entry (*provenance lost or replaced*, the TS 6010 reading). Admitted by 7b on the terms of the four-entry ruling (coordinator ruling: confirmed): reachability text naming the VLA routes, a pinning test (the difference above), the fix issue (#916) saying the fix must cover VLAs and `alloca`, listed in section 8 | #916 (open) |
| two members of one union through converted pointers beside a run-time stride: `union { long l; long long ll; } u = {0};`, `long *p` and `long long *q` from a saved `void *` to `u`, `int a[2][n]`, then `((*p = 1), a + 1) - ((*q = 2), a)` (C17 6.7.2.1p16, 6.5p2 distinguish the member objects, 6.5.6p9 gives 1); the footprint check sees the same block, offset and width, and no union-member node or call triggers `slice.union-unseq`, `slice.union-addr` or `slice.call-order` | the documented #455 pattern with a newly admitted runtime-stride operation. Admitted by 7b on the terms of the four-entry ruling (coordinator ruling: confirmed): reachability text naming `vmPtrDiff` and `vmPtrAdd`, pinning tests for both operand patterns, the fix issue's comment that the fix must cover VLAs, listed in section 8 | #455 (open) |
| the `[static n]` parameter's minimum-access contract (`int f(int n, int a[static n])` called with a null `a`: C17 6.7.6.3p7 asks that the argument give access to `n` elements) | the bound itself is kept (`Param.outerBound` records it, `static` included, and evaluates it on entry, with its side effects); only the caller's minimum-access obligation is not enforced: more defined than C17, an existing model choice. 7b records it beside the outer bound's evaluation, in decision 72's form (*more defined than C17 (6.7.6.3p7): forbids* a pass from inferring `a != 0` from `static`), and its admission test checks the bound's side effects apart from the contract, with a regression that `int f(int n, int a[static n++]) { return n == 2 && a == 0; }` called as `f(1, 0)` returns 1 (C17 6.9.1p10 for the entry evaluation) | 7b's text |
| a `register` VLA (`register int a[n]; a[0] = 1;`, whose decay C17 6.3.2.1p3 makes undefined; the frontend keeps no `register` mark) | more defined than C17, not less: the decay is defined here. 7b records it in decision 72's form ("*More defined than C17 (6.3.2.1p3): forbids* a pass from treating the `register` spelling alone as making the decay undefined, for example deleting the path of `int f(int n) { register int a[n]; a[0] = 1; return a[0]; }`, which the model returns 1 on"), carried into section 8's list and the section 9 edit, and moves it out of *Excluded, wrong until the frontend is fixed* | 7b's text |

These are C semantics, frontend or intake work, done beside the
compiler PRs 1 to 6, which proceed behind the refusals, with these
dependencies (section 10): pre-7b-4 comes before PRs 2 and 3; and PR 2
proves the pointer-update lowering against today's C rules, so a
semantics fix that lands after it (#320's, or #319's if it is the
semantics option) updates PR 2's proof as part of that fix, the fix's
PR owning the update.

## 4. The intermediate forms

### 4.1 `Lc`

* `Sty.size`, a new abbreviation for `.int .b64 false` (`size_t`, as
  `Sty.offset` is `ptrdiff_t`).
* `Func.dyns : List DynDecl`, the function's dynamic slots, apart from
  its static `slots` (so `progExtra`'s positive sizes and
  `FrameLayout.WF`'s static offsets stay about static slots only;
  `Lc.Ok` and `Cfg.Ok` ask the identifiers of `slots` and `dyns` to be
  distinct). A `DynDecl` has an identifier and `type`, the template of
  the array's declared type: the type with its variable lengths as holes
  (`.variable _`, whatever the bound's name). Its alignment is 16 (V10).
  A dynamic slot never appears in a `scope`'s list or a `goto` path.
  Its block gets C's typed snapshot (coordinator ruling Q-3b-dyn (a);
  ruling Q-D, shared with docs/design/SUBOBJECT-PTR.md's S2a, which
  landed it in slice S2a P3 of #1037). An allocation instantiates the
  template with its evaluated dimension operands (`IR.dynInst`). Each
  hole takes the next dimension, a nonnegative integer, and every
  dimension must be used. The holes are taken in the places C's
  `snapLens` reaches (pointers, array elements, atomic types, function
  return types), an array's own length before its element's, so `int
  a[n][m]` takes `[n, m]`. The instance, read with the function's tables
  and unit (`ObjTables.declTy`), becomes the block's `Block.ty`. That is
  C's `vlaTy` of the declaration (docs/design/C17-PROFILE.md section
  4.5) when the function's tables and unit are the C unit's and the
  dimensions supply the saved bound of every hole `dynInstLens`
  traverses, holes that do not affect the byte size included (`int
  (*a[m])[n]`'s `n`); C's `VlaSizeOk` alone fixes only the
  size-relevant bounds. Under that precondition, which PR 3's lowering
  establishes, and V10's alignment (`C.vlaAlign al = 16`: an
  `_Alignas(32) int a[n]` has C's block at 32 and the IR's at 16, C17
  6.7.5), `IR.allocDyn_vla` (whose premises are the alignment and the
  equality of the declared types) is an equality of the whole block,
  `Block.ty` included. `n` stays the canonical byte size. The checked
  fact is that `n` is the instance's exact size (`IR.dynSnap`:
  `ObjTables.exact`, the frontend's `sizeOfTy` of the instance, which
  is C's `vlaExact` of the declared type). C's `PTRDIFF_MAX` cap is not
  asked. The block's `const` and volatile bits are the instance's, as
  in C. A store to a `const` element of a dynamic slot, or an ordinary
  access to a volatile one, is now undefined in the IR as in C
  (`Compile.LineariseTests.lin_const_vla`, `lin_volatile_vla`). `alloca`'s block stays
  `untyped`, `allocDyn`'s default, as C's is. This slice records
  the snapshot; reading it (S2a's `root`) is subsequent S2a work. Tests: `int a[n][m]` at dimensions
  `(2, 3)` and `(3, 2)`, of equal byte size and different shapes,
  through C and the IR (`Cfg.DynTyTests.dyn_shapes`); `int (*p[m])[n]`
  with a bound behind the pointer and a dimension temporary
  (`dyn_ptr_rows`); a union element in unit 1's table
  (`dyn_union_unit1`); `int a[n][0]` (a GNU zero-length row), of
  canonical size 0 in a one-byte block (`dyn_zero_row`), and its
  `const volatile` form's reserved byte, `const` and not volatile
  (`dyn_cv_zero_row`); and shape mismatches, a dimension left over and
  a product beyond `2 ^ 64` (`dyn_shape_mismatch`); holes below a fixed
  outer length, in an atomic type and in a function's return type
  (`dyn_fixed_outer`, `dyn_atomic_ptr`, `dyn_fn_ret`); a negative
  dimension (`dyn_negative_dim`); and one site run twice with `[2, 3]`
  and `[3, 2]` (`Cfg.SemTests.dynAlloc_rebinds_shapes`). The lowering of VLA
  objects (PR 3) fills each slot's template in `Func.dyns` and puts its
  saved-bound operands in each `dynAlloc`'s `dims`.
* `Stmt.dynAlloc (s : SlotId) (n : Expr .size) (dims : List (Expr
  .size))`: a new instance of `s` of `vlaBytes n` bytes at 16,
  indeterminate, of the declared type above, with the placement
  condition as `vlaAllocV`'s (`Mem.Consistent`), undefined without one,
  as `vlaAllocUB`. The lowering computes `n` before it, as the full
  expression of `Stmt.vlaAlloc`'s canonical size. For a declared slot,
  where `n` or a dimension evaluates to no value (`none`, `1 / 0`) or
  to one that is not an integer (an indeterminate value, `Val.undef`),
  the step is undefined, before any placement question, as
  `vlaAllocUB`'s invalid-result case is. It is also undefined where
  the dimensions do not instantiate the template to a type of exactly
  `n` bytes. These are the IR's checks: C's `vlaAllocUB` asks
  `VlaSizeKnown`, so where C's exact size is unknown its allocation is
  stuck rather than undefined; the lowering never produces such an
  allocation (below). An undeclared slot has no step at all, even where
  its size or a dimension fails to evaluate: the declaration is checked
  first. Tests distinguish an indeterminate size from
  zero and from an integer that cannot be placed. The lowering's
  simulation covers C's defined allocation steps (`vlaAllocV`); where
  `VlaSizeOk` fails with `VlaSizeKnown` (an inexact size, or one above
  `PTRDIFF_MAX`) the source is undefined (*Restrictions* 1, section 8)
  and nothing is asked; `VlaSizeKnown` holds for every admitted
  `vlaAlloc` (section 3.1), so there is no stuck case.
* `Stmt.dynFree (ss : List SlotId)`: the end of the instances of
  `ss`, `vlaFreeS`'s `m.freeAll` in the same order.
* `Stmt.dynExit (ss : List SlotId) (j : Stmt)`: `vlaExitS`: the
  instances of `ss` become a `Cont.scope` frame, innermost, and `j`
  runs; `j`'s exit or `goto` frees them first, as it frees the scopes
  it leaves, and a `ret` frees them first after evaluating and checking
  its value. For `return e` in a VLA's scope the lowering emits `e`'s
  prelude (its loads, calls and stores, as for any return) and then
  `dynExit ss (ret atom)`, so the arrays are alive while `e` runs; the
  simulation relates the prelude to C's evaluation of `e` under the
  pending `vlaExit` frame. Tests: `return a[0]`, and a return
  expression that calls out, with a callback reading the array, before
  it dies (PR 3 asserts the lowered shape; 4b's hand-built `Cfg`
  fixture runs the callback; the execution of the actual lowered
  prelude, `return use(a)`, runs in the later of PR 3 and 4b, or in
  7b, C17 6.2.4p7, 6.8.6.4p3).
* `Instr.ptrAddDyn (x : Temp .ptr) (p : Expr .ptr) {w s} (k : Expr
  (.int w s)) (sub : Bool) (stride : Expr .size)`: `Red.vmPtrAdd`
  exactly: the index is the promoted integer with its own type and
  signedness (the frontend does not convert it to `ptrdiff_t`: with a
  positive stride, adding `ULONG_MAX` is a huge positive index, with no
  step past the object, not `-1`; with a wrapped stride of zero the
  displacement is zero whatever the index), `sub` its direction (`p - i`, `p -= i`, `--`), the offset
  the exact product with the wrapped `size_t` stride (`c17-120`), the
  in-bounds premise of an ordinary `ptrAdd`, and its memory update,
  `Mem.commitAdd` (for an ambiguous pointer at the boundary of two
  adjacent blocks a positive displacement picks the upper block and
  commits that choice for the other values of its ambiguity class; a
  zero displacement commits nothing). Like `ptrAdd`, its in-bounds
  check is the allocation's, not the inner array's (`c17-17`'s
  row-bound rule; its runtime-stride spelling is recorded in section 8).
* `Instr.ptrDiffDyn (x : Temp .offset) (p q : Expr .ptr) (stride : Expr
  .size)`: `Red.vmPtrDiff`'s value where its premises hold (the same
  object, a positive stride dividing the byte difference exactly, a
  result representable in `ptrdiff_t`, the pointer-ambiguity update of
  an ordinary `ptrDiff`), provenance-preserving (no `ptrToInt`, so `p -
  p` exposes nothing). It does not check `SameVmSize` (the operand
  types' saved bounds, which pointer values and one stride cannot
  carry): where `SameVmSize` fails, `Red.vmPtrDiff` does not reduce the
  completed node, which is in `NodeInSlice`, so `Step.exprUB` takes the
  execution to `.wrong` (incompatible types, C17 6.5.6p3, 6.7.6.2p6;
  unlike the stuck unknown-size allocation above), so the simulation asks
  nothing, and the IR's result there is never observed by a defined
  source execution. The lowering evaluates both operands, then the stride
  expression (`vmStride`, `Red.vmStride`: an operand may save a bound
  the stride reads, `((int (*)[n])p) + 1`). `vmPtrCompoundAssign` and
  `vmPtrIncDec` use `ptrAddDyn` with their load and store, in their C
  order (`Red.vmCompoundStride`, `Red.vmIncDecStride`), each direction
  of `+=`, `-=`, `++` and `--`. A lowering fixture over `int
  a[3][n]` pins the used results: `old = p++` captures the first row
  and a following `now = ++p` the third (C17 6.5.2.4p2, 6.5.3.1p2),
  since the integration cases discard the postfix result.
* `Stmt.alloca (x : Temp .ptr) (n : Expr .size)`, a statement with its
  own step (not an `InstrSem` instruction, whose result is only
  temporaries and memory): `Step.alloca`'s block, its pointer in `x`,
  and the continuation rewritten as C's `Cont.addBase` (the block
  appended to the outermost frame's list, the parameters', so only the return
  frees it, in that order, by any way out; an explicit return takes
  the return rule with the blocks still on the continuation, while
  falling off the end of a `void` function runs `nullEnd` on the
  parameter and `alloca` frame before `nullStop` makes the `.ret .void`
  state, and falling off the end of a non-`void` function (`int f(void)
  { use(__builtin_alloca(1)); }`, defined when the caller discards the
  result) runs the same cleanup before the missing-value return, so
  the memory-equality proof and its tests (in PR 1's return matrix)
  allow those silent steps, C17 6.2.4p2, 6.9.1p12; a hosted `main` is
  a separate case, `int main(void) { int n = 1; int a[n]; a[0] = 1; }`,
  for which the frontend appends a `return 0` wrapped in the VLA's
  cleanup ahead of the then unreachable terminal `vlaFree`, exercising
  `Term.ret`'s `first` and pruning, tested for exit status 0 and the
  cleanup order, C17 5.1.2.2.3p1); `allocaUB` without a placement, and undefined too where
  `n` does not evaluate to an integer (`allocaUB`'s case of a completed
  operand with no integer value). As in C, it is a call for
  sequencing: the lowering evaluates the operand first and settles its
  accesses and those of the sequenced operands evaluated before it
  (`PlugRet`): in `x += (x = 3, __builtin_alloca(1) != 0)` the comma's
  store is settled, and the assignment reads 3 and stores 4
  (`alloca_settles_comma`). `alloca_settles` is a reflexivity check on
  `Footprint.settleCall` and gives the new node no oracle, so 7c-1
  keeps `alloca_allocates` on the node with a nonempty argument
  footprint and adds a full-expression regression for the argument's
  own settling, `n = (__builtin_alloca(n++) != 0)` (C17 6.5.2.2p10,
  6.5.17p2).
* `Lc.Ok` states that a `dynExit`'s `j` is a jump (`exit`, `goto`,
  `ret none` or `ret` of an atom) and not another `dynExit`, the
  valueless return included (`void f(int n) { int a[n]; return; }`: the
  frontend wraps `.ret none` in `vlaExit`, C's `retNone` proceeds with
  the cleanup pending, C17 6.8.6.4p1–2, 6.2.4p7; tested: the explicit
  `return;` becomes a `Term.ret none` with `first = [a]`, the block
  freed exactly once, apart from the fallthrough cases), so the cleanup order
  needs no accumulation. The lowering's totality gets it from the slice's
  VLA structure check (section 3.1), not from the frontend's
  `WellTyped`.
* `Lc.DynScoped`, a structural predicate on `Lc` and a new premise of
  `Linearise.correct`: every `dynAlloc s` pushes a slot absent from
  the live stack (else `dynAlloc s; dynAlloc s; dynFree [s, s]; ret`
  would push `[s, s]` and pop it while the slot map holds only the
  second block, both cleanup operands naming it and the first block
  staying live until `Cfg`'s return frees it with no `Lc` cleanup,
  observable by saving and sharing the first pointer, C17 6.2.4p7; a
  hand-built `Lc` test at the `Linearise.correct` boundary, PR 1;
  `Cfg.DynOk` already excludes it); the abstract stack agrees at every label and
  `case` entry across all incoming edges, non-fallthrough ones included
  (`goto L; dynAlloc s; L: dynFree [s]; ret` is outside it: the jump
  bypasses the allocation; a switch dispatch into the region likewise;
  both are hand-built `Lc` tests); and each `dynAlloc s` lies in a statement sequence
  whose every way out (its end, an `exit`, a `goto`, a `ret`) passes a
  `dynFree` or `dynExit` naming `s`, innermost first, and no `dynFree`
  or `dynExit` names `s` outside that region; and, along the
  statement structure, an abstract stack of live instances in which
  each `dynFree` and `dynExit` pops exactly instances that are live,
  innermost first, so each instance's region ends exactly once (`dynAlloc
  s; dynFree [s]; dynFree [s]; ret` is outside it: `Mem.freeAll` would
  stamp a second death, while the linearised `free` skips the dead
  instance). Tests: a duplicate `dynFree` and a `dynExit` of a dead
  instance. The stack names an instance by its slot, so each dynamic
  slot has at most one `dynAlloc` site in the body (`Func.OneDynSite`):
  with two, equal stacks can hold different instances at a boundary
  (`if c { A; goto L; F } else { A; L: F }`, with `A` a `dynAlloc s`
  and `F` its `dynFree [s]`, brings the first arm's instance to `L`; a
  switch dispatch, a compound statement's fallthrough, a loop's back
  edge and an `exit` likewise). Reuse of a slot goes through its one
  site (a loop), and `A; F; A; F` is refused by design; the lowering
  makes one `dynAlloc` per VLA declaration, each with its own slot (the
  slice's check: each VLA's `vlaAlloc` occurs once and binds a distinct
  local). Tests: each of these, with the loop as the accepted
  control. Without it a hand-built
  function could allocate `s`, publish its pointer and return with no
  cleanup: in `Lc` the block would survive, while `Cfg`'s return frees
  everything in `live`; and a `dynExit` naming a dead instance would
  differ from the linearised `free`, which skips dead instances. PR 3
  proves `Lc.DynScoped` of the lowering from the slice's VLA structure check, and the
  composition discharges the premise; PR 1's tests include both
  hand-built counterexamples, outside the premise.

The C-to-`Lc` simulation keeps the memories equal (COMPILER-ARCH.md
§3.1): each new form performs exactly its C rule's `Mem` operations, in
its order (`Mem.freeAll` gives each freed block its own `died` stamp,
so the order of frees is observable in the memory).

### 4.2 `Cfg`

* `Func.dyns` as in `Lc`.
* `Inst.dynAlloc (s : SlotId) (n : Expr .size) (dims : List (Expr .size))`: as in `Lc`; the
  instance becomes `slots s` and is put at the front of `live`.
* The existing `Inst.free ss` frees dynamic instances too (it erases
  them from `live`).
* `Instr.ptrAddDyn` and `Instr.ptrDiffDyn` are shared instructions
  (`IR/Instr.lean`), with their steps in `InstrSem`.
* `Inst.alloca (x : Temp .ptr) (n : Expr .size)`, with its own step
  (as `alloc`): the block's pointer in `x`, the block appended at the
  end of `live`, after the parameters, where `Cont.scopes` puts the C
  block (`Cont.addBase` appends it to the call's outermost frame,
  `.endBlock params .stop`), so successive `alloca` blocks die in
  allocation order after everything else.
* `Term.ret (v : Option AExpr) (first : List SlotId)`: after the value
  is evaluated and checked (and, for a return to the environment,
  converted to its ABI value while the objects are alive; a step-level
  `retOut` test returns a pointer to the returning activation's live
  dynamic object and asserts that the ABI conversion produces its
  address, that the block dies, and that it is absent from the
  post-return sharing mask and the restricted history recorded in the
  pending frame (`Mem.SnapOK` still lets the raw snapshot hold bytes at
  that address, a valid control), C17 6.8.6.4p3, 6.2.4p2, p7), the
  instances of `first` die first, in order, then the rest of `live` in
  its order. Linearisation puts in `first` the dynamic slots of the
  `dynExit`s around the `ret`, innermost first, so that in `int a[n]; {
  int x = 1; return x; }` `a` dies before `x`, as C's return does: the
  return transition (`retInternal` or `retOut`) frees `a` and then `x`
  after evaluating and checking the value, `vlaExitS` only pushing the
  cleanup frame (the step test asserts `a` still live after the wrapper
  step and both deaths at the return, C17 6.2.4p7, 6.8.6.4p3).
  A `ret` with no `dynExit` around it has `first = []`, today's rule.
* Linearisation: `dynAlloc` is one instruction; `dynFree ss` is
  `free ss`; `dynExit ss j` is a single `free` of `ss` followed by `j`'s
  own frees, in one list (so no intermediate `Cfg` state has
  a dynamic instance dead while an ordinary one leaving on the same jump
  lives, which the equal-memory relation could not match; pinned by
  `while (1) { int x = 1; int a[n]; use(a, x); break; }`), for an
  exit or a `goto`, and `ss` prepended to `first` for a `ret`.

### 4.3 `Cfg.DynOk`, a proved checker

Linearisation can leave blocks no path from the entry reaches: it emits
a block for every labelled statement whether or not a `goto` names the
label, so code after a `return` that a label begins is kept (C17
6.8.1p4: the label leaves control flow unchanged, and 6.8.6.4p2: the
`return` has already left; `return; dead: side();` keeps the block), and
it can drop a declaration's straight-line
allocation while keeping such a block (`int f(int n) { return 0; int
a[n]; dead: a[0] = 7; return a[0]; }`). So the pipeline first prunes
the blocks unreachable from the entry (`Cfg.prune`, a proved pass: no
execution runs them, so the semantics is unchanged) and drops a
`DynDecl` only when no surviving instruction, `Term.ret`'s `first` or
slot expression names it (so a reachable `free [s]` whose only `dynAlloc
s` was pruned keeps `s` declared, and the checker rejects the missing
site, rather than leaving an undeclared operand that breaks `Cfg.Ok`);
the same rule holds for both prunes; selection then visits
only reachable blocks of dynamic functions. Both prunes apply only to functions with a
dynamic form (a `DynDecl` or an `Inst.alloca`), so a static function's
output is unchanged. A prune also keeps the imports (docs/design/OPT.md,
*Imports are kept*): the witnesses preserve, per kind, the relocation
evidence that can make a foreign definition available to the image
checker. `foreignMissing` looks for a foreign function definition by
name, and for a shared-library function that definition enters the
checker's model through the PLT entry of a direct call, which GNU `ld`
makes only for a used symbol. So removing the last reference,
`dead: (void)puts("x");`, could turn an accepted link into
`foreignMissing` when no separately linked object defines `puts` (one
that does keeps the link accepted either way). Each (symbol, kind) pair
the removed blocks held keeps a witness, unless a kept block of the
unit still refers to that pair or the unit defines the symbol (as
stated below), so the image keeps the evidence the
source body gave it (C17 6.9p5). The claim covers the references still
present in the linearised CFG (in `return a[0]; if (c) puts("x");`
`Linearise.go` can materialise the unlabelled branch body, whose call
reaches the prune and gets a witness): an unlabelled tail after a `return` (`return
a[0]; (void)puts("x");`, which C17 6.8.6.4p2 never runs) is discarded
by `Linearise.go` before any prune, as in static code today, and keeps
today's outcome (a checked link can report `foreignMissing`; the
existing limitation, recorded on #781, is not changed here; tested as
such). The prune records each (symbol, kind)
pair that only removed blocks referenced, that no kept block of the unit
references, and whose symbol the unit does not define (a removed direct call to a
function in the unit's definition set records nothing, nor does a
removed address of an object it defines, `&obj` in a dead block: such a
pair is not in the per-unit `Opt.Foreign g`, which excludes the
symbols `g` defines, whichever definition the link finally binds; a
weak definition in the unit can lose to another object's strong one,
LINKING.md, but the per-unit contract does not track that), in
the unit's import witnesses, which the middle end's `imports` rule counts and emission
emits as a local stub with a reference of that kind, unreachable along
compiled control flow (an environment call-in at its address is a
contract violation at the source, `.envWrong`, as no callable function
starts there, while the machine's `Open.Step.callIn`, which checks only
`OurCode`, is allowed: the proof and its fixture take the machine step
and check the source's `.envWrong`), placed
after the unit's functions. Source positions follow D1b1's rule for passes (`VerifiedCC/IR/Pos.lean`): a prune deletes a removed block's position entry with the block, so `posAligned` holds (PR 1, tested on the retained dead-label fixture); selection gives each instruction of a dynamic tile its source instruction's position (PR 5, `selPosBlocks`), and 6a's expansion of an allocation carries the allocation site's position to every instruction of its sequence; the position fixtures gain a pruned block and a dynamic operation followed by a separately positioned instruction. PR 1 adds the witness representation and
the prune tests; 6a, emission's private stage, emits the stubs and
proves their effect on the object and its imports (the frame and
relocation tests, on hand-built units); 7b runs the source
checked-link fixtures. Tests (7b): a checked link of `int main(void)
{ int n = 1; int a[n]; a[0] = 0; return a[0]; dead: (void)puts("x"); }`
with `extern int puts(const char *);` declared (without it the frontend
reports `decl.implicit-function` at the dead call, C17 6.5.1p2,
6.5.2.2p1), the checked link succeeding with the function import kept;
the second prune is exercised at `compileWithPasses` with a controlled
CFG-changing pass that makes a dynamic function's last call
unreachable (the scheduled constant folder keeps both edges of a
constant branch, so an `if (0)` call stays reachable to the walk), and
the ordinary-driver checked link of such a call goes to the later of
7b and the branch-folding pass.

`Cfg.DynOk` holds of every function with no dynamic form (no
`DynDecl`, `dynAlloc` or `Inst.alloca`), by definition, and the checker
accepts such a function without the worklist: the prunes skip static
functions, which can keep unreachable blocks (`extern void side(void);
void f(void) { return; dead: side(); }`), and the reachability
requirement below is the dynamic functions' only. The decision theorem
covers both cases; the static dead-label example is pinned through
`checkLinearised` and emission (accepted; both prunes the identity, by
printed form, with no witness; and `compileUnit`'s object has the same
printed assembly and definitions, `asm.print` and `defs`, as the
object emitted from the middle end's output without the prunes, still
making the dead block's call; frame metadata and pass counts are not
compared).

`Cfg.Ok` is extended with the declaration facts: the identifiers of
`slots` and `dyns` are distinct; every `dynAlloc s` has `s ∈ dyns`;
every identifier of a `free` is in `slots` or `dyns`; a `Term.ret`'s
`first` is in `dyns`; no static `alloc` names a dynamic slot (`Lc.Ok`
checks that no `scope` does, `Cfg` having no `scope`). `Cfg.Ok` is a premise of `DynOk`'s decision theorem, for completeness:
a dynamic function whose entry `dynAlloc 1; jump 5` targets a label
with no block satisfies `Cfg.DynOk` (the stack map gives the missing
label `[1]`) and is rejected by the checker, which reads a label it
never recorded as `[]`; `Cfg.Ok` rejects the dangling edge. Separately,
the tests check declaration failures at the `Cfg.Ok` boundary
(`dynAlloc unknown`, `free [unknown]`): with `dyns = []`, `dynAlloc
unknown; ret []` passes the conditions below and the checker, and
`Cfg.Ok` rejects it. For a function with a dynamic form, `Cfg.DynOk f` asks
the following; the site count is over every block of the function,
reachable or not, and the stack rules (a stack per point, uses while
live, `alloca` alone) are over its reachable blocks only, so removing
an unreachable block can change the verdict (a second `dynAlloc s`
there breaks the count):

* **one site:** each slot of `dyns` has exactly one `dynAlloc` in the
  function, counted over all its blocks;
* **a stack per point:** there is a map from each reachable block to a
  list of dynamic slots, its *dynamic stack* at entry, with the entry
  block's `[]`, such that along the block's instructions
  `dynAlloc s` pushes `s` (not already on it), a `free ss` naming
  dynamic slots pops exactly them, whose list (its dynamic entries, in
  their order) is the top segment in the stack's order from the top
  (the order matters: `Mem.freeAll` stamps each death, so `[outer,
  inner]` is not `[inner, outer]`), and a `Term.ret`'s `first` is a top
  segment in the same sense; each edge's target has the source's stack
  at the edge;
* **uses while live:** every `Expr.slot s` of a dynamic slot occurs
  where `s` is on the stack, checked against the stack before the
  instruction's own change (a `dynAlloc s n`'s size `n` against the
  stack without `s`, a terminator's operands and edges against the
  stack at the terminator);
* **`alloca` alone:** an `Inst.alloca` occurs only where the stack is
  empty (V1's refusal, seen in the IR).

With the one site and the entry's `[]`, a slot on the stack at a point
was pushed by its one `dynAlloc` on every path from the entry to it, so
that site dominates every use and every free of the slot: selection's
registers for it have one definition, dominating their uses (SSA form,
section 4.5).

The checker is a worklist from the entry block, which records each
block's stack when first reached and compares it at every other edge
into the block (joins and back edges), with the site and use checks
over all blocks (all reachable after pruning). Since the entry's stack
is `[]` and each reachable edge determines its target's stack, it
decides the predicate: PR 1 proves both directions under `Cfg.FuncOk f` (lifted to the unit with `Cfg.Ok`) for a function all of whose blocks are reachable when it has a dynamic form (`AllReach`, whenever `hasDyn` holds; a static function is decided by the fast path whatever its blocks), whether or not it came from `Cfg.prune`: the prune is one way to establish that premise (`pruneFunc_allReach`), and a hand-built all-reachable function, such as one block `ret []` with an unused `DynDecl`, is decided directly (rejected, for the missing site, where the prune would drop the declaration and accept). On a dynamic function outside that premise, a direct caller gets a rejection whenever some block is unreached
(so the equivalence with `Cfg.DynOk` is stated on that domain only; outside it a rejection enforces the checker's domain and does not mean that `Cfg.DynOk` fails: the unpruned `alloca` function below satisfies `Cfg.DynOk` and is rejected; a test calls it directly on an entry block holding a valid `Inst.alloca` then `ret`, with a second unreachable `ret` block, asserting rejection before pruning and acceptance after it, beside the static control, the same shape without the `alloca`, accepted unpruned by the fast path). Tests: the dead declaration and the retained
dead label above. It is run by `Compile.checkLinearised` (after SSA
construction too, which keeps it). That check runs after the middle
end, so a CFG-changing pass (a future branch-folding pass, once one is
scheduled; today's schedule, constant folding, keeps both edges of
`if (0)`) can leave a
VLA branch unreachable, or a `DynDecl` with no site, after the first
prune: the pipeline prunes again (with the `DynDecl` cleanup) after the
middle end and before the check, and each such pass's proof keeps
`Cfg.DynOk` up to that normalisation. Lowering an accepted unit yields
functions that pass it (PR 3's totality part), from the facts the slice's
VLA structure check establishes on the AST (section 3.1: one binding
allocation per VLA, no jump into a VLA's scope, the cleanup lists
exact and ordered, uses after the allocation), and from
`slice.vla-alloca`, which refuses an `alloca` in a VLA's scope.

What it gives the back end: a `free` of dynamic slots restores the mark
of the bottom slot it frees, and that releases exactly the slots it
names (the top segment), never an `alloca` block, none being allocated
while a dynamic slot is live.

The bridge's composition also needs the allocation discipline it has
today for static slots: `FreshAllocs'`, obtained from `Pre.slots` (a
proof premise that `Main.Compose` establishes about the middle end's
input and output)
through `freshAllocs_of_slotDisc` (`Compile/Opt/Slots.lean`,
`Main/Compose.lean`). `SlotDisc` accounts for `.alloc` and `.free`;
it gains a `dynAlloc` case (each execution makes a fresh instance, as an
`alloc` does: a loop that allocates a VLA on each trip has a new block
per trip, the previous one freed) and an `alloca` case (a fresh block
with no slot identifier), and PR 1 proves that `SlotDisc` and
`Cfg.DynOk` together give `FreshAllocs'` for the new instructions. The
middle-end passes (`Opt.runPasses`, run before `checkLinearised`) treat
`dynAlloc`, `alloca` and a `free` of dynamic slots as effects they
neither move, merge nor delete, and their proofs keep `SlotDisc` for
them.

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
* the bytes between `sp` and the static frame that are not a live
  block's extent are reserved (the back end's: the rounding padding and
  the outgoing-argument area), as the frame's non-slot bytes are today.
  The environment's share of the stack is #645 C2b-i's model (PR #914,
  merged at 2bb7921f5; names and invariants per #914), which the dynamic state
  extends by reading each activation's current `sp` in place of `base -
  frame.size`:
  - `Flat.EnvFree` (`Mx.EnvStack.windows` in `Mx`): the free stack
    `[FL.stackLo, sp)` and every pending call's argument window
    (`inWindows` over `pendSps`, each window #914's `[frameBase sp, min (sp +
    argWindow) top)` from the pending activation's `sp`, which is
    `[sp, …)` since every related frame's `sp` is 16-byte aligned, the
    bridge deriving the simplified bound from that alignment), outside the
    environment's live allocations. After a release, the bytes below
    the restored `sp` are free stack by this definition, so a host may
    announce a buffer in a released VLA reservation; `Owned` no longer
    covers the stack. The unlisted changes (`Scribble`) are over
    `EnvFree` of the heap before the listed operations and of the heap
    after them, so a live announcement is never scribbled (a host that
    announces `p + 8`, writes 7 and calls back with `ops = []` cannot
    have the byte read as 8; C17 6.2.4p2, 6.5.3.2p4).
  - `envReserved`: the suspended frames' reserved bytes outside every
    argument window, which listed environment reads and writes may not
    touch; the dynamic padding and outgoing area of a suspended dynamic
    activation are among its reserved bytes, measured from its current
    `sp`. A listed `alloc` is checked differently: `EnvOps.alloc` checks
    `Owned` and mapping, and `Owned` excludes the stack, so on the flat
    side an announcement of a padding byte just above a live VLA's
    exact extent (outside the window) passes; the C-side contract
    rejects it, the byte being in a held frame (`ActiveCall.Holds`), so
    the source takes `Step.envBad` to `.envWrong` and the refinement asks
    nothing after it. A paired direct bridge test, with a source
    environment whose image area leaves the padding byte available (as
    for the fixtures below), pins both verdicts on the dynamic padding.
  - `accReserved`: the reserved bytes of the running and the suspended
    frames (`runReserved`, with the dynamic reservation of section 4.4)
    except those of a
    pending argument window that a live environment allocation covers,
    so a compiled callback can read and write an announced buffer in a
    suspended activation's window; unannounced scratch and backend homes
    stay reserved.
  - `SnapAt` (flat and `Mx`): the return snapshot agrees at every byte
    that is neither `EnvFree` nor reserved outside an announced window
    buffer.
  - `heapDrop` at `extRet` (below `chainBase a stk`, the resuming
    chain's top) and at `callIn` (below the callee's `sp'`): the flat and
    `Mx` heaps forget the environment's stack buffers there, justified
    at the C level by `C.RetBreach`, `StackOwn` and `C.Mem.EnvMeets`
    (per #914, `HeapInv.drop`); emission relates the source heap to a
    sublist of the target's (`HeapOK`), and `envMirror_windows` replaces
    `envMirror_below`. With dynamic frames `chainBase` is unchanged (an
    activation's base, not its `sp`), so a buffer in a released
    reservation of the resuming chain is dropped at its `extRet`.
  The combined proof and fixtures, the flat bridge's (4b) and the
  dynamic emission proof's over #914's rules (6b: `HeapOK`,
  `envMirror_windows` and the return relation for a callback using an
  announced byte in a suspended dynamic frame's current window), belong
  to the later of each of 4b and 6b and #914, and their completion is a prerequisite of 7b (#914 landed
  first, so 4b extends its definitions over the dynamic `sp`). Fixtures (that PR). Each is a direct bridge
  fixture: a source environment whose image area leaves the tested
  stack bytes available, with the target snapshot pinned at the
  machine boundary, at the open library boundary with an enclosing
  `.callIn`, asserting that the announcements succeed and the actual
  snapshot byte. Under the linked theorem's `RefinesAt` premises,
  `E.imageArea` covers the whole stack of an executable link since #914, so a source using them
  rejects the first announcement before any later check (`RetBreach`,
  `EnvMeets`, `ActiveCall.Holds`); one public-theorem fixture under that
  footprint asserts this earlier image-area rejection of the `p + 8`
  announcement. A shared object's (`.lib`) footprint (#929, #645
  C2b-ii) keeps only the 16 bytes
  below `stackLo` (`Open.footprint`'s docstring), so a linked shared
  object's image area can leave `p + 8` available and the window-buffer
  cases are reachable through the linked theorem: the integrations
  below carry an acceptance fixture for a linked shared object through
  the dynamic bridge and emission (the announcement of `p + 8`, the
  write of 7, the callback's read and update), beside the executable's
  rejection fixture. The direct
  fixtures:
  - a host announcing one byte at `p + 8` in the window of a call out at
    `%rsp = p` with a live VLA, writing 7 and calling back with register
    arguments, keeping it across the callback's return (the snapshot
    holds 7);
  - the same host calling `unsigned char cb(unsigned char *q) { unsigned
    char v = *q; *q = 9; return v; }` with `q = p + 8` (result 7,
    snapshot byte 9), for a buffer announced before the callback event
    and for one announced and written by its own operations;
  - nested (in the linked shared-object case, for 4b's and 6b's
    integrations): the callback makes and returns from its own foreign
    call before reading and updating the outer window's byte, which
    survives the inner `extRet`, the update reaching the callback's
    return snapshot (C17 6.2.4p2, 6.5.3.2p4);
  - that window continued through the original foreign return, refused
    (`RetBreach`) when `p + 8` stays announced, accepted when the
    return's operations free it (the cutoff is `Abi.outWitness`'s
    `min (p + 128) top`, not `p`);
  - a buffer announced in a released VLA reservation, surviving a
    deeper callback whose base is below it, and dropped (`heapDrop`) at
    the resuming `extRet`, with the C-level outcome `RetBreach` if the
    return leaves it live in the resumed activation's reusable stack,
    and acceptance, the next allocation reusing its address, if the
    return frees it;
  - a callback-entry pair with a buffer in a released reservation that
    meets `[stackLo, B)` for the callback's base `B`: `Step.envBad` to
    `.envWrong` before parameter binding (`Mem.EnvMeets`) while it is live, and the
    callback reusing the range when the call-in's operations free it.
  Reservation is defined from the current `sp` of each activation,
  running or suspended: a release returns the bytes below the restored
  `sp` to the free stack at once, so the environment, a callback's
  frame or a later call may use them while an older dynamic block
  stays live above.

The steps:

* (flat only) `dynAlloc s n` and `alloca x n` whose size fails to
  evaluate (`Expr.feval` gives `none`, as for unsigned `1 / 0`, C17
  6.5.5p5): `.wrong`, before the size-domain and stack-fit checks
  (today's `instrWrong` covers `.op` only, so both forms get their own
  case); in `Mx` the size is a register value and the register map is
  total, so the case does not arise there; tested at the flat layer,
  apart from a zero size and an oversized one, which are tested at both
  layers (4a).
* `dynAlloc s n` and `alloca x n` (the default policy; under the flag,
  the reservation and base are S2b's shared calculation, a parameter of
  `FrameLayout`, HARDENING.md §5, S2b): with `N = round16 (vlaBytes n)` and
  `O` the function's outgoing-argument area, the existing
  `Frame.outAreaOf f` with its rule as on main (128 if `callsOut f`, the
  syntactic test `Frame.callsOut` defines: any `.callInd`, so a
  resolved internal indirect call with no arguments still gets 128;
  any direct call of an external-linkage function other than `f`
  itself, even one defined in the same unit; or any call passing more
  than six arguments of any class; a direct self-call with register
  arguments does not count; pinned: a same-unit direct call and a
  direct self-call,
  and, once P2b2 has landed, a protected static function's synthetic
  failure call; else 0), kept in either merge order; P4 extends the
  failure-call case to protected dynamic frames (section 5.1), now
  also projected into the flat layout as
  `FrameLayout.outArea`, so that the flat layout, `Mx` and emission
  read this one value, the new `sp` is `sp - N - O` and the block's extent starts at `sp - N`
  (above the new `[sp, sp + O)`); for `dynAlloc` the old `sp` is `s`'s
  mark. The step also binds the address its later instructions use:
  for `dynAlloc s n`, `Expr.slot s` resolves to the current live
  extent's base `sp - N` (`FAct.slotAddr`, which today looks up only
  static frame offsets, dispatches on the slot's declaration: a dynamic
  slot resolves only through its live instance and never through
  `slotOff`, which `FrameLayout.WF` constrains only on static slots and
  which may hold extra entries; tested on a hand-built layout with
  `slotOff s = some 16` for a dynamic `s`, read after `free [s]`,
  undefined rather than `base - 16`), and
  a release (the `free` of `s`, and `dynExit`) removes that binding with
  the extent, so a later instance of the same site rebinds it; for
  `alloca x n`, the flat temporary `x` is set to the block's base.
  Tests (4a): `int a[n]; a[0] = 7; return a[0];` reads 7; a store and a
  load through an `alloca` result; a second instance of one VLA site
  after its release reads and writes its own extent (C17 6.2.4p7). The step has an explicit size domain: where `16 + vlaBytes n >
  addrBound` (2^47; `Block.Fits` asks `align + size ≤ addrBound`, and
  the alignment is 16) no block of that size can be placed, so the
  source is undefined (`allocaUB`, `vlaAllocUB`), and
  the flat and `Mx` steps are undefined there too (otherwise
  `alloca(UINT64_MAX)`, whose emitted 64-bit rounding gives zero, would
  have to fault). Within the domain `N + O` is below 2^64 and the
  comparison is over `Nat`: if `sp < FL.stackLo + N + O` the step is the
  stack fault (`fault`), as a call's frame that does not fit is today.
  A call out after an allocation ending at `stackLo` still produces its
  event in the flat and `Mx` rules (they have no headroom check); the
  machine's push faults first, which is emission's target-only branch
  (section 5.3), so bridge fixtures assert the event and emission
  fixtures the fault.
  Tests on a small model stack: `UINT64_MAX`; `addrBound - 16`, in
  the domain (a stack fault on a small stack); `addrBound - 15`,
  undefined; and the rounding and outgoing-area boundaries.
* `free ss` with dynamic slots: `sp` becomes the mark of the bottom slot
  of the popped segment (section 4.3); their extents end; and the
  reclaimed bytes `[p, q)`, from the old `sp` to the restored mark, get
  a mapping-preserving `FrameMem` effect, as the return does today
  (`Proof/Emit/SimRet.lean`), so that emission chooses the machine's
  bytes there: while reserved, a byte of the outgoing area may differ
  between the machine and `Mx` (a compiled call's seventh INTEGER
  argument is stored in the machine's outgoing area while the abstract
  call carries it as a value; an environment write in a pending
  window is mirrored, per #914's `envMirror_windows`), and once
  released `MemAgree` asks equality; a test pins that divergent byte
  immediately before and after a release, with the restored window as
  a control. The
  restored window and the surviving extents are outside the effect.
  `Mx.release` has the same effect. A regression checks the relation
  immediately after a release, before any environment step.
* `Term.ret` and a return into a caller: the caller's `sp` is the one
  it had at the call, restored with its marks and extents (a suspended
  activation keeps them).
* A call's frame base is computed from the caller's current `sp`. For a
  call out with caller stack pointer `p = sp`, two bounds matter, and
  the proof keeps them apart. The scribble bound: the return slot `[p -
  8, p)`, written by the call itself (if `p - 8` is in the guard the
  call faults before any call-out event), and the argument window `[p,
  min (p + 128) top)` (`Open.envBound`, `Open.argWindow`), which the
  environment may change unlisted while the call is pending. The window
  lies inside the outgoing-argument area (`O = 128`, since the function
  calls out), so it is disjoint from every live block's extent and from
  every mark's home. The geometric bound: a callback the environment
  enters has its frame base `B ≤ p` (`Open.bound`), so its frames lie
  below `p` and its return slot is at most `[p - 8, p)`, the pending
  call's own return slot, which the caller no longer reads; it never
  reaches the window, a live block or a home. The proof states both for
  every suspended activation too. The geometric bound covers the
  callback's frame reservation and return slot only: its incoming
  stack arguments follow the ABI relation (the `j`-th stack argument's
  slot is `[B + 8j, B + 8j + 8)`, of which the ABI relation and the
  prologue read the argument's width, one byte for a `char`; the first slot is `[p, p + 8)`
  only at the boundary `B = p`; `Abi.ArgsInAt` reads below
  `Open.bound = p`, so the proof shows, per slot, that the value bytes of every
  passed stack argument end by `p`, `B + 8j + width(j) ≤ p` for the
  `j`-th, which with slot padding is not a sum of widths; sketch: PR 4b fixes
  the exact fixture, stack-passed `char` arguments whose widths fit
  below `p` while a later slot starts at `p`), and an
  explicit pointer argument may let it read a live VLA. Fixtures (PR
  4b): a callback entered at `B = p` with register arguments only, a
  negative control at `B = p` with a seventh INTEGER argument (which
  matches the machine event as `.unread` but which `Cfg.Flat.ofAbiList`
  cannot bind, so the abstract outcome is `EnvWrong` before the
  callback body runs, asserted), and a deeper entry with distinct
  words at `B` and `p`, asserting the actual seventh argument (sketch:
  PR 4b fixes the exact fixtures).
* `FrameLayout.WF` (`Bridge/Layout.lean`) gains the outgoing area.
  The flat layout sees a `Cfg.Func` and its size and slot offsets only,
  not the selected `Mx` function, its homes or emission's policy, and
  `Frame.lean` imports `Bridge.Layout`, so the requirement is defined
  below both clients: a shared function of the function's call facts
  (calls out, stack arguments, read from the `Cfg` function by the same
  rule as `Frame.callsOut`) and an explicit protection policy, which
  `Frame.outAreaOf` is then restated through, with selection proving
  that the selected function's call facts equal the `Cfg` function's.
  `FrameLayout.WF` asks, of the layout's `outArea` field `O`: at
  the static floor `base - frame.size` the area `[base - frame.size,
  base - frame.size + O)` lies inside the frame, below the header (the
  return word, and in a dynamic frame the saved `%rbp`, and in a
  protected one the canary: `base - frame.size + O ≤ base - h` for the
  header size `h`, 8, 16 or 24), and is disjoint from every static
  slot; the slot bound uses the same effective header size (today's
  `d.size + 8 ≤ off` becomes `d.size + h ≤ off`, so no static slot can
  occupy a dynamic frame's saved-`%rbp` word or the canary; sketch:
  PR 4a fixes the exact fixture, a slot on the saved-`%rbp` word
  rejected and one immediately below the header accepted); disjointness from every code-generator home (spills, saves,
  edge buffers) is the concrete frame theorem's, emission's side, where
  the emitted layout's outgoing area is its bottom part below the edge
  buffers (the bound the current proof uses,
  `Proof/Emit/ArgWindow.lean`); and it states the capacity the calls
  need, and fixes `O` itself: `O` is exactly the shared function's
  value for the function's call facts and effective protection policy,
  0 or 128 (so a multiple of 16), for leaves too, as a premise of the
  flat layout, the flat and emitted `O` proved equal at selection and in
  the composition. The handoffs: 4a defines the shared function and the
  field, with `FrameLayout.WF` asking only `O ∈ {0, 128}`, `O = 128`
  for a function that calls out, and the containment above; 5
  strengthens that clause to `O = outAreaFor f.callsOut` (the
  `TODO(PR 5)` at `FrameLayout.WF.outSize`); 4b uses it in the bridge; 5 proves the call facts' and `O`'s
  equality across selection; P4 supplies the protected policy. The
  policy is the one emission applies: today `outAreaOf` reads only the
  `Mx` function, and the synthetic failure call is added at emission,
  so a dynamic leaf with a VLA and a return has `O = 0` unprotected and,
  from P4, `O = 128` under `-fstack-protector-all`; the flat layout,
  `FrameLayout.WF` and the selected `Mx` layout are computed with the
  same policy (until P4 a dynamic function is unprotected under every
  mode, so its policy is off), and P4 pins that leaf in both modes,
  asserting the flat decrement equal to the emitted one in each. The
  value is proved to agree with the selected `Mx` layout (a leaf with
  `O = 1` would put a second `alloca(1)`'s base at `T - 33`, breaking
  the 16-byte alignment; negative layout test: `O = 1`; positive: two
  allocations in a leaf, both bases 16-aligned): `O = 128` when the function calls out (the window) or passes
  stack arguments (their slots, within the arity bound that `Bounds`
  imposes on named parameters, with the variadic count supplied by
  `Slice.checkVaArgs` and `Typed.callArity` at source level and checked
  by emission's `callArgsOk` (C17 6.5.2.2p7: `extern void g(int, ...)`
  has one named parameter), which the proof names as premises wherever
  it uses call capacity; sketch: PR 4a fixes the exact fixture at the
  arity boundary where the stack arguments exceed the area), since with `O = 0` a one-byte VLA's
  base would be the new `sp` and the environment's unlisted `[sp, sp +
  128)` could change it. The emitted layout discharges this. Negative
  layout tests: `size = O = 128` with the return word inside the area,
  and `O = 0` in a function that calls out; today a 16-byte frame may have a static slot at its bottom,
  which after a release would meet the window. Selection's layout and
  emission's agree on it (both use the shared calculation of the call
  facts and protection policy, `Frame.outAreaOf` restated through it,
  and selection proves the two functions' call facts equal), and the
  property is carried through suspension and release (a release
  restores exactly the static floor, for the first allocation's mark,
  or the exact stack pointer of an earlier dynamic reservation, below
  that floor, with that reservation's own outgoing area).

The bridge (`Bridge/*`) has three cases for an allocation:

* **the flat allocation fits** (`sp - N - O ≥ FL.stackLo` under the
  default policy, `N` the rounded request; under the protected policy
  the decrement is S2b's whole-page reservation in place of `N + O`): its extent
  is fresh stack, disjoint from every live block's and from every
  environment footprint, among related states after permitted
  environment operations (per #914 the environment may announce and
  write a buffer in released stack, pass it to a callback whose base
  lies below it and free it before returning, all validly; the proof
  shows the new reservation disjoint from every live source
  announcement from `StackOwn` and `ActiveCall.Holds` in the running
  state, since the call-in check, `C.Mem.EnvMeets`, excludes surviving
  announcements below the callback's base and the foreign-return check,
  `C.RetBreach`, those below the outgoing witness; emission keeps
  `HeapOK`'s distinction between the abstract heap and the target's,
  whose forgotten records may still overlap; C17 6.2.4p2), so the revealed placement extends to one that `Mem.Consistent` admits, which is the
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
callback can see are those of the exact extent, not of the rounded
reservation (C17 6.5.6p8, 6.7.3p6). At a return to the environment the
order is the C semantics' (`Step.retOut`): the value is converted to
its ABI value while the activation's blocks are alive, then they die,
then the sharing closure and the snapshot are taken (a dead block is
absent from the sharing mask and the restricted history, though the
raw snapshot may hold bytes at its address), over the blocks
still live at that point (the suspended activations' dynamic blocks,
not the returning activation's, C17 6.2.4p2, p7). `alloca(0)` and
a VLA of zero bytes get a one-byte block and, under the default
policy, a 16-byte object reservation (a stack decrement of `16 + O`;
under `-fstack-clash-protection` a whole page, V11), so
their bases differ from every other live dynamic block's; as for any
block, a zero-sized static object or a one-past address may still
coincide with such a base (`alloca_zero_unique`'s docstring).

### 4.5 `Mx`

* `Instr.dynAlloc (dst mark size : VReg)`: reads `size`, then sets
  `mark` to `%rsp` and runs the flat step above, then `dst` to the
  block's address. Its semantics reads `size` before writing either
  destination, so a register shared by `size` and a destination (which
  `Mach.Regalloc.instrPairs` (at `Mx.lang`) allows when `size` dies there) is correct by
  the semantics, and emission must preserve that (section 5.3).
* `Instr.alloca (dst size : VReg)`: the same with no mark.
* `Instr.release (mark : VReg)`: `Mx`'s activation keeps the dynamic
  stack of section 4.4 (each live dynamic entry's mark and extent, an
  `alloca` entry with no mark). Validity is numeric: `release r` is
  defined when `r`'s value equals the mark of a live VLA entry and
  every entry above that one is a VLA entry. Then `%rsp` becomes that
  mark and that entry and every entry above it end. Marks strictly
  decrease up the stack (each allocation reserves at least 16 bytes),
  so the value names one live entry. A release that would cross a live
  `alloca` entry, or whose value is no live mark, is undefined in `Mx`,
  so the `alloca` lifetime rule holds of every defined `Mx` execution,
  hand-built ones included (a negative witness: hand-built `dynAlloc`,
  `alloca`, `release` of the VLA's mark is undefined). A stale register
  whose value equals a newer live mark (allocate, release, allocate
  again from the same `%rsp`) releases that newer entry: defined, and
  tested as such. Selection proves its releases name the intended
  instance: the mark register is defined at the slot's one site, which
  dominates the `free`, and the slot is live there, so its value is
  the live instance's mark (from `Cfg.DynOk`); renaming and SSA
  destruction preserve register values, so they keep it.
* Selection: `Cfg.dynAlloc s n` defines two virtual registers for `s`,
  its address and its mark, each with one static definition (`DynOk`'s
  one site, dominating every use: SSA form holds), and every
  `Expr.slot s` of a dynamic slot becomes the address register; `free ss`
  with dynamic slots becomes `release` of the bottom slot's mark. The
  rules and the coverage check (SSA.md, *Rules*) gain these cases and
  `ptrAddDyn`/`ptrDiffDyn`.
* `Mx.Func.dynamic f`: `f` contains a `dynAlloc` or an `alloca`; it
  selects the frame pointer (V4). A body with a `release` and neither
  (which can never name a live mark) is refused by `emit` and
  `emitDyn` (`internal`), so every emitted restore is in a dynamic
  function and the premise of section 7 (no `Mx.Func.dynamic`
  function) excludes every emitted restore. `Mx.Func.dynamic` stays the
  one allocation predicate (frame selection reads it); the refusal is a
  separate condition of emission's checks, in `unitChecks`: every
  function containing a `release` contains a `dynAlloc` or an
  `alloca`, so `Emit.total'`'s premises exclude the
  release-only function and its statement stays true; selection
  discharges the check (it emits a `release` only for a `dynFree` or
  `dynExit` of a slot it allocated), which the composition uses in 6b
  for `emitDyn` and in 7b for the public `emit` path. The negative
  fixture (a single block putting zero in a register, releasing it and
  returning, with `spillAll`) asserts both the refusal and that the
  `unitChecks` premise is the one that fails.
* `Live`, `Regalloc` and `Destruct` treat the new instructions by their
  registers (`Instr.vregs`), with no other change.

## 5. Emission

### 5.1 Frames

A static function's layout, emission rules and output are unchanged:
pruning applies only to dynamic functions (section 4.3), so in `void
f(void) { return; dead: side(); }` the retained dead block's external
call still makes `callsOut` reserve 128 bytes. In a dynamic function a
pruned call no longer counts for `callsOut` (its import witness is a
separate stub, section 4.3), which 6a's fixtures pin. A
dynamic function (`Mx.Func.dynamic`) takes the companion's anchor
(`FrameInvD`): its prologue starts with `push %rbp; mov %rsp, %rbp`, so
`%rbp` is the entry `%rsp` minus 8, `B - 16`, and the saved `%rbp` is
the word `[B - 16, B - 8)`. A dynamic function's frame layout
(`layoutSlots` and the rest of `Frame.lean`'s layout) therefore starts
below both the return word and the saved `%rbp`: its initial layout
cursor is 16, not 8 (`layoutSlots` adds a slot's size and rounds
before assigning its offset), so no slot overlaps the saved `%rbp`; `grow` allocates the
rest of the frame below `B - 16`, probed as today; the `FlatLayout`
offsets and the `%rbp` displacements (`%rbp + 16 - off`) derive from
the same layout; incoming stack parameters are at `%rbp + 16 + 8 j`.
This is the unprotected dynamic layout. P2a's canary slot is the same
word `[B - 16, B - 8)` (`Frame.slotStart true = 16`), so the two cannot
be combined as they stand; until P4 a dynamic function is emitted
unprotected under every mode (section 7), so no frame has both. P4
defines the protected dynamic layout: the saved `%rbp` at `[B - 16, B -
8)` as here and the canary below it at `[B - 24, B - 16)`, above every
slot (initial layout cursor 24), with those offsets carried through the layout,
the CFI, the protector invariant, the failure call's outgoing area and
the epilogue's restoration, and tests of both the canary check and the
recovery of the caller's `%rbp`. The failure call is a call out made
from inside the intact dynamic frame, possibly while a VLA is live, so
P4's layout computes the outgoing area from one shared function that
counts the synthetic failure call (`O = 128` for a protected function
even when its body calls nothing), at the static floor and at every
dynamic allocation; a protected dynamic leaf is tested at the failure
edge.

In the body every slot, spill, save and edge-buffer access is
`%rbp`-relative, through emission's general lowering of large offsets
(no 32-bit limit is added: a frame with `char big[1UL << 31]` and a VLA
compiles); the outgoing-argument area stays `%rsp`-relative. Under the default
policy, each epilogue reloads the saves from `%rbp`-relative addresses,
then `mov %rbp, %rsp; pop %rbp; ret`; under `-fstack-clash-protection`
the epilogue's dynamic part is S2b's page-step restoration
(HARDENING.md §5, S2b; exact sequence and CFI rows in #941).

The CFI rows of a dynamic frame under the default policy: at entry CFA `%rsp + 8`; after `push
%rbp`, `.cfi_def_cfa_offset 16` and `.cfi_offset %rbp, -16`; after `mov
%rsp, %rbp`, `.cfi_def_cfa_register %rbp` (CFA `%rbp + 16`), which
stays through `grow`, the saves (each `.cfi_offset` at its CFA offset)
and every dynamic allocation and release; in each epilogue, after `mov
%rbp, %rsp`, `.cfi_def_cfa %rsp, 16`; after `pop %rbp`,
`.cfi_def_cfa_offset 8` and `.cfi_restore %rbp`; and, as in the static
epilogue, a `.cfi_restore` for each other callee-saved register right
after its reload, so no row recovers `%r12` from a frame slot the
epilogue has passed. Each epilogue is bracketed by
`.cfi_remember_state`/`.cfi_restore_state`, as today's are, so code
after an earlier epilogue in address order has the body's rows back. A
static slot's alignment is at most 16, so no realignment is needed.

The emitter's totality check `Proof.Emit.CfiOk` (in `VerifiedCC/Proof/Emit/TotalOk.lean`) is `False` today
on `.cfi_def_cfa_register` and `.cfi_def_cfa`; 6a extends it to those
rows, with their operand ranges and the remember/restore nesting
proved, and 7b carries the extension into `Emit.total`. Those
totality facts are all 6a proves of the CFI: `Object.Models` erases CFI
directives, so the machine-refines-`Mx` theorem says nothing about
unwinding. The rows' unwind behaviour (the CFA rule at each point and
each saved register's recovery offset, `%r12` included) is checked by
6a's row-inspection tests, not proved.

CFI is emitted under today's eligibility check (`cfiFitsN`, Emit.lean:
the frame size strictly below 2^31 and `15 * len < 2^31` for the
function's code length, a conservative estimate of the FDE's range): a
stable `%rbp + 16` CFA keeps the CFA rule small but not the save
offsets, which the frame-size bound covers, so a dynamic function gets
CFI exactly when those two checks hold, as a static one does; otherwise it gets none, as a large static
frame does today. Tests: the `char big[1UL << 31]` frame with a VLA
compiles, with the intended CFI outcome; a multi-return function that
saves `%r12`, whose rows are inspected at each epilogue's PCs.

### 5.2 The allocatable set (ruling ④)

`Alloc.allocatable` stays the list of six. A new
`allocatableFor (f : Mx.Func) : List Reg64` is `allocatable` without
`%rbp` when `f.dynamic`, else `allocatable`. `Assignment.Valid a f`'s
`regs` field becomes `a.loc v = .reg r → r ∈ allocatableFor f`; `place`
colours into `allocatableFor f` (the heaviest `|allocatableFor f|`
ranks to registers, the rest to spill slots). `place_valid`'s statement
is unchanged in form, `(place f).Valid f`, for every `f`; its proof
follows `allocatableFor f` instead of the constant list (its `Nodup`
fact holds for both lists). `spillAll_valid` is unchanged. Both sides of ruling ④ are pinned by
a mixed unit with six simultaneously live values in a static and in a
dynamic function: the static function uses all six callee-saved
homes, `%rbp` among them, and the dynamic function keeps `%rbp` for
its anchor. S1a's
`RegsOk` is unchanged: it excludes only `%rsp` from a home, over every
function, and stays the premise of the static stack theorems (requiring
`allocatableFor` there would drop static assignments the shape theorem
covers today). The `%rbp` exclusion lives in `Assignment.Valid` and is
used by the dynamic frame proof. At the theorem boundary
`emit_stackProbed` takes `RegsOk` for the assignment it is given, while
`compileObj_stackProbed` obtains it from `place`, so its caller supplies
no assignment premise; 7b's premise changes keep those two signatures. The save and restore of callee-saved
registers read `allocatableFor f`; a dynamic function saves `%rbp`
always, as the frame pointer.

### 5.3 The sequences

* **Allocation** (`dynAlloc`, `alloca`; the default policy: under
  `-fstack-clash-protection` S2b's page-step sequence and shared
  calculation replace it, HARDENING.md §5, S2b): the size is copied into
  `%rdx`, the sequence's counter. The register contract is stated
  against the clobbers of every fragment the sequence emits: no home is
  `%rdx` (homes are `allocatableFor f`'s callee-saved registers or
  frame slots); the large-displacement store helper writes `%r11`
  (`storeScratch`); the exit test is the sequence's own fragment, `cmp
  $4096, %rdx` on the counter directly, then the target loads
  `leaLabel %r11`, `leaLabel %r10`, the `cmov` and `jmp *%r11` (the
  shape of `SCtx.term`'s `.br` without its operand loads, which write
  `%rcx` and `%rax`, so a counter there would be lost at the exit
  test), so between the copy and the last `sub` only the counter
  arithmetic listed below writes `%rdx`; the mark and the result are formed in `%rax` (`mov %rsp,
  %rax`; `lea O(%rsp), %rax`, `lea` needing a register destination)
  and stored with `stV`, whose large-displacement path writes only
  `%r11` (`R ≠ r11`), so a spilled destination beyond the displacement
  limit cannot overwrite the address with the displacement: emission
  captures the size before writing either destination, and preserves
  the size's home when the size stays live (`unsigned long n = 0;
  use(__builtin_alloca(n)); return n;` returns 0); when a dying size
  shares the mark's or the result's home, that home is written after
  the copy; the scratch is raised to 1 if zero, rounded up to 16 and has `O`
  added; for `dynAlloc` the mark is then written (`mov %rsp` into its
  home); then (a loop whose exit test and back edge use the emitter's
  own label and branch encoding, which `instrSize` and `layoutBranch`
  size, not the companion's relative `jb`/`jmp`, which lvcc's object
  model sizes as zero and `dirPlaceable` rejects; a multi-page
  reservation is tested through `emitDyn`'s object checks, comparing
  the assembled instruction boundaries) while more than 4096 bytes
  remain, `sub $4096, %rsp`
  and the probe `cmp byte [rsp], 0`, then the remaining count in the
  scratch decremented by 4096 (sketch: PR 6a fixes the exact fixture: a reservation of whole
  pages plus a tail, completion checked through `%rsp` and the final
  probe); the loop's
  labels are fresh per allocation site (indexed by the instruction's
  position in its block, since today's emitter emits the body by
  `flatMap c.instr` with no index; two allocation sites in one `Mx`
  block are pinned through the object check, with a multi-page
  exact-fit control, and a fixture that repeats one position across
  two blocks and across two functions of one section, inspecting the
  resolved branch destinations); then `sub` of the rest and the
  probe again, also when the rest is a whole page; then the result `lea
  O(%rsp)` into `dst`'s home. Reading the size into the scratch first
  makes a register shared by the size and the mark or the result
  harmless.
* **Why every step is probed.** Each step moves `%rsp` by at most 4096
  bytes and is followed by an access at the new `%rsp`. The sequence's
  proof does not rest on `StackFrontierStatement`'s premises (which do
  not ask that the whole stack be mapped: a hole above `stackLo` would
  fault at an earlier probe) but on the emission simulation's
  invariant: the stack mapped and writable from `stackLo` to the
  current `%rsp`'s frame (the loader's writable-span fact, which the
  push-fault witness also uses), the guard `[guardLo, stackLo)`
  unmapped and at least `Open.guardMin`, 4096, bytes wide, and the
  allocation's initial `%rsp` in `[stackLo, top]`. Under it, if the reservation
  crosses `stackLo` some probe reads an unmapped byte of the guard, by
  a stack access, before `%rsp` leaves it: the witnessed fault the flat
  step's `fault` stands for. The width alone is not enough (a mapped
  page there would let the probe succeed); the bridge re-establishes
  the mapping premises after each foreign return and call in, as it
  does for the prologue's `grow` today. An unprobed last step could move `%rsp` into the guard
  without a fault (the companion's sequence does, for a final partial
  page), and the program could then release or return normally where
  the flat semantics has faulted.
* **Why there is no wrapping test.** The scratch arithmetic wraps only
  for a request above `2 ^ 64 - 16 - O`, outside the flat and `Mx`
  steps' size domain (section 4.4: those steps are undefined where
  `vlaBytes n > addrBound - 16`, where no block can be placed). Any other request is
  walked down page by page, and one whose reservation crosses `stackLo`,
  however large against the current `%rsp`, faults in the guard before
  `%rsp` could wrap (the guard lies between `%rsp` and address 0; one
  that fits, a leaf's `alloca(1)` with 16 bytes of stack left, completes
  its last probe at `stackLo`), so there is no trap path (`ud2` is a
  `.trap`, not the guard fault the refinement permits).
* **Release**: the mark is loaded from its home into a non-stack
  scratch register and then moved into `%rsp`, which is written once,
  with the loaded mark (a home beyond the signed 32-bit displacement
  limit has no direct `mov` into `%rsp`, and the large-load helper with
  `%rsp` as destination would overwrite it with the displacement and
  use it as an index); this load-then-restore path, with one `%rsp`
  write (and the displacement's materialisation for a large home), is
  the default sequence's; under `-fstack-clash-protection` S2b replaces releases by
  page steps (HARDENING.md §5, S2b). Tests, on
  hand-built `Mx` (a C program can read a separate copy of its size):
  a mark and a result spilled beyond the displacement limit with the
  size live afterwards, asserting the result address in its assigned
  home, the saved mark, and the size's value, and then through the
  release, asserting the restored `%rsp` and the preserved live homes; separately, a dying size
  sharing a register with the mark and with the result; and an
  allocation that fits exactly, followed by a direct and an indirect
  call out whose push faults, asserting no call-out event on the
  machine path. The flat and `Mx` call-outs keep no headroom check: as
  today, that fault is the emission proof's target-only push-fault
  branch over the matched prefix.
* **Epilogue**: as in 5.1 (the default policy's; the protected one
  is S2b's).

The allocation loop's `sub` of a register, the release and the
epilogue's `mov %rbp, %rsp` are not `StackProbed` forms (HARDENING.md
§3), which is why S2a keeps them behind an entry point `emit` does not
call, and why 7b adds the no-dynamic-allocation premise to
`emit_stackProbed`, `compileObj_stackProbed` and
`StackFrontierStatement` (section 7).

## 6. Proof obligations, by pass

* **Lowering** (PRs 2 and 3, and 7c-2 for `alloca` against 7c-1's rules; `Proof/Lower`): the simulation for each
  storage-free node (`ptrAddDyn`, `ptrDiffDyn` and the updates in
  their C order, section 4.1, including zero and high-bit strides), for
  `vlaBound` and the expression setter `vlaBoundExpr` (each lowered through `Instr.init`, the initialisation of the converted positive value, matching the `Mem.Initialise` of `Step.vlaBoundV` and `Red.vlaBoundL`, not through `Instr.store`, which asks writability and would not step on a hand-built `const size_t` hidden bound object, C17 6.7.9, 6.7.3p6; a
  non-positive value is undefined in C, 6.7.6.2p5, and a positive one
  above `SIZE_MAX` is the model's own `vlaBoundUB` case, which the
  intake's `__int128` refusal keeps out, section 3.4),
  and for the dynamic forms of section 4.1 against `vlaAllocV`,
  `vlaFreeS`, `vlaExitS` and `alloca`, the memories equal, frees in
  C's order; the return prelude under the pending `vlaExit`; totality
  on the admitted units, including `Cfg.DynOk` of their lowering (from
  the slice's VLA structure check) and `VlaSizeKnown` of every admitted
  `vlaAlloc`. Until 7b the intake refuses these programs, so the proofs
  are stated for `Lower.unit` (the lowering after `sourceCheck`) under
  the existing intake facts the current `unit_ok` theorem carries (for
  example, that no definition has a volatile part `Lower.unit` rejects:
  `Typed` and `Scoped` alone admit an unreferenced `volatile int g;`)
  and the `Typed` and `Scoped` facts that pre-7b-4 defines for the VLA
  statements (a prerequisite of PRs 2 and 3); the same premises hold
  for 7c-2; 7b (7c for `alloca`) discharges them from the widened
  intake. The tests call `Lower.unit` on frontend-produced
  ASTs directly, with a successful lowering of each new form.
* **Linearisation and SSA** (PR 1): the new instructions, `dynExit`'s
  frees, `Term.ret`'s `first`; `Cfg.prune`; `Cfg.DynOk` kept by SSA
  construction; `SlotDisc` and `FreshAllocs'` for the new instructions
  through the middle end (section 4.3). Tests: two zero-byte allocations live at once with
  distinct bases; a block's exact extent and writability (a `const`
  VLA); a return in the scope of two VLAs, a static local and earlier
  `alloca` blocks that reads a live element and then checks the death
  order of all of them.
* **Bridge** (PRs 4a and 4b): `Bridge.Correct` and its slot simulation
  take `Cfg.DynOk` (its one-site, stack-per-point and `alloca`-alone
  clauses) as a premise, as selection does from PR 5, discharged in the
  composition by `checkLinearised`'s soundness lemma: without it a
  well-formed block function could allocate VLA slot `s`, then an
  `alloca` block, write 7 into it, free `s` and read the byte (the
  block rules keep the `alloca` live, the flat restore to `s`'s mark
  reclaims it), or free an outer VLA while an inner one holds a value,
  which `FreshAllocs'` does not exclude; tests: both hand-built
  sequences rejected by the checker, and the bridge statement's
  premise list checked to include it; section 4.4's three cases; the size
  domain; `FrameLayout.WF`'s outgoing area; the scribble and geometric
  bounds kept apart; the extents, the padding and the marks; the release and the returns restore the
  flat stack exactly; environment interleavings (a call out from a
  dynamic frame whose window the environment writes; a callback in
  while a dynamic block is live, reading it through a pointer).
* **Selection** (PR 5): the readiness check `x64.ready`
  (`ShapeExtra.check`), which `checkLinearised` runs, today asks every
  referenced slot to be in `f.slots` (`ShapeExtra.slotRefs`), which
  refuses `int f(int n) { int a[n]; a[0] = 7; return a[0]; }` (`a` is in
  `dyns`); PR 5 extends `ShapeExtra` and its checker to accept a
  reference to a declared dynamic slot (parameter slots keep the
  static-only check), with the check's decision theorem, and proves
  that selection turns every dynamic operand into its address register,
  so the `Mx` function's static `slotRefs` still holds; in PR 5 a
  hand-built `Cfg` unit of that shape passes `checkLinearised` and
  reaches the interim emitter refusal (the source fixture cannot: until
  7b `compileObj` stops at `slice.vla` in `sourceCheck`, before
  lowering), and 7b runs the source fixture through `compileObj` to an
  object; `Mx` refines the flat semantics for the new
  forms; the rules' soundness and coverage; `place_valid` with
  `allocatableFor`.
* **Emission** (S2a, PRs 6a and 6b): the machine refines `Mx` for
  dynamic frames, stated over the private entry 6a introduces
  (`Emit.emitDyn`, which `emit` does not call until 7b): the prologue's anchor, the `%rbp`-relative accesses
  with large offsets, the size arithmetic (zero, rounding, `O`), exact
  page boundaries (an allocation ending exactly at `stackLo`, a last
  step into the guard, a whole-page prefix followed by such a step),
  the probes reaching the witnessed guard fault whenever the
  reservation crosses `stackLo` within the size domain (`16 + vlaBytes
  n ≤ addrBound`; outside it the step is undefined, section 4.4, and a
  hand-built `Mx.alloca(UINT64_MAX)` in a leaf with `O = 0` is not
  required to fault), with the exact-fit and overflowing-request
  fixtures kept separate, the release and the epilogue, the
  CFI's operand ranges and nesting (its unwind behaviour is tested,
  section 5.1), and the two lifetime rules (a VLA's release frees exactly its
  segment; an `alloca` block lives to the return), the second from
  `Mx`'s own rule that a release crossing a live `alloca` entry is
  undefined (section 4.5), so it holds for hand-built units too. 7b's
  composition step is the one that makes `emit` call `emitDyn` and
  carries `Emit.correct` over it.

## 7. Hardening

HARDENING.md's S2a is PRs 6a and 6b here. S1a's raw lemmas
(`emitFunc_probed`, `emitUnit_stackProbed`, over the raw builders with
`RegsOk` alone) would be falsified by a raw builder that emits a dynamic
sequence (an `alloca` leaf with `spillAll`, through its dynamic
epilogue), even while public `emit` refuses the unit; so 6a keeps the
static raw builders those lemmas state, and `emitDyn` uses its own
dynamic builders (or, if 6a extends the shared builders, it adds the
no-dynamic premise to those lemmas in the same PR, with a hand-built
regression at the raw boundary). The admission PR it names is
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
  (7c-1 retargeted its `alloca` case to #365's node, with `IsAlloca`);
* leaves CET to the PR that first enables each combined mode (HARDENING.md
  §5, C): under SHSTK the release's `mov` of a register into `%rsp` is
  what the pinned checker rejects as stack switching, and an indexed
  `%rbp` store (a large spilled mark) is treated as possibly hitting
  the return word; and the final `sub %rdx, %rsp` loses the checker's
  lower bound on stack depth unless it knows a bound on `%rdx`, which
  the pinned checker learns only from a conditional jump while section
  5.3's exit test is `cmp` then `lea`/`cmov` and an indirect jump, so
  the next `lea O(%rsp), %rax` or a following call's push can fail the
  check: that PR gives the checker the counter bound (or changes the
  exit test's shape) and pins a fitting allocation whose result is used
  and which then makes a call; under IBT the probe loop's branch targets need
  landing pads if they are indirect. S2b's protected loops' branch form is
  #941's choice; their combined CET proof and fixture go to the later of
  S2b and the applicable CET work. Whichever of 7b and that C-series
  PR lands second pins a release with a register mark, one with a large
  spilled mark, and the loop's destinations, at the first affected
  theorem or check, not the driver mode: C1a's `emit_ibtOk`, C1b's
  extension of `Emit.total` to the CET checks, C2a's SHSTK proof (their
  driver admissions, C1c and C2b, come later and keep the end-to-end
  mode tests); neither waits for the
  other when the features are enabled independently;
* keeps P4's rule for the protector (HARDENING.md §5, P4). P3 owns the
  protector's gate in both merge orders: it introduces the options,
  wires the driver gate over 7a's predicate (so P3 needs 7a) and tests
  it on the ordinary and frozen paths. If 7b lands first, the options
  are still refused and there is nothing to gate; if P3 lands first,
  7b keeps its gate unchanged. For `alloca`, the interim refusal under a
  protector option and its unprotected control go to the later of P3
  and 7c, if P4 is pending then, and the protected acceptance and
  replay to the later of P4 and 7c (HARDENING.md §5, P3, and its
  prerequisites table). A dynamic leaf compiled with both
  `-fstack-protector-all` and `-fstack-clash-protection` (the saved
  `%rbp`, the canary and the failure call's outgoing area under the
  page reservation policy, and replay keeping both settings) goes to
  the later of P4 and S2b. Until P4, `compileObj` under a protection mode emits a dynamic
  function unprotected, its canary invariant claimed for protected
  functions only.

S2b needs S1b2, S2a and 7b. Its guarantee is a machine-only property
(Kim, ledger 173 E: a; coordinator ruling, 20 Dec): every executed
downward `%rsp` adjustment is at most 4096 bytes and is followed by a
touch of the new `%rsp`, and every restore moves `%rsp` upward or
leaves it unchanged, never downward, with no source qualifier. A restore from a saved mark or
anchor (this note's releases and dynamic epilogues) cannot be proved
upward once memory may be corrupted, so 7a's refusal stays for every
unit with a dynamic allocation compiled with `-fstack-clash-protection`
until S2b is proved (HARDENING.md §5, S2b, a sketch; the exact
protected sequences are #941's). Clause 3 is "never downward", an
upward overshoot from a corrupted mark being outside the claim; the
scope is every step of a covered section (a unit compiled with the
flag or without a dynamic allocation) from a state whose `%rsp` is
below `2 ^ 62`: under the flag each reservation is rounded up to
whole pages and made by `sub $4096` steps, each followed by a probe,
and each release by `add $4096` steps; the cost, page-granular
reservations under the flag only, is measured on the VLA corpus once
7b runs. S2b covers every dynamic `Mx`
form, the `alloca` allocation and the dynamic epilogue of a function
with no VLA included, so it does not wait for 7c. P4 needs P3 and 7b, with the same coverage. The mixed
VLA/`alloca` case HARDENING.md describes stays a witness of the source
semantics (`alloca_after_vla_exit`); for the compiler it is a rejection
fixture (`slice.vla-alloca`), and the positive emission witness of the
`alloca` rule is an `alloca` allocated before a VLA, surviving the
VLA's release (`p = alloca(1); { int a[n]; use(a); } use(p);`, also
after a backward `goto` and a loop exit).

## 8. Decision 72

Nothing this slice admits is less defined than C17, except the new
routes into existing general entries: four (#574, #925, #783, #514)
admitted by 7b (7c for `alloca`) by coordinator ruling, and, by the
same ruling (confirmed), #719, *Restrictions* 2 (#905) and *Restrictions*
7, and #812, *Restrictions* 8 (#915), the representation entry (#916)
and #455; each named in its entry's reachability text with a pinning
test (section 3.4). #358's three routes, admitted by the 20 Dec ruling,
are refused instead (ledger 188 E a, section 3.4) and have no digest
line. The lines for the merge digest:

* #574 (`c17-147`, indeterminate values): an indeterminate value in a
  VLA bound, a parameter bound, a type-name bound, or read from a VLA
  element;
* #925 (`c17-129`, alignment): a conversion to a pointer to a VLA type
  from a less aligned pointee, directly or through `void *` (the
  evaluated `sizeof *q` spelling is refused by 7b's non-name
  designator refusal, section 3.4);
* #783 (a new less-defined row, `c17-162` or later, flexible members): a foreign row
  pointer into an empty flexible member taken as `int (*p)[n]`, which
  stays less defined after #783's fix since VLA decay keeps
  `vlaExact`;
* #514, two anchors, each with its own reachability update and
  pinning test: `c17-143`, a byte of a pointer copied into other
  storage while a VLA (7b) or an `alloca` block (7c) lives, observed
  after it dies; `c17-144`, the pointer object's own representation
  observed after its pointee, a VLA or an `alloca` block, dies (since
  C2a of #267 the scalar reads of these bytes are defined, so the
  planned 7b and 7c pinning tests are to be positive: for `c17-143`
  the read gives the copied byte, for `c17-144` the original pointer
  object's byte, both `Mem.intByte`'s; the boundary observations remain until
  C2b, and the reloaded pointer's provenance under #514);
* *Restrictions* 7 (foreign startup pointers, TRUST boundary), on the
  same conditions (confirmed by the coordinator): a VLA pointer addition,
  difference, compound assignment or increment on a pointer loaded
  from a foreign unit's startup data;
* on the same conditions (confirmed by the coordinator): #812 (an
  initialiser list whose layout order hides a bound), *Restrictions* 8
  (#915: VLA pointer operations on a foreign result into
  unannounceable storage), the representation entry (#916: a live VLA
  pointer's bytes rewritten with the same value, TS 6010 reading) and
  #455 (two union members through converted pointers beside a
  run-time stride), each with its pinning test (section 3.4);
* *Restrictions* 2 (an indeterminate pointer passed by value, `Passable`;
  fix issue #905), on the same conditions (confirmed by the coordinator): a pointer to a dead VLA (7b) or to an `alloca` block
  of a returned function (7c) passed to a function that ignores it, and
  the same pointers returned (an internal return, `Step.retIndetUB`,
  and an external return's ABI check; C17 6.2.4p2, 6.8.6.4p3), each
  with its pinning test;
* #719 (`c17-149`, indeterminate copies), a fifth entry, on the same
  three conditions (confirmed by the coordinator): two `__builtin_memcpy` copies of one
  indeterminate byte of `unsigned char a[n]` (7b) or of an `alloca`
  block (7c) into separate one-byte arrays, then `1u / (left[0] ==
  right[0])`, which C17 gives 1 (6.2.6.1p4, p6, 7.24.2.1p2) and the
  model can make a division by zero.

The rest:

* each evaluated bound must be positive (C17 6.7.6.2p5): `vlaBoundUB`'s
  non-positive case. Its other cases are not C17's: an indeterminate
  bound is the general entry of section 3.4 (#574), and a positive bound
  above `SIZE_MAX` is refused (section 3.4). A byte size that `size_t`
  cannot represent (`vlaAllocUB`'s inexact case: `void f(unsigned long
  n) { int a[n]; }` with a huge `n`, where no `sizeof` need be
  evaluated, so 6.5p5 does not apply) is *Restrictions* 1: such an
  object cannot fit on this target. The `sizeof` and wrapped-stride
  model choices stay tied to 6.5.3.4p2, p4 and 6.5p5 and their own
  decision-72 entries. `vlaAllocUB`'s other premises are the
  `PTRDIFF_MAX` cap and the placement, both *Restrictions* 1 (below);
* a size whose block cannot be placed in the address space is
  *Restrictions* 1, not less defined (C17 1p2: the standard does not
  specify a program whose data exceeds the capacity of the system). A
  size that can be placed but does not fit the stack is defined in the
  source, and the target may only end in a witnessed guard fault after a
  matching prefix (PLAN.md *Finite stack*): so every step is probed
  whatever the `-fstack-clash-protection` setting, and S2a proves the
  fault is reached (section 5.3);
* the documented more-defined VLA behaviours of C-SEMANTICS.md
  (*Variable length arrays*, under the more-defined list), which the
  blanket refusal kept unreachable and 7b admits, each recorded by 7b
  in decision 72's form with its optimisation restriction: unequal
  evaluated lengths where C17 6.7.6.2p6 needs compatible types, in a
  call or an assignment (6.5.16.1p1, 6.7.9p11), an initialisation
  (`int a[2]; int (*p)[n] = &a;` with `n == 3`), a pointer comparison
  (`p == &a`, 6.5.9p2) and a relational one, and a conditional's arms
  (6.5.15p3): *forbids* a pass from treating such a use as undefined;
  a conditional whose composite type needs an unevaluated bound
  (`0 ? (int (*)[n])a : a`, 6.2.7p3): *forbids* likewise; the VM
  parameters of a directly named function (6.7.6.3p15), whose lengths
  are not compared: *forbids* likewise (lengths behind a function type
  reached through a VLA element or a pointer, `typedef int Row[n];
  typedef void F(Row *); F *a[m];`, stay refused, `CType.slice?` having
  no function-type case, C17 6.7.6.2p6); and the
  whole-object bounding of row designators, including the decay of an
  inner one-past designator (`*(a[0] + 2)` for `int a[2][2][n]`,
  6.5.6p8, 6.3.2.1p3), carrying `c17-17`'s restriction as above. The
  fixed-stride subtraction whose lengths sit behind pointers stays
  refused (C-SEMANTICS.md, *Intake refusals for VLAs*). Each gets a
  pinning test that it is admitted with the documented outcome;
* the `PTRDIFF_MAX` cap of `VlaSizeOk` (C-SEMANTICS.md, *Exact sizes*:
  "C17 does not make the declaration of a larger array undefined") is
  covered by the same restriction, since such a block cannot be placed
  under the 2^47 top of the address space; 7b adds that sentence there,
  in decision 72's form (coordinator ruling);
* the cases of section 3.4 that are less defined are 7b's
  prerequisites, each fixed or refused before the lift (the bound-order
  and optional-`sizeof`-bound refusals among them), apart from the
  general entries' routes above (twelve ruled); the
  `register` VLA and the `[static n]` contract are more defined, costs
  recorded in 7b;
* `alloca` is GNU: its baseline is GCC's manual, not C17. The model is
  more defined than GCC's manual promises (for `alloca(0)`, a unique
  pointer and one writable byte: writing and then reading that byte
  succeeds), which the coordinator accepted; 7c's `alloca(0)` fixture
  writes the byte before reading it, with a second live zero-byte
  request at a distinct address;
* the erased null designators of an evaluated VLA `sizeof` (`sizeof *(0 ?
  p : 0)`, `sizeof ((0 ? p : 0)[0])`, section 3.4) are more defined than
  C17 (6.5.3.4p2, 6.5.3.2p4): *forbids* a pass from treating such a
  `sizeof` as undefined; and the runtime-stride spelling of `c17-17`'s
  row-bound rule (`int a[2][2][n]; int (*p)[n] = a[0];`, `p + 3` leaves
  the two-row array though it stays inside `a`, undefined by C17
  6.5.6p8, defined by `vmPtrAdd`'s allocation-level `Mem.PtrAdd`; and a
  difference of rows of distinct inner arrays, 6.5.6p9) is more
  defined, carrying `c17-17`'s optimisation restriction to
  `ptrAddDyn` and `ptrDiffDyn`;
* the refusals `slice.vla-alloca`, `slice.vla-volatile` and those of
  section 3.4 narrow the domain; a refusal is never less defined. Each
  gets a row in docs/COMPLETENESS.md.

Each PR's body carries its own decision-72 list (what it admits, and
for each case "C17's own", "Restrictions 1", the refusal, "more defined
than C17" (the `[static n]` and `register` choices), or a
coordinator-approved less-defined reachability entry, with its anchor
and pinning test). When 7b and 7c admit these routes, each adds its digest entry.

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
  `alloca` (the frontend's `Builtin.alloca` node, whatever its
  spelling) that lexically follows a VLA declaration inside its scope;
  since neither a `goto` nor a `switch` enters that scope (6.8.6.1p1,
  6.8.4.2p2), every program in which an `alloca` the AST keeps can run while a VLA of
  the same activation is live is refused (with some in which it
  cannot); an `alloca` in a called function is another activation's. Not less defined: the
  semantics is unchanged, and a refusal narrows the domain.

7b also rewrites the existing C-SEMANTICS.md text that rests on the
blanket refusal, each to its disposition in section 3.4 or section 8
(among them #358's entry, which names the three routes as refused on both paths, ledger 188 E a: 7b adds the VLA element's and the bound setter's source-path reject fixtures, and 7c the `alloca` route's, with no change to the entry beyond the source path's refusal moving from the profile to `slice.expr`; and *Types are compared by their meaning*, whose "which the
slice does not reach, as it has no variable length arrays" becomes the
admitted more-defined cases of section 8):

* the retained `slice.vla` diagnostics, kept as they are beside 7b's
  five new cases: `ExprNode.vmPtrDiffFixed` (a fixed-stride `Row **`
  subtraction, C17 6.5.6p3, 6.7.6.2p6) and `vlaExitRetStmtExpr` (a
  VLA-wrapped return containing a statement expression);
* *Lifting `slice.vla`* (its five numbered cases and the type-name
  bound restriction after them): each case's "kept out by `slice.vla`"
  becomes its fix or its dedicated refusal (case 2: `slice.type`;
  cases 4 and 5: #320's fix; case 1: #319's fix or the counting
  refusal; case 3: #219's fix, already in the effective pin through #749's
  bump, cd0ea7c50, with pre-7b-3's checks on it and no repin), and the paragraph says the lift
  happened;
* (in pre-7b-3, on the effective pin) the `sizeof *p` elision paragraph and
  every other #219 pin-dependent sentence about `sizeof`: the pinned
  behaviour (the `register` VLA's move out of *Excluded, wrong until the
  frontend is fixed* is 7b's, section 3.4);
* the reachability text of each general entry a VLA or `alloca` route
  enters (section 3.4), citing its fix issue: #574, #925, #783 (its new
  row), #514, #719, *Restrictions* 2 (#905), 7 (citing its TRUST.md passage, no fix issue), 8 (#915), #812, the
  representation entry (#916) and #455;
* the intake-refusals paragraph (`Frontend/Slice`: `slice.vla`, and
  `slice.builtin` for an embedder `alloca`) and the references in the
  pointer-type and early-read sections: the dedicated refusals that
  still use the `slice.vla` code (section 3.4's four: the `__int128`
  bound, bound order, the optional `sizeof` bound, and the evaluated
  non-name designator; and section 3.1's unknown element size) are
  named as such;
* the decision-72 table rows *Variable length arrays and `alloca`*,
  *Known imprecisions (volatile compound assignments)* and *Known
  imprecisions (early reads with a builtin or call left)*, and the
  matching entries of the decision-72 list: each cites the test that
  now holds its guard in place of `vla_nodes_forbidden` and
  `vla_nodes_rejected`, which 7b replaces;
* the cross-references to the driver's blanket refusal: the startup
  discussion's variably modified `main` parameter examples and
  `c17-103` (which say `profile.vla` keeps them from compiling), and
  the register-like object discussion's VLA-bound examples; each gets
  the outcome 7b actually gives, with any surviving startup or type
  restriction named (C17 6.7.6.3p7, 6.9.1p10);
* the *Exact sizes* paragraph: the `PTRDIFF_MAX` sentence (section 8),
  and its allocation-overflow rationale replaced: `int a[n];` need not
  evaluate a source `sizeof` and the canonical multiplication is in
  `size_t`, which wraps (6.2.5p9), so an unplaceable declaration is
  *Restrictions* 1; the 6.5p5 and 6.5.3.4p2, p4 reasoning stays for a
  source `sizeof` whose result cannot be represented.

**docs/design/SLICES.md**, a new section *VLAs and `alloca` (milestone
9)* (7b, with the `alloca` part in 7c): the nodes admitted (V2), the
type, `Typed` and `Scoped` extensions and the refusals kept and added
(section 3), the IR forms (section 4), and the note that the compiler
PRs came before the admission, behind the refusals, because emission's
dynamic sequences fall outside `StackProbed` until S2b.

**docs/design/COMPILER-ARCH.md**, updated by the PR that changes each
interface, so no description goes stale while the dynamic forms are
active: PR 1, the IR (§2, §3.2: `Func.dyns`, the dynamic
instructions, `Term.ret`'s `first`, `Cfg.prune` and `Cfg.DynOk`); 4a
and 4b, the memory bridge (§3.3: the dynamic area, the flat `sp` and the
environment's stack share, section 4.4); PR 5, selection (§3.4, whose
"`alloc`/`free` as nothing" stays true for static slots only, a
dynamic release being a stack-pointer restore); 6a and 6b, emission
(§3.5 and the frame rule, whose `rsp = B - size` at a call holds for a
static frame only, a dynamic frame's outgoing area being at its
current `sp`, section 5.1). C17 6.2.4p7 is the lifetime boundary
these changes implement.

## 10. The PRs

Fixtures marked "sketch: PR N fixes the exact fixture" give a test's
intent; the owning PR fixes its exact values (register contents, byte
counts, which of several refusing diagnostics is reported). The rules
they test (the `FrameLayout.WF` bounds, probe coverage, the refusal
set) and the ownership of each piece are exact.

Each is about a day's review or less. Every trusted PR and repin below
updates, in itself, the golden files under `tests/statement-deps/` of
each main statement whose tracked dependencies it changes, and runs the
statement-dependency check (HARDENING.md §5, S2a). **TRUSTED** marks a PR that
changes the trusted base (docs/TRUST.md; PLAN.md's trusted review
gate): title prefix `TRUSTED:`; whether it also waits for Kim is the
coordinator's routing (ledger 155: only statement-text changes to
`Correctness.lean` wait for Kim, with the `needs-human-review` label). A
repin of lean-c-frontend changes what the trusted frontend elaborates,
so the repins are TRUSTED too.

| PR | Scope | Trusted files | Proof obligations | Tests | Needs |
|---|---|---|---|---|---|
| 0 | **TRUSTED.** this note; HARDENING.md's references to milestone 9's admission synchronised; #358's C-SEMANTICS.md entry widened to name milestone 9's three routes (coordinator ruling, 20 Dec) | `docs/C-SEMANTICS.md` (the #358 entry only) | none | none | nothing |
| 7a | **TRUSTED.** The `-fstack-clash-protection` setting in the ordinary and frozen unit notes and in the AST record's configuration (the frozen replay, `CheckImage.replaySidecar`, receives a record without an object), written by the producers and read on every replay path (`replayDriverOptions`, the frozen replay), compared with the note where both exist; the AST predicate "has a dynamic allocation" in `VerifiedCCSpec`; the driver gate refusing one under the flag, on every path (vacuous for compiled bodies; #880's `sharedFunctions` case refused) (landed, #879) | `VerifiedCCSpec/C/Vla.lean` (the predicate), the driver gate and its callers, `Driver/AstRecord.lean`, `Driver/UnitRecord.lean`, the frozen compile path | the predicate decidable; each replay path reconstructs the setting | the gate in isolation on hand-built ASTs (refused with the flag, passing without), since the intake still refuses every dynamic allocation before it on the full paths; each path's propagation of the setting (note and record round trips, a frozen sidecar replay with no object); a genuine legacy record (its actual outcome, which may be an earlier format check), a current-format record with only the setting omitted (not read as `false`), and a record and note that disagree with every other check satisfied; one mutant. The end-to-end accepted and refused pairs come with 7b and 7c: for VLAs, 7b's interim refusal under `-fstack-clash-protection` and S2b's protected acceptance (S2b depends on 7b); for `alloca`, 7c's interim refusal only if S2b is still pending when 7c lands, and the protected acceptance and replay with the later of 7c and S2b | nothing; in parallel with 0 |
| 1 | IR forms and their semantics (sections 4.1, 4.2: `Func.dyns`, `dynAlloc`, `dynFree`, `dynExit`, `ptrAddDyn`, `ptrDiffDyn`, `alloca`, `Term.ret`'s `first`), `Cfg.prune` (dynamic functions only, keeping import witnesses, section 4.3), `Cfg.DynOk` and its checker's soundness, linearisation, SSA; selection refuses the forms (`internal`) | none | `Term.ret`'s new `first` threaded through every existing consumer (`Cfg.Flat`'s normal, missing-value and wrong-return rules, selection and their proofs, with `first = []` everywhere until the dynamic forms reach them), and the new forms given an interim treatment downstream (the flat semantics and selection refuse them until 4a and 5), with the exclusion stated as a premise where it is needed, since `Bridge.Correct` quantifies over every `Cfg` unit, not the intake's: PR 1 adds to `Bridge.ProgOk` (or the bridge theorem) and to `ShapeExtra` the condition that no function has a dynamic form (`dyns = []`, and no `dynAlloc`, `alloca`, `ptrAddDyn` or `ptrDiffDyn`, the last two being usable with an empty `dyns`), with a test that a hand-built function allocating a declared 16-byte slot, freeing it and returning 7 is outside the premise; 4a narrows the bridge's exclusion to the allocation forms, discharging `ptrAddDyn` and `ptrDiffDyn`; 4b discharges the rest; PR 5 removes the selection exclusion; `Linearise.correct`, `Ssa.correct`, `Cfg.Ok` (with its declaration facts) kept; the checker sound and complete; `SlotDisc` and `FreshAllocs'` for the new instructions | `IR/Lc/SemTests`, `IR/Cfg/SemTests`, `LineariseTests`, `SsaTests`; the death order of `int a[n]; { int x = 1; return x; }`; checker tests (a non-LIFO free, an `alloca` under a live slot, two allocation sites of one slot, a use before the allocation, the entry block `free [s]; dynAlloc s; jump entry`, a back edge with another stack, a `dynAlloc` of a slot not in `dyns`, a free of two live slots in the wrong order, a `ret` whose `first` (live stack `[inner, outer]`, top first) skips the top slot (`[outer]`), reverses the order (`[outer, inner]`) or names an already freed slot, with the valid prefix `first=[inner]` and the same function returning with `first=[]` as accepted controls, a size computed from its own slot before the allocation, through a type-correct `ptrToInt` or load from `Expr.slot s` whose result temporary feeds `dynAlloc s`, which tests an ordinary use before the allocation: `Expr .size` cannot contain the pointer-valued `Expr.slot s`, so the size operand cannot name the slot directly, which the checker's proof states) | 0 |
| 2 | *Note (2026-12-24 AEDT, coordinator ruling):* split into three stacked PRs. 2a: the lowering of the storage-free forms (`Lower.rvalueNode`'s `vlaSizeof`, `vlaBoundExpr` and `vmPtr*` cases, `Lower.stmt`'s `vlaBound`, `vmDecl` and `vmStatic`, `Lower.boundInit`), the `LowRAt` and `LowSAt` constructors and their inversion (`rvalue_inv`, `stmt_inv`), the structural lemmas over them, the dismissals at `vla := false` of the lemmas that take `Typed` (`VlaTyped.lean`), and `LowerTestsVla`. 2b: `vla` as a parameter of the lowering's typing invariants, split again: 2b-i, at either flag, the lowered value of an expression of a slice or floating type and the absence of a result for a `void` one (`lowR_valOkAt`, `lowR_valOkTAt`, `lowR_void`, `VlaViews.lean`), from expression-level `Typed` facts alone; 2b-p, `Progress.SInvAt` at `vla := true` (*note (2026-12-25 AEDT, coordinator ruling, from 2b-p-1's review):* 2b-p-1 and 2b-p-2 exclude at `va` the expression forms `vlaSizeof`, `vmPtrAdd`, `vmPtrDiff`, `vmPtrCompoundAssign` and `vmPtrIncDec`, beside `vlaBoundExpr`, `__builtin_alloca` and the VLA storage statements (`Progress.excludedNode`, `Stmt.hasVlaStore`), since the expression invariant `GE` does not describe their `vmKids` operands; 2b-p-3 adds `GE`, `GR` and progress for these five `vmKids` forms: `Red.vmUnfold`, the stride through `seqRest` to `Red.vmStride`, `Red.vmIncDecStride`, and for `vmPtrCompoundAssign` both `Red.vmCompoundStride` and `Red.vmCompoundStrideHeld` (the early read held, C17 6.5.16.2p3); *note (2026-12-25 AEDT, 2b-p-3):* done: `GE.vm` gives each of the five a rule from its `vmKids` operands and, for the four pointer operations, the stride in `seqRest`, and the guard no longer excludes them, `Progress.excludedNode` keeping `vlaBoundExpr` and `__builtin_alloca`; *note (2026-12-25 AEDT, coordinator ruling, A5-3's merge, #1652):* the guard excludes the four pointer operations whose element size is not `C.exprEarlyOk true` (`VmSzOK`: no atomic operation steps while `Red.vmCompoundStrideHeld` holds a read), and 2c discharges this on the compile path for the strides the frontend builds, reads of the saved bounds and arithmetic); 2b-ii, the typing invariant of C's states (`TInvAt`) at either flag (*note (2026-12-25 AEDT, 2b-ii):* done: `TInvAt ps fl vl vo` and its parts take the flag, `TInvAt.cstep` at `vla := true` takes the progress invariant at the same flag, whose guard excludes the VLA storage statements, and at `vla := true` the units are checked at `vol := false` (`hvv : vl = true → vo = false`); the simulation's uses are the `vla := false` instances; tests in `TInvVlaTests`). 2c: the simulation of each form at `vla := true`, and totality (*note (2026-12-25 AEDT, coordinator ruling, 2c plan):* split into four stacked PRs. 2c-i: the expression match (`MRAt`) of `vlaSizeof` (one unfolded match), and of `vmPtrAdd` and `vmPtrDiff` before and after their element size is started (`Red.vmStride`); its structural lemmas; the catch-up (`LowRAt.catchUp`, `MRAt.catchUp`) at any flags with `F.am = false`, so at either flag `va`: a source `vlaSizeof` unfolds (`Red.vmUnfold`), and the unfolded runtime node catches up on its operand and steps by `Red.vlaSizeof`; and the step lemmas of `ptrAddDyn` and `ptrDiffDyn` against `Red.vmPtrAdd` and `Red.vmPtrDiff` (`ExprVla.lean`), where C goes wrong on a `SameVmSize` mismatch (the pointee types are not compatible, C17 6.5.6p3 with 6.7.6.2p6; the difference is 6.5.6p9). 2c-ii: `vmPtrCompound`, `vmPtrIncDec` and `vlaBoundExpr` (*note (2026-12-25 AEDT, coordinator ruling):* split in two. 2c-ii-a: their match (`MRAt`), before and after the element size is started (`Red.vmCompoundStride`, `Red.vmIncDecStride`) and, for the bound, before and after it is stored (`MRAt.vlaBound`, `MRAt.vlaBoundRight`); its structural lemmas; the catch-up of the stored bound's `rest` (`Red.vlaBoundR`); and the strides (`ExprVlaMod.lean`). The held stages of `+=`/`-=` (`Red.vmCompoundStrideHeld`, `vmCompoundHeld`, `vmCompoundDrop`) have no match: the simulation chooses C's steps and does not take them, and `MRAt.vmPtrCompoundSz` asks that no read is held. 2c-ii-b: the steps of the lowered read, `ptrAddDyn` and write against `Red.vmPtrCompound` and `Red.vmPtrIncDec`, with the vm cases of `CombinedLoadUB` (C17 6.5.6p8), and of the bound's `init` against `Red.vlaBoundL` (6.7.6.2p5 for a bound that is not positive); *note (2026-12-25 AEDT, 2c-ii-b):* done: the lowered read is `load_inv` (`Combined.lean`), the steps after it are in `CombinedVla.lean`, with `CombinedLoadUB`'s `vmPtrCompound` and `vmPtrIncDec` cases (`VmPtrTail`, proved in `Placed.lean` as the fixed-stride ones are) and `Red.noStep_of_imm'` for three operands; the bound's `size_t` type and alignment are premises of `vlaBound_init`, discharged from `Typed`'s `boundObjOk` in 2c-iv.) 2c-iii: the statements `vlaBound`, `vmDecl` and `vmStatic`. 2c-iv, on A5-4a's `Progress.Flags`: the decomposition, the setting, the invariant and `correctAt` at `va`, the intake's decision (`sourceCheckAt`) at `va`, and totality for `Lower.unit` from `Typed` at `va` and `Scoped`, any further premise ruled on first; the guard's `VmSzOK` is discharged for the strides the frontend builds where the guard is discharged for compiled programs; *note (2026-12-25 AEDT, 2c-i):* done, with the decomposition of the three nodes left to 2c-iv, since `DecompAt` is stated at `va := false`); 2b-p's, 2b-ii's and 2c's proofs take pre-7b-4's `Typed` and `Scoped` facts, while 2a's tests call `Lower.unit` directly. Q-D's typed `dynAlloc` (`dims`, the template, `Block.ty`) is done in slice S2a P3 of #1037 (SUBOBJECT-PTR ruling Q-D); the lowering alone remains | none | section 6, lowering | `LowerTestsVla` on frontend-produced ASTs, a successful lowering of each form | 1, pre-7b-4 |
| 3 | *Note (2026-12-25 AEDT, coordinator ruling, from 2b-p-2b):* this PR also lifts, together with the exclusion of `vlaAlloc` at `va` (`Progress.Stmt.hasVlaStore`), the conjunct of `Progress.bodyVaOk` that no local of a definition is a variable length array object (`Slice.QualType.vlaObject?`), which `Progress.UnitsAt` asks at `va` so that every local has a static size (`ActOK.sizes`); until then a frontend-produced VLA declaration is excluded by its `vlaAlloc` already, and the conjunct refuses a VLA local of the table that has none. lowering of the VLA objects (the return prelude before `dynExit`), each slot's template filled in `Func.dyns` and its saved-bound operands put in each `dynAlloc`'s `dims` (the typed form is done in slice S2a P3 of #1037, SUBOBJECT-PTR ruling Q-D). Obligation (from S2a P3, #1407): each `dynAlloc`'s `dims` supply the saved value for every hole `dynInstLens` traverses, including holes that don't affect the byte size (`int (*a[m])[n]`), so that the instantiated template is C's `vlaTy`. `Lc.DynScoped` of the lowering. `alloca`'s lowering waits for #365's node (7c-2) | none | section 6, lowering; `Cfg.DynOk` of the lowering from the slice's VLA structure check | `LowerTests`, including `return a[0]` and a return expression that calls out, asserting the lowered shape (the prelude, call included, before `dynExit`); 4b's hand-built `Cfg` fixture runs a callback from a return prelude that reads the live array, and checks its death on return; the test of the actual lowered prelude (`return use(a)`, the callback reading `a` before the cleanup), which would catch a lowering that put the cleanup before the call, runs in whichever of PR 3 and 4b lands second, or in 7b (C17 6.2.4p7, 6.8.6.4p3) | 1, 2 (the canonical size reads the saved bounds), pre-7b-4 |
| 4a | *Note (2026-12-21 AEDT, coordinator ruling):* split into three stacked PRs. 4a-i: the flat `ptrAddDyn`/`ptrDiffDyn` rules, the bridge's `instr_sim`/`op_sim` without the dynamic-form premise for them, `ScaleLegal` false on the two dynamic forms, and their tests. 4a-ii: the flat dynamic state (`FAct`/`FState`'s `sp`, extents, marks, outgoing area; `FrameLayout.WF`'s outgoing area). 4a-iii: `Mx.Act`'s dynamic stack, the three `Mx` instructions with `vregs`/`uses`/`defs`/`rename`, and their `Mx` tests. The flat rules of `ptrAddDyn` and `ptrDiffDyn` (an admitted VM-only function reaches them with no allocation; tests: promoted signed and unsigned indices, both directions, a zero wrapped stride for addition, the signed byte difference divided by a positive unsigned stride, by floor division as today's flat `ptrDiff` (an inexact flat distance is reached only where the block rule's exactness fails, so C asks nothing there, but selection's premises must match: `p = 0x1000`, `q = 0x1001`, stride 4 gives −1 in the flat rule and 0 by x86 signed division, so selection emits floor division, as `ptrDiff_math` proves for positive divisors up to `2^64 − 1`: an exactness premise is not available at `Select.correct_units`, which quantifies over flat executions with no block-side placement, and a VM-only function with no dynamic slots can be called in with `0x1000`, `0x1001` and 4), with an inexact negative distance (tested at the selection boundary too), a zero stride (defined for addition, pinned at the block-IR boundary on three operands: a null pointer, which `Mem.PtrAdd` still refuses, a live one-past pointer, accepted, and an uncommitted ambiguous boundary pointer, whose ambiguity class is unchanged at zero, `commitAdd`, C17 6.5.6p8; for pointer minus integer, `ptrAddDyn` with `sub = true`, zero stride gives `p` back, as for addition, pinned (`p - 1` with a live `p`); for pointer difference, `ptrDiffDyn`, the flat rule is `.wrong`, by `FAct.instr`'s existing zero guard, matching the block rule's positive divisor, pinned separately) and a high-bit stride pinned, C17 6.5.6p8–p9, `c17-120`); the flat semantics' dynamic state (section 4.4: `sp`, extents, marks, the outgoing area, the size domain), and the `Mx` forms `dynAlloc`, `alloca` and `release` with their semantics (section 4.5: the dynamic stack, numeric release validity, a release across an `alloca` undefined; the slot and result bindings of section 4.4, tested by a read and a write through each result, including a second instance of one VLA site after a release) | none | the existing flat and `Mx` proofs through `sp`; the new constructors' cases in every exhaustive `Mx` consumer (`Instr.vregs`, `uses`, `defs`, `rename`) with their preservation proofs | `Bridge/FlatTests`, `Bridge/FlatTests` for a size whose evaluation fails (`.wrong`, apart from zero; an `Mx` allocation reads a register through a total map and cannot observe the failure), both layers for the size-domain boundaries, `Mx/SemTests` (a release of a non-mark value, a hand-built release across an `alloca`, both undefined; a stale register equal to a newer live mark; the size-domain boundaries) | 1 |
| 4b | the bridge for the dynamic area, with `Cfg.DynOk` a premise of `Bridge.Correct` and the slot simulation (section 6) | none | section 6, bridge | bridge tests, including the call-out window, a callback reading a live block, a callback entered with base `p`, a call out after a release whose callback reuses the released space while an older block stays live (the callback's base and allocation size pinned so that the reuse happens; the older live block shared explicitly before the callback so that its bytes are in the return snapshot; the released instance's death checked through the block relation, since a snapshot at a reused address cannot tell the instances apart), a listed foreign read of a live shared block, a listed foreign write to an in-bounds byte of a live, placed and shared (`SharedAt`, not merely exposed) `const` VLA rejected by the source environment rule (`WritableBytes` on the typed block), with a successful write to the same byte of a live, placed and shared writable VLA as its control (the typed-permission pair at the foreign-call boundary, assigned here by S2a P3, #1407), a hand-built layout whose frame is small before the outgoing area is added, with a VLA and a call out, holding the whole window after a release (the emitted-layout version is 6a's), and an internal call with seven INTEGER arguments while a VLA is live | 4a |
| 5 | *Note (2026-12-24 AEDT, coordinator ruling, from PR 2b-i):* also lifts `LinChecks.lowR_ok` and `lowS_ok` to `vla := true` (their dismissals of the VLA nodes and statements stay until `scaleOkB` admits `ptrAddDyn` and `ptrDiffDyn`). selection of the new forms, `Live`, `Regalloc`, `Destruct`, `allocatableFor`, `place` (section 5.2); `ShapeExtra` and its checker accepting declared dynamic slot references (section 6, selection); `emit` still refuses dynamic functions, through an interim condition of the public entry only (no function contains a `dynAlloc`, an `alloca` or a `release`; added by 4a with the `Mx` forms as a named predicate (`Emit.NoDynForms u`) threaded through the public success equivalence `emit_ok_iff` and all three totality lemmas, `Emit.total_of_spec`, `Emit.total` and `Emit.total'`, as a premise where they assert success and as a conjunct of the success characterisation, not in the common object checks `unitChecks`, which `emitDyn` shares; the permanent release-only condition of section 4.5, every function with a `release` having a `dynAlloc` or an `alloca`, is in `unitChecks`, also 4a's, with its boundary test staged: a direct `unitChecks` assertion in 4a, the `emitDyn` diagnostic in 6a, and the public `emit` diagnostic in 7b once the interim gate (which also rejects every `release`) is removed; before 7b one valid hand-built dynamic unit gets a checked object from `emitDyn` (6a on) and the interim refusal from `emit`; 7b removes the interim condition; so that `Emit.total'`'s premises exclude the units `emit` refuses, pinned by a well-formed, named, one-block `alloca` leaf with `spillAll` whose checked assembly passes `unitChecks`, asserting that the common checks pass, that `Emit.NoDynForms` fails and that `emit` refuses; 7b drops the predicate from the same four statements when it removes the gate, and any later public rejection based on the assignment gets its own named predicate the same way; removed by 7b when `emit` is composed with `emitDyn`) | none | selection's refinement, with `Cfg.DynOk` added to `Select.correct_units`' premises (beside `Cfg.Ok`, `ShapeExtra` and the layout premises; a hand-built flat function with `dynAlloc`, `alloca`, then a free of the VLA is the case it excludes), supplied in the composition by `checkLinearised`'s soundness lemma; including `ptrAddDyn` and `ptrDiffDyn`'s correspondence with their flat rules; its releases naming the intended instance; `place_valid` | `SelectTests`, `RegallocTests` (a size sharing a register with the mark) | 4b |
| 6a | *Note (2026-12-24 AEDT, coordinator ruling, from PR 2b-i):* 6a or 7b lifts `EmitFacts.lowR_good` and `lowS_good` to `vla := true` (their dismissals stay until `CallGood` admits a call type with variably modified parameters, `Typed.funTypeOkV`, not only `funTypeOk`). **= S2a, part 1.** the dynamic frame (anchor, `%rbp`-relative accesses, epilogue, CFI with per-register restores and `cfiFitsN`) and the sequences, behind the non-`emit` entry `Emit.emitDyn` | none | the sequences' specs (section 6, emission) | the sequences' exact steps across several pages, an allocation ending exactly at `stackLo`, an exact fit then a call whose push faults, a last step into the guard, a whole-page prefix then such a step, zero with its size live afterwards, the hand-built spill tests of section 5.3, the multi-page exact fit (8208 bytes) with the mark and the result spilled beyond the displacement limit, asserting the remaining count in `%rdx` after each step, the final `%rsp` and the stored addresses, the label fixtures of section 5.3 (a position repeated across blocks and functions), a large static frame with a VLA and its CFI outcome; a fitting call with a live VLA and a distinct seventh INTEGER argument, asserting the argument the callee receives and the array's contents after the call; a function whose frame is small before the outgoing area is added, with a VLA and a call out, whose emitted layout holds the whole window after a release; the CFI through a call in a dynamic frame and at each epilogue of a multi-return function saving `%r12` | 5 |
| 6b | **= S2a, part 2.** the refinement theorem for dynamic frames over `Emit.emitDyn` | none | section 6, emission | emission tests through `emitDyn`; the surviving-`alloca` witness of section 7 on hand-built `Mx`, asserting that the restored `%rsp` equals the mark taken after the `alloca` (the end-to-end case, in 7c, writes a byte before the VLA and makes a later allocation of the same reservation size, so that a wrong restore would put it at the `alloca` byte's address, writes a different byte through it, then checks the original byte) | 6a; the dynamic emission proof and snapshot fixture over #914's rules (with #929's shared-object footprint: the linked `.lib` acceptance fixture beside the executable rejection, section 4.4) go to the later of 6b and #914 |
| pre-7b-1 | **TRUSTED.** #320's fix (C semantics) | `VerifiedCCSpec/C` | per its issue | per its issue | independent of 1–6 |
| pre-7b-2 | #319's fix, or the refusal that counts the VLA updates (**TRUSTED** either way) | `VerifiedCCSpec/C` or `Frontend/Slice.lean` | per its issue | per its issue; the refusal option pins its own diagnostic before the blanket refusal is lifted, on #319's witness shape `((p++, 0) + (__builtin_memcpy(&p, &q, 8), 0), 1)` and its `p += 1` form, with `p` a live pointer to a VLA (section 3.1) | independent if the fix; the refusal option needs pre-7b-4's VLA-statement traversal and update facts (the reads, writes and aliases of the updates, the address-taken locals, the newly reached expressions), which it reuses |
| pre-7b-3 | **TRUSTED.** (Its C-step matrix includes the live short-backing case of section 3.4, a three-byte row over live two-byte backing, asserting `.wrong`, apart from 7b's intake refusal; C17 6.5.3.4p2, 6.3.2.1p3.) (Every repin, in 7c-0 and for the erased-bound marker, changes both `lake-manifest.json` and `Driver/Pins.lean`, which AST records advertise and `scripts/check-pins.sh` checks.) #219's fix (`sizeof *p` evaluated, lean-c-frontend 95117f83), present in the effective pin since #749 (cd0ea7c50), with its AST and C-step checks on that pin, which #749 did not run; no repin | `docs/C-SEMANTICS.md` (the pin is unchanged) | the pin checks; the pin-sensitive C-SEMANTICS.md text updated in the same PR (the `sizeof *p` elision paragraph and the #219 pin-dependent sentences of section 9, with the changed C-step outcome of a discarded `sizeof *p` with a null `p`), leaving the admission wording to 7b | the pinned AST shows the evaluated operand; C-step tests (`SemTestsVla`) on a discarded `sizeof *p`: a live `p` gives a successful result; a null, dangling or whole-allocation one-past `p` gives none (a pointer one past an inner array, `int a[2][2][n]; int (*p)[n] = a[0] + 2;`, lies inside the block and resolves a row under today's block-based rule: a control, though C17 6.5.6p8 forbids the evaluated indirection, 6.5.3.4p2), and its C-step path reaches `.wrong` (`Red.arrayDecay` cannot resolve the decay, and `Step.exprUB` gives the undefined transition, array decay being in `NodeInSlice`; C17 gives those executions no required result). Its checks of `cd0ea7c50` record the retained, more defined elision of `sizeof *(0 ? p : 0)` (a null designator, C17 6.5.3.4p2, 6.5.3.2p4) | independent |
| pre-7b-4 | **TRUSTED.** `Slice`'s variably modified types (with the fixed-row and lifted views), `Typed` and `Scoped` for the VLA statements and their expressions (`Scoped`'s statement and expression traversal, section 3.1, with tests on the direct `Scoped.check` oracle, including a `vlaBoundExpr` that reads a local after its block ends, C17 6.2.1p4, p7, 6.2.4p6), the slice's VLA structure check and ordinary traversal, `slice.goto-back`'s treatment of hidden bound objects, the composite walkers and the decision-72 passes over them, `Slice.prune`'s dependency from a retained `vmStatic` marker to its backing global (section 3.1), while `slice.vla` still refuses the nodes | `VerifiedCCSpec/Frontend/Slice.lean`, `VerifiedCCSpec/Frontend/Typed.lean`, `VerifiedCCSpec/Frontend/Scoped.lean`, `VerifiedCCSpec/C/Program.lean` (if the reference walk changes there) | the existing intake proofs kept | `IntakeTests` (each new type form; each walker and pass reaching an operand only through a bound, a type name, a `vmPtr*` node or a `vlaExit` return; the structure check's rejections on hand-built ASTs: a jump into a VLA's scope, a missing or misordered `vlaExit` list, a duplicate binder, a use before the allocation) | before 2 |
| pre-7b-5 | *Note (2026-12-21 AEDT, PR #978):* PR #978, a frontend-only pin bump to `a467f1b8`, did part of this row. It made the repin with #386, the slice's refusal of the marker on both operators (also as a `__builtin_memcpy` size), and `--compile-frozen`'s capability check: the document must declare `sizeof-erased-vm` and `used-externals`, checked after decoding with the document's capabilities. It also added the `LinkAttrs.mapNode` marker-preservation test. Still owed by this row: #403's folded-dimension evidence and capability, which is not in that pin; the raw-document capability check in `AstRecord.checkParsed` and in `ImageCert.parse` (today a capability-less embedded document is refused only by the canonical-encoding comparison); the detached `--check-ast-record … --ast=` capability check; and the pre-marker and current-envelope tests listed here. **TRUSTED.** the erased-bound marker (lean-c-frontend #386: the mandatory document-level `"capabilities"` field containing `"sizeof-erased-vm"`, format version unchanged, and the per-node marker on `sizeof` and `_Alignof` nodes whose variably modified bound was erased; the slice refuses the marker on both, and any further erasure sites #386's audit of `typeof`, `_Generic`, `__builtin_types_compatible_p`, `offsetof` and compound literals adds; and the folded-dimension evidence of lean-c-frontend #403, section 3.4, with its source and frozen tests): the consumer repin (`lake-manifest.json`, `Driver/Pins.lean`, with the AST compatibility handling), the slice's refusal of the marker, and the producer-capability check, which this PR activates (frozen intake and record replay accept only marker-capable documents, checked on the raw document before decoding, section 3.4; 7b adds no second activation) | the pin, `VerifiedCCSpec/Frontend/Slice.lean`, the trusted AST consumers of the changed `sizeofType` and `alignofType` constructors (as merged in lean-c-frontend at 870a92d5, each gains an `erasedVM` field: `VerifiedCCSpec/Frontend/Typed.lean`, `VerifiedCCSpec/C/Expr.lean`, and `VerifiedCCSpec/C/LinkAttrs.lean`, whose `mapNode` rebuilds both and must keep the marker; the list re-checked against the final pin), `Driver/Main.lean` (`frozenMain`, where `--compile-frozen --ast=` decodes the document before passing an `Ast.Program` to `Frozen.compile`), `Driver/AstRecord.lean`, `Driver/ImageCert.lean` (the certificate's embedded program document, decoded in `ImageCert.parse`) (record replay, `replayFrozen`), `CheckImage` (`replaySidecar`), `docs/LVCC-COMPILE.md` (*The record*, *Checking a record* and *Checking an image of frozen units*: the required capabilities, under an unchanged outer format version) | the pin checks; the existing proofs over the changed consumers | the marker cases through the AST intake, elaborated with the profile refusal disabled so that `profile.vla` does not mask them (a marker-only frozen input with no retained VLA, so the blanket `slice.vla` cannot mask it either, and an unmarked control), asserting the marker diagnostic; the ordinary-driver marker cases at 7b, each diagnostic asserted apart from the evaluated-designator and optional-bound ones; the pre-marker inputs of section 3.4, including a pre-marker AST with no VLA, refused from this PR on; a new unmarked document accepted; two current-envelope records with matching digests, one whose pre-intake AST and one whose post-intake unit document lacks the capability, each refused with the capability diagnostic (the check in `AstRecord.checkParsed`, before either document is decoded), beside the genuine legacy sidecar; a detached comparison AST (`--check-ast-record … --ast=AST.json`) must carry the capability too, a pre-marker one refused with the capability diagnostic even where it compares equal to the record's; a marker-preservation check through `LinkAttrs.mapNode`; the image certificate's canonical AST text changes with the encoder (`ImageCert.parse` compares the original text with `Frozen.roundTrip`, and the new encoder writes `capabilities`), and certificate ingestion checks both producer capabilities on the embedded program document before decoding (in `ImageCert.parse`, outside `AstRecord.checkParsed`'s boundary), so a legacy entry (pre-#386 or #386-only) is refused with the capability diagnostic, asserted for both, while a fully capable but noncanonical document exercises the canonicality check, documented in the certificate format and pinned beside a new certificate that passes. If this repin is the first compiler pin to include 0a61b58d (#386's branch descends from it), it carries 7c-0's `Builtin.alloca` compatibility and interim profile and intake refusals, even where an earlier pin already satisfied #219 | the frontend's marker (#386) and its folded-dimension evidence and capability (lean-c-frontend #403) |
| 7b | *Note (2026-12-25 AEDT):* needs the exit criterion below the table (`Typed`'s `vla := true` arm admits what its `vla := false` arm admits; #1624). **TRUSTED: VLA admission** (sections 3.1, 3.3, 3.4, 7): `profile.vla`, `__STDC_NO_VLA__` and `slice.vla` lifted for V2's nodes; `slice.vla-volatile`, the five new dedicated `slice.vla` refusals, additions to the two retained ones (`ExprNode.vmPtrDiffFixed`'s fixed-stride subtraction and `vlaExitRetStmtExpr`'s VLA-wrapped return containing a statement expression, whose diagnostics and tests stay) (the `__int128` bound, bound order, the optional `sizeof` bound, the evaluated non-name designator, and the unknown element size of section 3.1, each with its own message and a test independent of the others, the non-name one with a positive named-VLA control, the element-size one with its `IntakeTests` oracle on an AST missing the composite entry and its lemma giving `VlaSizeKnown` for the no-stuck argument); the VM-only holdback of pre-7b-4 removed; `emit` reaches 6; the premise on `emit_stackProbed`, `compileObj_stackProbed`, `StackFrontierStatement`; `emit` composed with `emitDyn`; the decision-72 and `register` sentences of sections 3.4 and 8; `vla_nodes_forbidden` and its mutants replaced; DRIVER.md's `-fomit-frame-pointer` row notes that a dynamic function keeps its `%rbp` anchor (a fixture under the flag); the public stack guarantee's interim domain (DRIVER.md's guarantee, which today says it covers every unit the backend compiles; the `VerifiedCCSpec/Hardening.lean` module documentation; the matching TRUST.md passage): from 7b to S2b it covers units with no dynamic allocation, and the gate refuses one under the flag; S2b updates all three when it lifts the gate; `DriverPlanTests`' assembly-path check, which uses the absence of `-D__STDC_NO_VLA__=1`, asserts instead the absence of every C profile argument from `-E x.S`; `__STDC_NO_VLA__` stays a reserved profile macro name, so a user `-D __STDC_NO_VLA__=0` is still refused (the two tests asserting that keep their outcome, with the message saying the macro is intentionally not defined, C17 6.10.8.3p1); docs (C-SEMANTICS.md, SLICES.md, COMPLETENESS.md, TRUST.md, DRIVER.md, and PROFILE.md's *VLA stack marks* row: implemented in lvcc's emission, not lean-verified-asm, for the admitted VLAs, C17 6.2.4p7); the PR body lists every VLA route into an existing less-defined row (section 8), for Kim's digest | `VerifiedCCSpec/Frontend/Slice.lean`, `Typed.lean`, `Scoped.lean`, `VerifiedCCSpec/Hardening.lean`, `Driver/Frontend.lean`, `Driver/Args.lean`, `docs/C-SEMANTICS.md`, `docs/TRUST.md` | totality and no-stuck on the widened intake | accept and reject fixtures; lean-c-frontend's VLA programs (`tests/interp/progs/vla_*.c`; milestone 9's exit tests) end to end, each listed with its expected outcome. The focused fixtures of section 3.4 are the oracles of the individual rules; the originals are integration fixtures, each asserting the relevant diagnostic where the traversal reaches it. Those that need what the slice still refuses get a derived fixture that keeps their bound effects and call-order observations: `vla_scopes.c` (a statement expression; and `sizeof(*p)` and `sizeof vv[k++]`, evaluated non-name VLA designators that 7b's refusal refuses: kept as refusal and C-step tests, the derivative taking `sizeof` of a named VLA or a saved row typedef, with the index side effect exercised separately), `vla_basic.c` (`double b[n][m]` and its `%g` prints: main admits scalar `float` and `double`, so two floating limits remain and are pinned independently on the original, the floating-array type refusal and `checkVaArgs`' refusal of trailing `double` arguments; the derivative uses integer rows printed with matching integer formats, `%d` rather than `%g` with an `int` argument, which C17 7.21.6.1p9 makes undefined; and its `Row` pointer over a five-`int` array, where `rp[1][0]` decays a three-element row past the block's end, so the derived fixture gives it whole rows of the retained bound; its `printf("%zu\n", sizeof(int[n][m]));`, a full expression with two bound setters and a call, refused by the bound-order rule (conservatively: C17 6.5.2.2p10 sequences the call after its arguments), so the derivative computes `size_t matrix_bytes = sizeof(int[n][m]);` in its own initialiser (a fresh name: the original's `main` already declares `int s`, C17 6.7p3) and prints it, the original's bound-order diagnostic and the derivative's acceptance both pinned; and `sizeof b[0]`, computed in the derivative through the saved row type: after #219 the frontend still elides a VLA designator reached by a literal zero index from a named array's decay, so `sizeof b[0]` leaves no discarded decay for the non-name refusal to match, and the original's recorded outcome is its floating-array refusal; the non-name refusal is tested instead on an integer-only case with a retained designator, `int b[n][m]; return sizeof b[k];`, while the scalar `sizeof b[1][2]`, not evaluated, stays), `vla_params.c` (`sizeof *a` in `sum` and `sizeof a[0]` in `fill` and `side`, evaluated row designators, replaced in the derivative by the saved bound through a named VLA type, the fixed inner `sizeof a[0][0]` kept as its own case; `int x[6][2] = {{0}}`, an automatic initialiser through a row, which `rowsOnPath` still refuses after #778; and `side(int n, int a[f(n)][f(n + 1)])`, which the bound-order refusal refuses on entry: the original is kept as a refusal fixture, and an admitted derivative has one effectful entry bound, `side(int n, int a[][f(n + 1)])`, keeping the original row widths 3 and 2 at `side(2, a)` and `side(1, x)`, with `x`'s refused row initialiser `int x[6][2] = {{0}}` replaced by `int x[6][2];` before the existing `x[1][0] = 7` (C17 6.7.6.2p6), whose effect is observed through its result, after entry and before the result is read, separately from the element read, with no evaluated row `sizeof`, with a separate single-bound case for the adjusted-away outer bound, C17 6.9.1p10, 6.7.6.3p7); `vla_ptr_rhs_call.c` and `vla_ptr_single_eval.c` as they are, since #778 admits their fixed two-dimensional globals, unless a remaining independent diagnostic is found when 7b lists them, then derived likewise; `vla_bound_interleave.c` refused with the bound-order diagnostic, with the accepted derivative of section 3.4; `vla_call_interleave.c` accepted, with the outputs its two reads of `i` around the call permit (4, 5 or 6, C17 6.5.2.2p10), unless an independent refusal is found, whose diagnostic is then pinned; mutants for each new or changed intake rule; tests/run.sh's intake and driver areas | #358's VLA routes settled (ledger 188 E a: refused on both paths, 7b adding the source-path reject fixtures of the VLA element and the bound setter); 3 (the VLA lowering, which needs 2), 6b, 7a, pre-7b-1 to 5, S1b2 (landed), both #914 integrations of section 4.4, each with #929's linked shared-object acceptance fixture beside the executable's rejection (the bridge's, the later of 4b and #914; the dynamic emission proof's, the later of 6b and #914) |
| 7c-0 | *Note (2026-12-21 AEDT):* done by #978, the repin to `a467f1b8`, which contains 0a61b58d: the profile's `--reject=alloca`, the intake's `slice.builtin` refusal of the node, and `frontend_alloca` updated to the native node; 7c-1 is unblocked (with 7a, #879). **TRUSTED.** Not a PR of its own: part of whichever queued frontend pin bump first includes 0a61b58d (after #749's four-pin bump), which may be pre-7b-5's marker repin, since #386 descends from 0a61b58d. That bump adds `--reject=alloca` to the driver's frontend profile (`Driver/Frontend.lean`), so the elaborator refuses the builtin and a bare GNU `alloca`, and `__has_builtin(__builtin_alloca)` is 0; the compatibility handling for `Builtin.alloca` in every exhaustive consumer (`Bounds`, `Typed`, `Scoped`, the slice walkers); and an explicit intake refusal of the node (a `slice.builtin` case for `.alloca`, which today's arm for `.embedder` would not match), for ASTs that do not come through the driver's profile (records, frozen replay), in the bodies the intake checks: the #880 inline bodies in `sharedFunctions` stay unchecked, as for every other construct (#880's verdict), so `inline int dormant(void) __asm__("owner"); inline int dormant(void) { return __builtin_alloca(1) != 0; } int owner(void) { return 1; }` keeps the node in an unchecked body, and a frozen input holding it passes the interim refusal | the frontend pin (`lake-manifest.json`, `Driver/Pins.lean`), `Driver/Frontend.lean`, `docs/C-SEMANTICS.md`, the changed trusted consumers | the pin checks; the existing proofs over the changed consumers | C-SEMANTICS.md, PROFILE.md and DRIVER.md updated for the pin and profile facts (the frontend recognises the builtin; the driver's profile refuses it); driver fixtures: `__builtin_alloca`, its two variants and a bare GNU `alloca` refused with the profile diagnostic; `__has_builtin` of the three answering 0 on the verified preprocessing path and 1 on the host `.i` pass (`-save-temps` runs host `gcc -E`), stated and tested, a guarded source taking different branches on the two paths at this stage; a hand-built AST with the node refused by the intake with the located diagnostic and normal refusal status; `SemTestsVlaFrontend.frontend_alloca`, which requires default elaboration to report `unsupported.builtin` (no longer true at 0a61b58d, which produces the native node unless the caller sets the profile rejection, and the driver profile does not reach this direct frontend call), updated in the bump: default elaboration gives the native node (asserted), the explicit `--reject=alloca` profile gives its refusal, and the intake gives the interim slice refusal; the #880 fixture above on the frozen path, with documents emitted by the effective pin (no capability field is added by hand; once pre-7b-5 activates its check, the pair is re-emitted carrying both capabilities), asserting acceptance of the unchecked `sharedFunctions` body beside the located refusal of the node in a compiled body; the embedder-declaration half (`{ builtins := #[allocaDecl] }`) kept as a separate direct embedder test, asserting what the repinned frontend produces with the declaration supplied, until 7c-1 retires the old rule; it is the oracle of the `vla-alloca-decl` mutant, which moves with it (to a hand-built embedder AST if the native node now wins, whose declaration is spelled independently of `allocaDecl`, with an `unsigned long` parameter, and the test asserts that the legacy rule recognises it, so a mutant changing `allocaDecl`'s parameter type is still caught) | the bump |
| 7c-1 | **TRUSTED.** the C semantics re-specified to #365's node, behind the intake's interim refusal: `Red.allocaUnfold`, `Step.alloca`, `Step.allocaUB` and `IsAlloca` matching `Builtin.alloca none none`, their semantics tests moved (`int f(void) { return __builtin_alloca(8) != 0; }` steps); C-SEMANTICS.md's main `alloca` paragraph (which says the frontend rejects the builtin and the embedder declaration gives its meaning) rewritten for the node, with the libc-name paragraph (`<alloca.h>`'s expansion, installing or shadowing `allocaDecl`) and the *Not covered, stuck* entry classifying the aligned variant as an embedder builtin, after a search for every embedder-route reference; the node in `Typed` (`size_t → void *`) and `Scoped` (**deviation**, ruled at 7c-1's checkpoint: `Typed` keeps refusing the node and `Scoped` gains only a comment, since progress, `ge_node` and GR's `op` case, and the lowering invariants need `Typed` to refuse the node until its steps are proved; its `Typed` case moves to the PR that proves them, 7c-2 or 7c; `IsAlloca` keys on the node, so a user `static` definition named `__builtin_alloca`, which since lean-c-frontend#482 shadows the builtin as in GCC and is an ordinary call, is not `alloca`: any future embedder registration of `__builtin_alloca` must keep the shadowing rule (a user static definition is an ordinary function) or refuse it); the C expression-order helpers treating it as a call (`CallReadyIn`, today `.call` only; `PlugRet`; a held read-modify-write read; an untaken operand), and `Step.alloca` and `Step.allocaUB` requiring `e.rmwOpen = false`, as `Step.call` does (C17 6.5.2.4p2, 6.5.16.2p3; `(n++, 0) + (__builtin_alloca(1) != 0)` waits for the pending update, tested also with a size that would give `allocaUB`); 7a's predicate (its embedder case uses `isAllocaCall_iff`, stated against `IsAlloca`) retargeted with `IsAlloca`, in this PR, so that no merge order leaves it referring to the old rule and the decision-72 passes' sequencing of it (C17 6.5.2.2p10, 6.5.16.2p3) | `VerifiedCCSpec/C/Expr.lean`, `VerifiedCCSpec/C/EvalOrder.lean` (`nodeEarlyOk`, to which `RExpr.earlyOk` delegates `.src e`, where a new builtin falls through to `false`: 7c-1 gives plain `alloca` the ordinary call's case there instead, in both the source and unfolded forms, with `CallReadyIn` discarding a held read only when the call becomes ready, so an untaken `alloca` arm does not suppress a defined early read), `VerifiedCCSpec/C/Step.lean`, `VerifiedCCSpec/C/Vla.lean`, `VerifiedCCSpec/Frontend/Typed.lean`, `Scoped.lean`, `Slice.lean` (the passes), `docs/C-SEMANTICS.md` (the trusted `alloca` semantics paragraph) | the existing semantics and intake proofs kept; 7c-1 updates the golden file of every main statement tracking what it changes, from the dependency check's own inventory, not a fixed list: today `Step.alloca` is tracked by `RefinesStatement`, `SafeStatement` and `NoStuckStatement`, and the `Slice` sequencing change by `TotalWTStatement`, `TotalIntakeStatement` and `NoStuckStatement`; `StackFrontierStatement` too if 7c-1 lands after 7b (retargeting `hasDynAlloc` to the native node) under `tests/statement-deps/` and runs the statement-dependency check | `SemTestsVla`'s `alloca` tests on the node: `alloca_allocates` with a nonempty argument footprint, `alloca_settles_comma`, `n = (__builtin_alloca(n++) != 0)`; the held-read case with a plain `alloca` in an untaken arm, in source and unfolded forms (`union { int i; short s; } u = {0};` read through `int *p` and written through `short *q`, both from `void *v = &u`, in `*p += (*q = 1, flag ? (__builtin_alloca(1) != 0) : 2147483647)`: with `flag = 0` the early read of zero is allowed and the result is `INT_MAX`, not `.wrong`, C17 6.7.2.1p16, 6.5p2, 6.5.15p4, 6.5.16p3, 6.5.16.2p3; with `flag = 1`, the ordering of the taken call pinned); `alloca_needs_decl` and `alloca_first_decl` (about `Program.builtins` entries, which the plain node does not look up) retired with their mutants, and `vla-alloca-decl` retired with its legacy oracle (the embedder half of `frontend_alloca` that 7c-0 kept), the native-node and profile fixtures remaining, and guards added for the constructor boundary (a legacy embedder node, both aligned variants) | the bump with 7c-0, 7a |
| 7c-2 | lowering of the node to `Stmt.alloca` (on `Lower.unit`, still behind the interim refusal), against 7c-1's rules, with the mixed-lifetime exclusion stated as a premise of the behind-intake theorem | none | section 6, lowering, for `alloca`; `Cfg.DynOk` and `Lc.DynScoped` of the lowering under the exclusion | `LowerTests` with a side-effecting size, in an untaken operand, after `PlugRet` settling | 3, 7c-1 |
| 7c | **TRUSTED: `alloca` admission**: `slice.vla-alloca`; the variant probes and the `-fno-builtin` refusal (section 3.1); docs: the admission status (the pin and profile facts are the bump's, the semantics 7c-1's), PROFILE.md (*`alloca`*), DRIVER.md (the profile, the probes now converging on both paths, `-fno-builtin`), `slice.vla-alloca`'s row in COMPLETENESS.md (section 8) and SLICES.md's `alloca` part (section 9); `--reject=alloca` dropped from the driver profile and the intake's interim refusal lifted for plain `alloca`, the `_with_align` forms kept refused (V3); `__has_builtin(__builtin_alloca)` 1 again; admission | `VerifiedCCSpec/C/Vla.lean`, `VerifiedCCSpec/Frontend/Slice.lean`, `Driver/Frontend.lean`, `Driver/Args.lean`, `Driver/AstRecord.lean`, `Driver/UnitRecord.lean`, `Driver/CUnit.lean` (`replayDriverOptions`, `compileC`, and `compileRecorded`, the note-only replay of an object linked without an AST sidecar, which re-elaborates the source and must run the same gate), `Driver/Main.lean` (`compileToAsm`, the `-S`/`-c` call site, which runs the gate before `CUnit.emitText`, so the `-fno-builtin` gate is routed through the shared check there too), the frozen compile path and `CheckImage` (the `noBuiltinAlloca` setting), `docs/LVCC-COMPILE.md` (the published note and record formats: the `noBuiltinAlloca` field and its compatibility), `docs/C-SEMANTICS.md` | totality and no-stuck on the widened intake; the mixed-lifetime premise of 7c-2 discharged from `slice.vla-alloca` (in the interim, from the remaining `alloca` refusal, by whichever of 7b and 7c-2 lands second: 7b if 7c-2 is already in, otherwise 7c-2, 7b then proving its VLA-only composition; 7c replaces that interim argument in either order); `Cfg.DynOk` composition | a callback, entered through a foreign call while the caller's VLA is live, that runs `alloca`, writes and reads its block and returns through the foreign call, after which the caller's VLA is checked (another activation: accepted, C17 6.2.4p7); `alloca` in loops, nested blocks and call arguments, with a side-effecting argument, through the normal driver entry and the AST-only intake; `alloca_settles_comma`'s case; `alloca(0)` (two live zero-byte requests with distinct addresses, each one byte written then read, the bytes independent); the surviving-`alloca` case end to end; the refusal's fixtures; the ordinary driver's `-S` and `-c` under `-fno-builtin-alloca`, a missing field and a note-record disagreement, and the note-only replay (`compileRecorded`, an ordinary object with no AST sidecar, which re-elaborates the source) refusing a bare `alloca` under the recorded setting, distinct from the AST-record and frozen-sidecar replay tests | 7b, 7c-2, #358's `alloca` route settled (ledger 188 E a: refused on both paths, 7c adding its source-path reject fixture; the frozen refusal is tests/driver/frozen-ast.sh's) |
| 8 | stack-bound certificate: a design-only PR, then the **TRUSTED** statement PR (title prefix and label) and its proof | `VerifiedCCSpec/StackBound.lean` (new), with its import in the spec library's root (so the specification library exports it) | per its design | per its design | later (V12) |

*Exit criterion (2026-12-25 AEDT, coordinator ruling, from 2b-p-2b's review):* before the pipeline switches to `vla := true` (7b's admission at the latest), `Typed`'s `vla := true` arm must admit every program its `vla := false` arm admits, so that a program with no VLA keeps `C.progress_vla`'s premises whenever it has `C.progress`'s. The arm refuses today, on VLA-free programs: a structure or union result returned in memory (`Typed.func`'s `vla` arm has `funTypeOkV` and no `defRetMemOk`; witness `Progress.RetMemTests.unitT`), the decay of a function designator to a pointer and `&f`, an indirect call through a function pointer, and the volatile forms (volatile parameters, volatile loads, stores and initialisers in a body, the decay of a volatile array, and a used declaration's volatile signature). The trusted change is tracked by #1624.

On the milestone 11 side: S2b needs S1b2, 6b and 7b and covers every
dynamic form, a machine-only property with 7a's refusal kept until its
page-step sequences (section 7); P4 needs P3 and 7b. Milestone 11's exit
criteria (HARDENING.md §7) then ask for S2b and P4 if 7b lands before
milestone 11 closes.

## 11. Open points

* **#358's VLA and `alloca` routes** (section 3.4): settled (ledger
  188 E a, superseding the 20 Dec admission): refused on both paths, as
  the pinned frontend keeps a `__builtin_expect` with a side effect in
  an operand as a statement expression; #358 stays open for the case
  with no side effect in either operand.

* **Milestone 9's exit criterion** (PLAN.md, item 9: lean-c-frontend's
  VLA programs run end to end with their expected observations). 7b
  meets it for the originals it accepts (`vla_ptr_rhs_call.c`,
  `vla_ptr_single_eval.c`, `vla_call_interleave.c`, unless an
  independent refusal is found when 7b lists them). It does not meet it
  for the originals it refuses and runs only as derivatives:
  `vla_bound_interleave.c` (the bound-order refusal; its derivative
  moves `h()` into its own statement and so cannot observe the C17
  6.5.2.2p10 orders in which `h()` runs between the bound's two calls),
  `vla_basic.c` (floating arrays, trailing `double` variadic arguments,
  the row backing and the bound-order `printf`), `vla_params.c` and
  `vla_scopes.c` (section 10, 7b's test list). Those four stay open
  against the criterion until the refusals that keep them out are
  lifted; the derivatives are integration coverage, not substitutes.
  Settled (coordinator ruling, 20 Dec): the planned path is lifting the
  refusals; 7b's PR body lists the four as open.

* **New spellings of existing general entries**: settled for #574,
  #925, #783 and #514 (coordinator ruling): no fix is a prerequisite of
  7b; 7b admits each VLA route and 7c each `alloca` route on the three
  conditions of section 3.4, and section 8 lists them.
* **S2b is a machine-only property** (HARDENING.md §5, S2b): settled
  (Kim, ledger 173 E: a; coordinator ruling, 20 Dec), with no source-UB
  qualifier; under `-fstack-clash-protection` S2b uses page-step
  sequences (coordinator ruling, 20 Dec), lifting 7a's refusal once
  S2b is proved; clause 3 is "never downward" (coordinator ruling, 20
  Dec), an upward overshoot from a corrupted mark outside the claim, its
  upper bound a P3 follow-up (#937). Open: the page-granularity cost, an estimate until measured on
  the VLA corpus once 7b runs.
* **The indeterminate-bound inventory** (section 3.4, #574): the list
  of VLA spellings (a declarator, parameter or type-name bound, a value
  read from a VLA element) stays for the coordinator's inventory check
  at 7b; ruling 13 settles their admission conditions, not the
  inventory.
* **Four further routes** (section 3.4): #812, *Restrictions* 8
  (#915), the representation entry (TS 6010, #916) and #455: settled
  (coordinator ruling), on the four-entry terms. 7b's PR body lists
  every VLA route into an existing less-defined row (the coordinator
  puts that list in Kim's digest).
* ***Restrictions* 2** (#905), ***Restrictions* 7** and **#719**
  (section 3.4): settled (coordinator rulings): under the four-entry
  ruling, on the same terms; 7b and 7c each add a digest entry when
  they admit them.
