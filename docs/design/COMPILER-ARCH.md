# The milestone-3 compiler: architecture

Status: **design for milestone 3**, written with a Lean skeleton
(types and signatures only). The passes now have their real bodies and
the main theorems are proved (`Main/Theorems.lean`, listed in
`scripts/main-proved.txt`); where a passage below gives the skeleton's
or a lane's plan and no current status, the Lean declaration it names
is the reference. It fixes the passes, the intermediate
languages, the proof shape each pass owes, the main theorem shapes and
how they compose, and the split into parallel lanes with file ownership.
It is designed from PLAN.md (*The compiler*, *The memory bridge*, *The
correctness theorems*, milestones 3, 7, 8 and 13), `docs/C-SEMANTICS.md`,
`docs/TARGET-SEMANTICS.md`, `docs/design/MEMORY-SPIKE.md`,
`docs/design/LINKING.md` and the milestone-2 spike; no other compiler,
semantics or paper about one was consulted.

The skeleton marked statements not yet in Lean *(to prove)*; none is
left so marked.

## 1. The pipeline

```
 LeanCFrontend.Ast.Program            frontend's elaborated AST (trusted elaboration)
   │  sourceCheck: Slice, Bounds,   named, decidable source predicates,
   │  Names; then Typed, Scoped     then the facts lowering relies on
   │  lower                ─────────  Compile/Lower.lean          (lane A)
   ▼
 Lc.Unit                              lowered C: one evaluation order, pure typed operands,
   │                                  structured control, slots as C blocks (block memory)
   │  linearise            ─────────  Compile/Linearise.lean      (lane B)
   ▼
 Cfg.Unit  (block memory)             basic blocks with block parameters, alloc/free of slots
   │  ssa                  ─────────  Compile/Ssa.lean            (milestone 7)
   ▼
 Cfg.Unit  (block memory, SSA form)   the same unit, temporaries renamed, new block parameters;
   │                                  proved: refines the input (Ssa.correct), and is in SSA form
   │                                  (construct_ssa, SSA.md 3.5) when its floating temporaries
   │                                  already are: they are not renamed, so each needs at most one
   │                                  definition site, dominating its reachable uses (FloatSsa,
   │                                  SSA.md 3.4)
   │   ┊ [milestone 8: optimisations, all Cfg → Cfg]
   │  (memory bridge: same program,   Bridge/*                    (lane C)
   │   blocks → flat bytes)
   ▼
 Cfg.Unit  (flat memory, layout FL)   ── target a parameter below (D8, with its limits) ──
   │  B.select   (B = x64)  ────────  Backend/X64/Select.lean     (lane D)
   ▼
 Mx.Unit                              x86-64 operations over virtual registers, flags fused
   │  B.emit, first Regalloc.unit: ─  Backend/X64/Regalloc.lean   (milestone 7)
   │  colour, rename to the colours
   ▼
 Mx.Unit  (allocated)                 the same unit over colours: one vreg per colour
   │  then Destruct.unit:  ─────────  Backend/X64/Destruct.lean   (milestone 7)
   │  block parameters to moves
   ▼
 Mx.Unit  (prepared)                  no block parameters (the two passes are X64.prepare)
   │  then X64.emit: place,     ────  Backend/X64/{Place,Emit}    (lane E)
   │  frames, calls, sequences, asm check
   ▼
 Obj                                  the compiler's output, with the asm library's checked
                                      program and its sections as sized Kraken directives
                                      (see `Obj`, Backend/X64/Obj.lean, and `Obj.toObject`,
                                      the theorems' `Object`)
   │  print (trusted) → as → ld   ──  Driver                      (lane F)
   ▼
 linked ELF ──ELF reader──▶ RawImage ──LinkCheck.check L R──▶ accepted or lean-cc fails
```

`Compile.compileUnit o p = compileWith Backend.x64 o p`
(`VerifiedCC/Compile/X64.lean`; `compileWith` is in
`VerifiedCC/Compile/Pipeline.lean`) is the compiler; the main
theorems are about `compileObj o p = (compileUnit o p).map
Obj.toObject` (`Compile/X64.lean`, and `scripts/main-compiler.txt`).

### Decisions

* **D1. Every semantics is an open semantics of a list of units.** The C
  semantics is defined for linked units (`C.Linked`, `C.openLTS L E`),
  with calls between units internal and silent. Every intermediate
  semantics (`Lc`, `Cfg` over blocks, `Cfg` over flat memory, `Mx`) has
  the same shape: a list of units, the same events (`C.Event`), the
  environment as the rest of the process. Each pass is per unit, so its
  simulation is stated for `units.mapM pass`, and separate compilation
  composes by `Refines.trans` once `Chain.refines` connects the linked
  states and the passes' premises (`Main/Compose.lean`). Foreign
  components are always the environment.
* **D2. `Lc` and `Cfg` (block memory) reuse the C semantics' values and
  memory** (`C.Val`, `C.Mem`, `C.Mem.Load`, `C.Mem.PtrAdd`, …) and its
  symbol resolution, so lowering and linearisation need no memory
  injection (see their relations, `Lower.Rel` and `Linearise.Rel`). Every
  automatic object stays a block until the memory bridge; promoting
  slots to temporaries is a milestone-8 optimisation on `Cfg`, with its
  own proof (PLAN.md lists "promotion of stack slots to registers" among
  the optimisations).
* **D3. The memory bridge sits at `Cfg`.** It is the refinement between
  two semantics of the same `Cfg` program: blocks with provenance, and
  flat bytes with a machine stack under a layout `FlatLayout`. Everything
  above it (lowering, SSA, the provenance-based optimisations of
  milestone 8) works in the C memory model, where moving or removing an
  allocation is justified; everything below it works on addresses. The
  layout is a parameter of the flat semantics and of `Mx`, proved for
  every well-formed layout, and instantiated by the layout emission
  produces (the spike's `L.overhead = out.frame`, generalised).
* **D4. Flags are not `Mx` state.** Every flag consumer is fused with
  its producer (`Mx.Instr.setcc`, `Mx.Term.br`), so no flag is live
  across an `Mx` instruction: the "live flags" part of rule composition
  (PLAN.md, *Instruction selection*) holds by construction, and each
  emitted sequence may clobber flags.
* **D5. Only `lower` rejects.** It decides the source predicates first
  and returns `CompileError.rejected` with every reason. `linearise` and
  `select` are total functions with no error type. `emit` has five
  internal-error branches (see `emit`, `Backend/X64/Emit.lean`): the asm
  library's checker rejects the program, the unit fails `unitChecks`, a
  section labels a common symbol (`commLabelFree`), a symbol is defined
  twice, or a function has a dynamic-stack instruction (the interim
  `Emit.NoDynForms`, docs/design/VLA.md section 10, rows 4a and 5). None is reached on the totality domain,
  with `Opts.TagOk` of the unit's options (`Emit.total'`, with its
  premises discharged in `Main.total_intake`).
* **D6. Backward simulations throughout** (`Sem.BSim`, then
  `BSim.refines`), as in the spike: the C side is nondeterministic
  (evaluation order, addresses, the environment), so a forward simulation
  would need determinism that does not hold. Each pass's relation is
  indexed by a measure that decreases when the target steps and the
  source stutters.
* **D7. One event type at the target.** The X64 lifting emits the
  spike's events (`Spike.Event`: 64-bit arguments, reads and writes). The
  C semantics' events carry ABI-width values and the environment's
  allocations, frees, `exit` and `abort` (`C.Event`). Lane G adds
  `Target/X64/Open.lean`: the same `X64.Step` for the unit's instructions,
  with boundary steps labelled by a target event type of its own,
  `Abi.X64Event` (calls in and out and returns, each carrying the
  machine data, `MachineData`: the general-purpose and vector
  registers, the modelled status flags, the direction flag, the FS and GS
  bases and the data memory, but not the program counter;
  a call out also carries the stack's top, which bounds its stack
  arguments, and a call in carries the stack's bottom and the geometric
  upper bound `Open.bound`, the end of a pending call out's return slot
  or the stack's top; the environment's operations, `exit`, `abort`; and
  one `mem` event for each instruction that makes data accesses, none
  for one with an empty access list), which the statements relate to
  `C.Event` blocks through the ABI relation (`Abi.EvMatch`, `RefinesBy`)
  rather than by equality: the relation, not the event, reads the
  arguments and results from the machine data (`Abi.AbiMatch`). The spike's lifting and theorems
  stay as milestone-2 evidence. This is a trusted-base change
  (`needs-human-review`).
* **D8. The target is a parameter below `Cfg`** (`Backend.Backend`,
  `VerifiedCC/Backend/Target.lean`): a machine language, the premise
  its selection takes of the middle end's output (`ready`, decided;
  x86-64's is `ShapeExtra.check`, and the pipeline's
  `Compile.checkLinearised B` checks it), a total selection, an
  emission, an artifact, and since milestone 13's R3 the C-level target
  the lowering is at (`cTarget`). Above `Cfg` only the lowering is
  parameterised by the target, and the passes are not target-independent
  either: the intake checks the unit's target name (`Slice.targetName`,
  `x86_64-linux`), the slice hard-codes x86-64 Linux for its
  target-dependent calculations and takes the layouts recorded in the
  AST as they are (docs/TRUST.md: the target-parametric refinement and safety statements have no general premise that the recorded `sizeof` and layouts agree with the profile; `WellTyped`, a premise of `TotalWTStatement`, recomputes retained `sizeof` values, and the intake compares some layouts, such as a member's alignment), the
  lowering takes the back end's C-level target (`Backend.cTarget`,
  `lowerFor B.cTarget`, milestone 13's R3; x86-64's is
  `Target.x86_64_linux`), while `checkLowered`'s typing facts are
  x86-64's, and
  the target enters through the frontend's data layout
  (`LeanCFrontend.Target`) and the flat layout's stack convention. The
  checks between the passes are fixed too: `progExtra`'s slot alignment
  (positive and dividing 16) is x86-64's frame's, and `compileWith B`
  checks it before `B.select`, whatever `B` is (`Compile/Pipeline.lean`),
  so a backend could not receive a unit it refuses, and the flat layout
  bounds the stack's top by the source's address bound
  (`FlatLayout.WF.top`, `C.Mem.addrBound`), which excludes, for example,
  an AArch64 stack above `2^47`. What `Backend`
  supplies today is its selection premise, the selection, the emission
  and the artifact below `Cfg`; a second target needs the intake's
  target check, the lowering's target and that check made parameters
  too.

## 2. Intermediate languages (skeleton in this commit)

| Module | Contents |
|---|---|
| `IR/Types.lean` | `Bits`, `Sty` (integers with width and signedness, pointers, binary32 and binary64 floating values), `Temp t` (typed by index), `SlotId`/`SlotDecl`, `SymRef`, `Sig`, `Label` |
| `IR/Expr.lean` | `Expr t`: temporaries, constants (bit patterns, representable by construction), integer operators at one type (C's, with their undefined cases), shifts, comparisons, conversions, symbol and slot addresses, null |
| `IR/Instr.lean` | `Instr`: `set`, `load`, `store`, `init` (an initialisation, `Mem.Initialise`), `ptrAdd`, `ptrCmp`, `ptrDiff`, `ptrToInt`, `intToPtr`, `ptrTruth`, `copy`, `call`, `farith`, `fconv`, `vload` and `vstore` (a volatile access: each successful one emits its `.vol` event, a failed one steps silently to `.wrong`; `IR/Instr/Sem.lean` `VolInstrStep`, the flat `FAct.vinstr`; the lowering emits none yet; selection lowers each by its fixed rule, `Rules.vloadRule` or `vstoreRule`, proved by `Proof/Select/Vol.lean`'s `item_vol`); each maps to rules of the C semantics (`IR/Instr/Sem.lean`'s table: `copy`, for one, to `Red.memcpy` and `Red.memcpyZero`) |
| `IR/Pos.lean` | `LinePos` (presumed file and line), `BlockPos`, `PosTable`: the source positions each function of `Lc`, `Cfg` and `Mx` carries (`Func.pos`, `Func.declPos`), which no semantics reads (milestone 11, D1b1) |
| `IR/Lc.lean` | `Lc.Stmt` (`instr`, `seq`, `ite`, `block`, `loop`, `exit n`, `scope`, `ret`), `Func`, `Global`, `FuncDecl`, `Unit` |
| `IR/Cfg.lean` | `Cfg.Inst` (`op`, `alloc`, `free`), `Edge`, `Term`, `Block` (with parameters), `Func`, `Unit` |
| `Bridge/Layout.lean` | `FrameLayout`, `FlatLayout` |
| `Backend/X64/Mx.lean` | `Mx.VReg`, `Addr`, `Opnd`, `Instr` (flags fused, fixed-register instructions as pseudo-instructions), `Term`, `Block`, `Func`, `Unit` |
| `Backend/X64/Alloc.lean` | `Loc`, `Assignment`, `Assignment.Valid`, `spillAll` (the milestone-3 allocator, kept for tests; real) |
| `Backend/X64/Place.lean` | `place`, `place_valid` (milestone 7: colours by spill weight into the allocatable callee-saved registers, the rest to spill slots; real) |
| `Backend/X64/Obj.lean` | `Obj` (checked asm program + model sections + symbol definitions), `Obj.component` (real) |
| `Compile/Error.lean` | `CompileError` (`rejected`, `internal`), `Opts` (`unitTag`) |
| `Compile/{Lower,Linearise}.lean`, `Backend/X64/{Select,Emit}.lean` | the passes (in the skeleton, signatures with placeholder bodies; now the lanes' real bodies, see below) |
| `Backend/Target.lean`, `Backend/X64.lean`, `Compile/Pipeline.lean`, `Compile/X64.lean` | `Backend`, `x64`, `compileWith` (`Pipeline`), `compileUnit` (`X64`) |

Restricted by construction (PLAN.md, *Typed intermediate languages*):
an ill-typed operand is unrepresentable (`Expr t`, `Temp t`); pointer
operations exist only as instructions, so the memory model sees each;
`Mx` has no flags, no pointer operations and no physical registers; an
oversized frame offset or immediate is representable and has a general
lowering, so no bound on it is a premise (a symbolic operand is not a
frame offset: a `call` or RIP-relative `lea` of `label + k` keeps a
fixed 32-bit field, which GNU `as` can refuse where it resolves the
displacement itself, as for a local label in the same section, and
which is the linker's where it emits a relocation; docs/TRUST.md). Not structural, and so stated:
`Cfg.Ok` (see its definition, `IR/Cfg/Check.lean`; milestone 7 adds
`Cfg.Ssa`), selection's additional `ShapeExtra` (section 3.4), `Mx.Ok`
likewise, `FlatLayout.WF`, `Assignment.Valid`. The pipeline checks some
of them between passes (`Compile.checkLowered`,
`Compile.checkLinearised`: see them), and the composition proves what
it uses of the others (see `Chain.refines` and `Main.total_intake`; SSA
form is `construct_ssa`'s, with its own premises).

The passes now have their lanes' real bodies, and the driver compiles
every C input through `compileUnit` (section 3.6); the milestone-1
placeholder backend is removed.

## 3. The passes

For each: input → output, the simulation relation, the proof shape, and
totality. "Target" and "source" are the pass's own (the pass's output is
the target of its simulation).

### 3.1 Lowering (lane A): `lower : Ast.Program → Except CompileError Lc.Unit`

* **What it does.** Decides the intake, `sourceCheck`
  (`Compile/Lower.lean`): it rejects with every reason of `Slice.check`,
  `Bounds.check` (below) and `Names.check`, and, if there is none, is an
  internal error unless `Typed.check` and `Scoped.check` pass; it
  accepts exactly the units of `Intake ∧ Bounds ∧ Names`
  (`Main.sourceCheck_ok_iff`). After a successful intake: picks one evaluation order per
  full expression (left to right, a call's arguments before the call);
  flattens each full expression into instructions on fresh temporaries;
  `&&`, `||`, `?:` into `ite`; conversions to `Expr.conv` or no-ops;
  pointer arithmetic to `ptrAdd` with the element size; `while`/`do`/
  `for`/`break`/`continue` to `block`/`loop`/`exit`; each C block's
  automatic objects to a `scope`; parameters to slots; the frontend's
  initialisers kept as `DataItem`s; internal-linkage symbols marked.
  Structurally recursive over the AST.
* **Semantics** (`IR/Lc/Sem.lean`, lane A): `Lc.lts (us : List Lc.Unit)
  (E : C.EnvSpec) : LTS (Lc.State × List C.Event) C.Event` (a state and
  the trace so far, which the contracts see), open, with `C.Mem`, the C
  semantics' `CallStep`-style internal and external calls (`ToAbiList`,
  `ExposeClosure`, `extCall`), its returns (`retInternal`, `retOut`), and
  environment rules of its own that correspond to C's (`Lc.Step.extRet`
  and the rest), over C's relations on the environment's operations
  (`Mem.EnvOps`, `Mem.EnvBadOps`), with its own `Lc.EnvViolation`: from related states, an environment response that is an `Lc` violation is a C violation, and a response that `Lc` takes as an ordinary step may be a C violation when a check only C makes fails (a library clause, or a value of the C type, such as a `_Bool` result of 2), which the proof maps to C's `envBad`; of the contract checks it
  keeps only the top-level caller's, since a response or call that a
  library clause forbids is C's undefined behaviour or environment
  violation, which every `Lc` behaviour extending C's trace to that
  point refines (`Beh.Improves`: C's trace up to the undefined step, or
  up to and including the offending response, is a prefix of the `Lc`
  one; the proof matches it by C's `envBad` or `callUB`). The
  symbols of `us` are those of the C units in the same order, so the
  startup memory is the same `C.InitMem`.
* **Symbol numbering (one order for the whole chain).** Block `i` of
  every startup memory is symbol `i` of `C.Linked.syms`: for each unit in
  order, its globals in the frontend's order, then its functions
  (declarations and definitions mixed) in the frontend's order, keeping
  only definitions and the declarations the unit uses (`usedSyms`), each
  symbol at its first occurrence (`dedup` of `unitSyms`). `Lc` carries
  this order from the C units (lane A), and `Cfg` keeps `Lc`'s (lane B:
  `Cfg.syms` must not renumber, e.g. globals, then declared, then
  defined functions), so the passes' statements start from the same
  `m₀` (see `Lower.CorrectStatement` for its premises on `m₀`, among
  them `C.StartupOK`); the passes' state relations are
  `Lower.Rel` and `Linearise.Rel` (see them). The bridge (lane C) and
  emission (lane E) map symbols to addresses by name, so they do not
  depend on the order.
* **Relation.** `Lower.Rel` (`Proof/Lower/Rel.lean`): see it.
* **Proof shape.** A `BSim` of `Lc.lts lcs E` against the C semantics
  (`Proof.Lower.bsimAt`, `Proof/Lower/StmtAt.lean`, at the flag `true`
  in `Proof/Lower/Final.lean`; see its premises), from
  which `Lower.correct` (`Proof/Lower/Final.lean`) proves
  `Lower.CorrectStatement` (`Proof/Lower/Statement.lean`: see it for
  the premises and the `Refines`). Each Lc step is matched as
  `BSim.step` allows (see it); the C steps of an expression reduce the
  corresponding nodes in the chosen order (`Plug` admits it). Where C
  has undefined behaviour the Lc program need not (unsequenced conflicts,
  `NoConflict`/`WriteClash`, indeterminate uses that Lc copies): the
  `SilentBad` disjunct. Also lane A: progress, that the C execution is
  never stuck, for the no-stuck theorem *(proved, `Proof/Progress/*`)*:
  `C.progress_units` takes `Typed`, `Scoped`
  (`VerifiedCCSpec/Frontend/Scoped.lean`), `IncomingOK` and `MemResOK` of
  each unit and the startup premise `InitMemUpTo`, and excludes `.stuck` from the initial state
  `(.wait [] m₀, [])`, for the units linked at `Target.x86_64_linux`
  with any profile for each unit (the units' own, `srcOf`'s, in the
  theorems), in `openLTS`; see the statement.
  `InSlice` alone is not enough (`ScopeTests.checkGap`: an `InSlice` AST
  with an unbound local). `Scoped` follows from `Typed` and `InSlice`
  (`WellTyped.scoped_of_typed`), and both from
  `WellTyped Target.x86_64_linux p` and `InSlice p`
  (`WellTyped.typed_of`, `WellTyped.scoped_of_wt`, `Proof/WellTyped/`).
* **Totality.** `Lower.total` *(proved, `Proof/Lower/Total.lean`)*, at
  either value of the lowering's flag `fl`:
  `Slice.InSliceAt fl p → Frontend.Bounds p → Frontend.Names p →
  Frontend.TypedAt fl p → Progress.Scoped p → ∃ q, lowerAt fl p = .ok q ∧ Lc.Ok q`.
  At `true` these are `Slice.InSlice`, `Frontend.Typed` and `lower`
  (`Proof.Lower.lowerAt_true`; the pins `Slice.check := checkAt true`
  and `Typed.check := checkAt true` since #692's S3b): the floats slice
  (docs/design/FLOATS.md). `false` is the integer slice.
  `Frontend.Typed` is a decidable predicate on the AST (see its
  definition), and `WellTyped Target.x86_64_linux p → Slice.InSlice p →
  Frontend.Typed p` is `WellTyped.typed_of`; `Typed` is about the AST,
  never about the lowering's result.
  The pinned frontend's `WellTyped` does not check the alignment
  recorded for each global (`GlobalVar.align`), so every global's
  recorded alignment, declarations included, used or not, being a
  positive power of two (C17 6.2.8p4) is not a `Typed` fact but the
  source restriction
  `Bounds.alignPow2` (`bounds.align`, PR 21's fourth review: an unused
  declaration of alignment 3 passed `checkWellTyped`, `Slice`, `Bounds`
  and `Names` and was an internal error); the startup memory needs it
  (`C.InitBlock.objEnv`, `Main/StartMem.lean`). The totality theorem
  against the frontend's judgement is stated as
  `Main.TotalWTStatement`, proved (`Main.compile_total_wt`, from
  `WellTyped ∧ InSlice → Typed ∧ Scoped`, issue #28).
* **Lane A decisions (milestone 3).** *`_Bool` loads:* the first
  slice's lowering had no `_Bool` type. Now, on x86-64 Linux, `styOf?` lowers `_Bool` to
  an unsigned byte with no explicit check: in the C semantics' model a
  `_Bool` read of a determinate byte other than 0 or 1 has no value
  (`C.Mem.Decode.bool`; C17 6.2.6.1p5), and the Lc byte load refines
  the C load: see `Proof.Lower.step_loadBool`. *C steps that load and
  then compute in one step* (a compound assignment through a pointer
  with a signed overflow, and the like): the Lc instruction rules stay
  the shared `IR.instrSem` (lanes B to D use them unchanged), and
  `Lower.correct` uses C-side lemmas about `C.Step`, in `Proof/Lower/`,
  that commit the reveal choice of the combined step's load before its
  arithmetic, so the Lc load followed by the Lc arithmetic matches one C
  step or its undefined behaviour. Mirroring C's combined steps in Lc
  was rejected because it would change the shared rules. The plan as
  first written did not work (lane A3, see *Open points*): the C step
  chose the load's reveal existentially, so the C program could have no
  undefined behaviour where the Lc code had some. Resolved: see
  `RedUB.placed` and `CombinedLoadUB` (`Proof/CStep/SimCombined.lean`;
  proved by `combinedLoadUB`, `Proof/CStep/Placed.lean`), and
  `Lower.correct` is proved.
* **`Bounds`** (new, `VerifiedCCSpec/Frontend/Bounds.lean`; see
  `Frontend.Bounds` and `Bounds.check`, the definition): the first
  slice's implementation limits, among them at most 22 INTEGER and
  eight SSE parameters of the function types it checks (the slice
  passes the first six INTEGER arguments in the integer argument
  registers and the rest in eightbytes on the stack, where `AbiMatch`'s
  `ArgsAt` and `ArgsInAt` place them; the emitter places SSE ones in
  `%xmm0`-`%xmm7`, and since #692's S3b the shipped intake admits
  `float` and `double`, so a definition such as `int f(double x)` is
  accepted, with `x` in `%xmm0`; a direct call of a variadic function is bounded to 22 INTEGER arguments,
  the seventh on in the stack, and eight SSE ones, by `Slice.checkVaArgs` and
  `Typed.callArity` instead, docs/design/ABI-MATCH.md §4; a definition's
  prologue loads its stack parameters at their widths), size limits on the globals it checks, and
  power-of-two global alignments (above).
  Frame sizes and frame-offset displacements have a general lowering;
  a symbolic displacement keeps a fixed 32-bit field, whose range is
  the assembler's where it resolves the displacement (section 2) and
  otherwise a premise on the link (symbol distances).

### 3.2 Linearisation (lane B): `linearise : Lc.Unit → Cfg.Unit`

* **What it does.** One `Cfg` block per straight-line run; `ite` →
  `branch`; `loop` → back edge; `exit n` → one `free` of the slots of
  every scope it leaves (innermost first; none if it leaves none), then
  a `jump` to the continuation of the `n+1`-th enclosing construct;
  `scope ss s` → `alloc ss`, `s`, `free ss` where it falls through; `ret`
  with no `free` (the `Cfg` return ends every live instance, as C's does).
  No block parameters. Structurally recursive. The unit's symbol list
  (`Lc.Unit.syms`, C's per-unit order) is copied to `Cfg.Unit.syms`, and
  `Cfg.syms` deduplicates it across units as `C.Linked.syms` does, so
  `Cfg.syms (us.map linearise) = Lc.syms us` (`Linearise.syms_linearise`).
* **Semantics** (`IR/Cfg/Sem.lean`, lane B): `Cfg.ltsWith R gs E` for
  instruction rules `R`; `Cfg.lts gs E = Cfg.ltsWith IR.instrSem gs E`
  (`IR/Cfg/Lts.lean`), lane A's rules, which `Lc` uses too. Edges
  transfer their arguments to the target block's parameters
  simultaneously. `free ss` removes each live instance of `ss` from the
  activation's live list once (`Cfg.eraseEach`), which on fresh
  allocations is the same as removing every occurrence; the flat
  semantics (lane C) mirrors it.
* **Statement** (`Proof/Linearise/Correct.lean`, proved):

  ```lean
  theorem Linearise.correct (us : List Lc.Unit) (E : C.EnvSpec) (hok : ∀ U ∈ us, Lc.Ok U)
      (hds : ∀ U ∈ us, U.DynScoped) (m₀ : C.Mem) :
      Refines (Cfg.lts (us.map linearise) E) (.wait [] m₀, []) (Lc.lts us E) (.wait [] m₀, [])
  ```

  For the composition (`Chain.refines`) this adds the premises
  `∀ U ∈ lcs, Lc.Ok U` and `∀ U ∈ lcs, U.DynScoped` (the latter from
  `Proof.Lower.lower_dynScoped`, the lowering making no dynamic
  statement until milestone 9's PR 3), since Theorem 2 has no `Accepted` premise (see
  `RefinesAt` for its premises). The composition takes it from the
  pipeline's check (`Compile.checkLowered`, through `checkLowered_ok`
  and `compileUnit_ok`); independently, `lower p = .ok q → Lc.Ok q` is
  `Proof.Lower.lower_lcOk` (`Proof/Lower/LinChecks.lean`).
* **Relation** (`Proof/Linearise/Sim.lean`, `Linearise.Rel`). Equal
  memories; the `Cfg` activation is the `Lc` one (`cact`: same unit,
  linearised function, slot instances and temporaries), and its live
  list holds the instances of the dynamic slots on the stack and, in
  order, those of the open scopes of the `Lc` continuation
  (`Lc.Cont.scopes`, the `alloca` blocks last; `LR`); the `Cfg` code is what `go` produced
  for the `Lc` statement and continuation (`SI`, `KI`, in
  `Proof/Linearise/Static.lean`), and is the rest of a block of the
  function (`Suffix`); call-stack frames correspond in the same way. The
  `Lc` steps the code does not take (entering `seq`, `block`, `loop`,
  falling out of `seq`/`block`, an `exit` that leaves no scope) are
  matched by induction on the size of the statement and continuation
  (`catchup`, `retnorm`); the index is 1 at a bare jump and 0 otherwise,
  bounding the one `Cfg` step with no `Lc` step (a jump in front of an
  `if` arm or after an `exit`'s `free`). No fuel.
  Every `Cfg` step from a related state reaches a related state (where
  `Lc` goes wrong first, the step goes wrong or the environment breaks
  its contract, related to themselves), so every reachable state is
  related (`Linearise.reach`).
* **Facts for the later passes** (proved). `Linearise.ok : Lc.Ok q →
  Cfg.Ok (linearise q)` (`Proof/Linearise/Corresp.lean`).
  `Linearise.freshAllocs : (∀ U ∈ us, Lc.Ok U) → ∀ E m₀,
  Bridge.FreshAllocs' (us.map linearise) E m₀`
  (`Proof/Linearise/Fresh.lean`): an `alloc ss` of the linearised code
  allocates distinct slots, none with a live instance. From `reach`, an
  `alloc ss` is a scope of the body under the related enclosing scopes,
  its slots none of theirs nor a parameter (`StmtOK`), and the live
  instances are those of the enclosing scopes and the parameters (`KI`);
  and in every reachable state distinct slots have distinct instances,
  all below the memory's next block (`SV`, a property of the block
  semantics alone).
* **Totality.** `Linearise.ok_of_pre` (proved): `Linearise.Pre q → Cfg.Ok
  (linearise q)`, and with lane A's `pre_of_ok`, `Lc.Ok q → Cfg.Ok
  (linearise q)`; `Cfg.check` decides `Cfg.Ok` (`check_iff`).

### 3.3 The memory bridge (lane C)

* **Two semantics of one `Cfg` program.** `Cfg.lts gs E` (blocks) and
  `Cfg.flatLTS gs FL` (`IR/Cfg/Flat.lean`): flat bytes, one machine stack
  growing down from `Image.top`, globals at `FL.symAddr`, each
  activation's frame at the frame base `B` (the spike's `frameBase`)
  with slot `s` at `B - off s`, the rest of the frame reserved, values
  bit patterns of their type's width (`Sty.width`, `FTemps`), pointer
  operations as integer operations, `alloc` and
  `free` without effect on bytes, the environment's accesses checked
  against the reserved regions (the spike's `EnvBadAccess`,
  `envTop`, `StackReserved`). While it has control the environment may
  change its share of the stack (`Flat.EnvFree`: the free stack below
  its stack pointer and every pending call's argument window, outside
  its live allocations) and the bytes private to it (`Flat.Scribble`, `FlatLayout.Private`: as `Target.Open.Private`,
  bytes below the profile's `privBound` outside the stack and the
  profile's `excl` bytes below it (on x86-64 the canonical bytes and 16), outside
  every symbol's extent and outside the environment's live allocations,
  which every state records, `FAct.heap` and the heap of a wait state,
  `Flat.heapAfter`); its output and input do not touch memory. It calls
  a function at its address (`C.Event.callIn fa`: `Cfg.findByAddr`, the
  function whose symbol `FL.symAddr` puts at `fa`, as `Cfg.CallInTarget`
  is the function block revealed at `fa`), and during a pending
  external call it may make operations and keep control
  (`FStep.envStep`, as `Cfg.Step.envStep`) or compute silently for ever
  (`FStep.envIdle`, as `Cfg.Step.envIdle`, whatever the contract's
  `diverge`). A program store
  writes only bytes known to be writable (`Cfg.writableB`): the stack,
  the extent of an object the units define or declare that is not
  read-only, and the environment's live allocations outside the units'
  symbols; a store to any other byte (foreign read-only data, padding
  inside the units' read-only data, code) is `wrong`, as the machine may
  fault there. The block side agrees (a store needs a live writable
  block); the bridge has to show a defined block store's bytes
  `writableB` (slots in the stack, symbols' objects, the environment's
  allocations in the flat heap, `HeapInv`). An initialisation
  (`Instr.init`, lane A8) has exactly a store's flat semantics
  (`FAct.instr`) and a store's tile (`selInstr`). This is sound because
  the lowering emits `init` only for automatic objects (locals and
  parameters, `const` ones included), and an automatic object is a
  stack slot in the compiled image, writable in `Cfg.flatLTS` and `Mx`.
  The shared rule `InstrStep.init` makes this explicit: the initialised
  object must be the current instance of a slot of the activation
  (`X.slot s = some b`), so an `init` of a read-only global, which the
  flat machine would refuse, is undefined in `Lc` and `Cfg` too; the
  bridge places such a slot in the frame (`ActRel.slotLive`,
  `ActRel.slotAt`). Otherwise the block semantics tells `init` from `store` only on read-only
  objects, where `init` is defined (`Mem.Initialise`) and `store` is
  undefined, so the flat store semantics refines the block `init` on
  every target the lowering produces. A `ret
  none` of a non-`void` function returns any bits of the type (the
  source's `.void`, `Cfg.ToAbiRet.missing`). The flat semantics has no `EnvSpec`: the
  environment's contracts are not checked there, as on the machine;
  contract violations are `envBad` on the block side, which `Improves`
  permits. The flat semantics has its own boundary checks: the
  violations `Cfg.EnvWrong` defines are `envWrong`, also `envBad` (see
  it).
* **Relation** (generalising `Spike/Bridge/Invariant.lean`): a target
  address map `TA : BlockId → Option Nat` putting each block where the
  flat machine keeps it (globals at their symbol's address, a slot
  instance at its frame offset in its activation's frame, an
  environment-allocated object where the environment said, a function at
  its code address); `Inv`: every revealed block at its `TA` address,
  `TA` a consistent placement (`C.Mem.Consistent`) satisfying every
  recorded comparison (the spike's `Inv.cons`), live blocks disjoint and
  outside the reserved bytes; values related (`int v` of type
  `.int w s` ↔ `BitVec.ofInt w v`; `ptr (blk b off)` ↔ `TA b + off`;
  `undef` ↔ any; `mixed bs` ↔ its bytes); live bytes related byte by
  byte (pointer fragments ↔ the address's bytes); frames related as
  `ContRel`/`PadOK` relate them in the spike.
* **Generalisations over the spike** (MEMORY-SPIKE.md lists what is
  fixed): per-block alignment; read-only objects; function blocks;
  environment allocation and free (`EnvOp.alloc`/`free`) and objects the
  environment owns; chunks of every width and signedness; static slot
  offsets instead of objects carved by `scope`; several units and linked
  globals; `exit`, `abort` and the environment's silent step; ABI-width
  event values.
* **Statement.** `Bridge.Correct gs E` (`Bridge/Correct.lean`): for
  every `FL` with `FL.WF gs` whose profile's address bound is within the
  C memory's (`FL.prof.addrBound ≤ C.Mem.addrBound`; the profile,
  `Bridge.FlatProfile`, is docs/design/AARCH64.md's R6, and x86-64's has
  the C bound itself) and initial memories with
  `Bridge.InitRel (genvOf gs) gs FL m₀ f₀`, in an environment whose image area
  covers the layout's memory of the units and every symbol's extent
  (`ImageAreaOK gs E FL`: `E.imageArea`, the addresses at which the
  environment never allocates, contains `Owned` (the profile's `excl` bytes
  below the stack, 16 on x86-64, the units' initialized objects and their functions) and the
  extents of the symbols they declare; an executable's linked footprint
  also reserves the whole stack, a shared object's, of the stack, only
  the 16 bytes below it, `Open.footprint`),
  for units with `ProgOk gs`, `FuncSymsUnique gs` and
  `FreshAllocs' gs E m₀`,
  `Refines (Cfg.flatLTS gs FL) (Cfg.flatInit FL f₀) (Cfg.lts gs E)
  (.wait [] m₀, [])` (`Cfg.lts` carries the trace so far, which the
  contracts read). `Bridge.correct` (`Bridge/Main.lean`) proves it with
  no further premise. The former gap `EnvAllocOwnedBad` (an environment
  allocation over the units' memory or a symbol's extent, which the
  flat machine rejects or treats as not writable by the program, and
  which the C semantics allowed since it knows no layout and no stack) is
  closed by the block semantics: such an allocation meets the image's
  area (`ImageAreaOK`), which the environment's forbidden area
  (`C.EnvSpec.area`) contains, so the operation, if reached after
  permitted operations, is bad (`Mem.EnvBadOps.allocBad`); whether the response is then the
  environment's violation is `Cfg.EnvViolation`'s (the counterpart of
  `C.EnvViolation`). The forbidden area also has the stack each call in
  progress holds after the trace (`C.ActiveCall.Holds`). Theorem 2
  takes `E` with `E.imageArea` covering the loaded image's footprint
  (`Open.footprint`), so `ImageAreaOK` is discharged from the link
  layout (`Main.imageAreaOK_of_footprint`, with `SymsInFootprint` from
  `Proof.Emit.symsInFootprint_of`: see their premises). The former
  gaps `IdleAllowed` and `CallInNamesUnambiguous` are closed by the
  block semantics (`Step.envIdle`, unconditional since PR 21's second
  review; the call in at an address,
  `CallInTarget`, which the layout gives one function, `findByAddr`).
  `FreshAllocs'` held of linearised units
  (`Linearise.freshAllocs`) and was kept by SSA (`Ssa.freshAllocs`, see
  its premises), so it was discharged at composition for the post-SSA
  units (the route before milestone 8's PR 1b-ii-a; it is now discharged
  for the units after the passes, `middles`, by
  `Proof.Opt.freshAllocs_of_slotDisc` from `Opt.Pre.slots`,
  docs/design/OPT.md, section 2.2). Its
  invariant records the environment's live allocations in the flat
  heap, outside every symbol's extent, and keeps every other live object
  in the stack or a symbol's extent, every writable one writable in the
  flat machine (`HeapInv`), so no live object is private to the
  environment, its unlisted changes (`Flat.Scribble`) keep the memory
  relation, and a store the source makes is one the flat machine allows
  (`Cfg.writableB`, `HeapInv.writable`).
  `Bridge.init` (`Bridge/Start.lean`) proves
  `InitRel`, under the same agreement of the bounds, from a start memory (`StartMem`: its blocks are of their
  symbols' sizes, an object block is an object of the units (C11
  6.2.7p2), and none is the environment's allocation) and a data image
  (`DataImage`: the loaded bytes are C's initial bytes), parametric in
  the image. The flat memory must map the stack, not the 16 bytes below
  it (`InitInv.stackMapped`, `StackMapped`): those are the start of the
  loader's unmapped guard (`X64.Loaded.guard`, `Open.Boundary.guard`), so
  with that bound no loaded image had a startup relation (tests
  `Bridge/InitTests.lean`; the 16 bytes stay free of blocks and owned,
  `Clear`, `Owned`). The startup relation of a loaded image is proved:
  `Main.bridgeInit_of_pieces` (`Main/Start.lean`; see its statement for
  its premises and result) from three pieces that `Main.chain`
  supplies. The relation is asked only under `StartupOK`: an
  initialiser out of its object (`int a[2]; int *p = a + 3;`) has no flat
  counterpart and the program is undefined from startup.
* **Totality.** Nothing to compute: the bridge changes no program.

### 3.4 Instruction selection (lane D): `selectFor o : Cfg.Unit → Mx.Unit`

(Since milestone 8's PR 1a the pipeline's selector is `selectFor o`,
`selectWith (rulesFor o) (cmpBrFor o)` for the unit's options `o`:
`select`, with `Rules.opt` and compare-and-branch (OPT.md section 3.3,
*B3*, since PR 2b-i), at every nonzero level, and neither at `-O0`.)

* **What it does.** Each temporary becomes one virtual register, each
  block parameter an `Mx` block parameter, slots are kept. Each `Cfg`
  instruction at each type has a baseline tile: integer operators at
  their width (signed overflow is undefined in `Cfg`, so the wrapping
  machine operation refines it), division as `Mx.div` (undefined cases
  of `Cfg` are where the hardware faults), shifts as `Mx.shift` (the
  hardware masks; in range wherever `Cfg` is defined), comparisons as
  `setcc` (the compare and its test in one instruction), branches as
  `br .ne` on the condition's value against zero (in the baseline a
  comparison condition is first materialised by `setcc`; in
  compare-and-branch mode, at every level but `-O0`, a branch on a
  comparison is one `br` on the comparison's own condition,
  `Select.cmpBranchK`: OPT.md section 3.3, *B3*), conversions as `movx`/`mov`, pointer
  operations as integer ones, slot addresses as `lea` of `Base.slot`,
  symbol addresses as `lea` of `Base.sym`, `alloc`/`free` as nothing,
  calls as `Mx.call`. Total by exhaustive matching (every signature has
  a case); milestone 7 turned the
  expression and straight-line instruction tiles into the baseline
  rules of the rule DSL, each carrying `RuleSound`. Branches, the other
  terminators, calls, `alloc`/`free` and the volatile accesses are instead fixed lowerings
  (`FixedRule`: a lowering, no pattern and no `RuleSound`), proved in
  the selection simulation itself. Tiling terminates by a
  separate proof: `Select.selExpr` is well-founded on `sizeOf e`, as a
  matched hole binds a smaller expression (`Pick.hole_lt`). Exhaustive
  matching makes the selector total but is not the coverage check: that
  is `Backend/X64/RulesTests.lean`, where `sigs_complete_expr`,
  `sigs_complete_instr`, `sigs_complete_inst` and `sigs_complete_term`
  show every IR node has a signature in `Sigs.all`, `coverage` that every table
  signature has a baseline rule whose pattern covers it with no side
  condition (`sideFree`: the unconditional fallback), and
  `fixed_coverage` that every fixed signature has a fixed rule. Every
  signature is lowered (the refused ones are gone since S2b2a of #692);
  the selector is total. The volatile accesses (`vload`, `vstore`)
  are not table signatures but fixed ones (`FSig.vload`, `FSig.vstore`;
  volatile part (c)'s c-1b-ii): their fixed rules compute the address
  (a symbol or slot directly, otherwise into a register) and the
  stored value with the ordinary tiles, then make the one access, so
  no tile, optional or baseline, matches, fuses or merges one.
  Until #692's S3b the `fltFree_*` lemmas tied the floating operations'
  table signatures to the lowering's invariant at the flag off
  (`exprFltFree`, `instrFltFree`); the lowering takes the floats slice
  since, and both are gone. The check before selection
  (`checkLinearised`, `ShapeExtra.check`) has no floating condition since
  S3a.
* **Rules** (milestone 7, docs/design/SSA.md 6). Each tile is a rule
  (`Backend/X64/Rules.lean`): a pattern, its straight-line `Mx` code and
  its proofs (`RuleSound` against `Mx.exec`, the scratch discipline, the
  slots and symbols it names, non-empty code for an instruction). The
  baseline is one rule per typed signature of the table
  (`Rules.baselineFor`, `Rules/Baseline.lean`) and one fixed rule per
  call, lifetime, terminator and volatile access signature
  (`Rules.fixedFor`). The tiler
  (`Select.selExpr`) is maximal munch over a list of optional rules,
  then the baseline; `select` runs the optional rules `Rules.opt`
  (`Rules/Opt.lean`: a constant or scaled `ptrAdd` offset, a constant
  left operand; SSA.md 6.3, *As implemented (PR 6c)*).
  `Select.correct_with` proves selection correct for any list of
  optional rules, with no premise on the list (the rules carry their
  proofs; the units' premises are `Select.correct`'s, below); `Backend/X64/RulesTests.lean`
  checks signature completeness and coverage. The floating operations
  have baseline rules over `Mx`'s floating instructions (`fbin`,
  `fneg`, `fcvt`, `itof`, `ftoi`, `fsetcc`, `ftest`; docs/design/FLOATS.md
  section 9), which emission takes (`SCtx.instr`, proved in
  `Proof/Emit/SeqFlt.lean`); a floating constant is the exception, an
  immediate of its bits with no instruction.
  Calls and returns at a floating type are fixed signatures: a floating
  argument or result is recorded as SSE (`Mx.Arg.flt`, the call's
  result class), and a return's class is the function's result type's.
  Until S3a of #692 the pipeline refused all of them before selection
  (`FuncExtra.fltFree`); `Select.correct` covers them since. Until S2b2b,
  emission refused them too: a call with a floating argument or result (`callArgsOk`), and a
  function whose own signature has a floating parameter or result
  (`unitChecks`' signature check). S2b2b passes floating arguments in
  `%xmm0`-`%xmm7` and a floating result in `%xmm0`.
* **Semantics** (`Backend/X64/Mx/Sem.lean`, lane D): `Mx.lts ms FL`, over
  the same flat memory and layout as `Cfg.flatLTS`, virtual registers
  holding 64-bit values, the same events (a volatile access, `vload`
  or `vstore`, is run by `Mx.vexec`, not `exec`, its volatile access
  (the load's read of its address, the store's write of it; a store's
  memory source is an ordinary read before it) of exactly its width,
  and on success its step, `Step.vol`, is labelled with its `.vol` event,
  a failed one's, `Step.volWrong`, silent, to `.wrong`;
  selection emits them by their fixed rules) and environment steps
  (including the private bytes, the record of live allocations, the call
  in by address, `Mx.findByAddr`, and `envStep`), and the same writable
  bytes (`Mx.writable`, equal to `Cfg.writableB` for selected units).
  The environment's responses differ: `Mx.EnvResp` protects none of
  the units' memory from allocation, while `Cfg.EnvResp` refuses an
  allocation over `Cfg.Owned`. Selection's proof maps each `Mx`
  response's operations to flat ones that are permitted or bad
  (`resp_widen`, `Proof/Select/Correct.lean`); `Cfg.EnvWrong` is the
  premise of the flat violation step (`Cfg.FStep.envWrong`), and
  `Cfg.FStep`'s other rules give the permitted responses.
  The stack the environment may use while it has control is a parameter,
  `Mx.EnvStack`: the bytes it may change unlisted and where it may call
  in. Every refinement of the compiler chain (selection, allocation,
  destruction, emission) instantiates it with `Mx.EnvStack.windows FL` (its calls in
  at or below `envTop`), the free
  stack below the wait state's bound and the pending calls' argument
  windows, outside the live allocations, as the flat semantics has it; the
  schematic `Mx.lts ms FL` in this document means that instance (#645
  plans another for the library profile).
* **Relation.** Same memory, same stack and frames; each virtual
  register holds its temporary's flat value (its low bits, at the
  temporary's width); positions related tile by tile; index = the `Mx`
  instructions left in the current tile.
* **Statement.** `Select.correct_units O` *(proved, `Proof/Select/Correct.lean`)*:
  for units with `∀ g ∈ gs, Cfg.Ok g ∧ ShapeExtra g`, `FL.WF gs`, and an
  `f₀` that maps the stack `[FL.stackLo, FL.top)` (`InitRel`'s
  `stackMapped`), `Refines (Mx.lts (selUnits O gs) FL) (Mx.init FL f₀)
  (Cfg.flatLTS gs FL) (Cfg.flatInit FL f₀)`, where `selUnits O gs` selects
  unit `u` with the optional rules and compare-and-branch mode `O u`. Since milestone 8's PR 1a the
  pipeline selects each unit with its own options' rules (`selectFor o` =
  `selectWith (rulesFor o) (cmpBrFor o)`: `[]` and off at `-O0`,
  `Rules.opt` and on otherwise), so the chain uses
  `O u = (rulesFor, cmpBrFor)` of unit `u`'s options. Its specialisations:
  `correct_per` (pairs of options and units), `correct_pairs` (pairs of
  rule lists and modes, and units), and, for one list `opt` and mode `cb`
  for every unit, `correct_with opt cb` over `gs.map (selectWith opt cb)`
  and `Select.correct` (`opt = Rules.opt`, `cb = true`, `gs.map select`). And `Select.slots`:
  selection keeps every function's slots and signature. `ShapeExtra`
  (decided by `ShapeExtra.check`, which the pipeline runs) is, with
  `Cfg.Ok`, the per-unit premise of `Select.correct`; totality reaches `Shape`
  from both (`Shape.of_ok`, below). See `ShapeExtra` and `FuncExtra`
  (`Proof/Select/Ok.lean`) for its fields (`blockParams`, `slotRefs`,
  `names`, and `funcs`, each function's `FuncExtra`: `insts`, `terms` and
  `params`). The selected entry block zeroes the
  registers of the temporaries live at the entry but the temp entry
  parameter (`Cfg.Func.resParam`; the flat semantics starts every other
  temporary at zero and that one at the first argument, `FTemps.start`;
  `Mx` registers hold anything), moves the first argument's register
  into the temp entry parameter's (`resMov`), then stores the other
  arguments to their slots; the relation covers only the function's
  temporaries, and holds of a flat state that agrees with the
  semantics' on the live ones (SSA.md 5.4, *As implemented*).
* **Totality.** `Select.ok_of_cfgOk` *(proved, `Proof/Select/Ok.lean`)*:
  `Cfg.Ok g → ShapeExtra g → (selectWith opt cb g).Ok`, for every rule list
  `opt` and mode `cb` (`select` is `selectWith Rules.opt true`), through `Select.ok`, which
  takes `Shape g` (`Shape.of_ok`). `Cfg.Ok` alone is not enough: see
  `ShapeExtra` and `selectWith`.

### 3.5 Assignment and emission (lane E): `emit : Opts → Mx.Unit → (Mx.Func → Assignment) → Except CompileError Obj`

* **What it does.** For each function and its assignment (`spillAll`
  in milestone 3: every virtual register its own spill slot; from
  milestone 7, `place` on the allocated unit's colours: the heaviest in
  the allocatable callee-saved registers, saved by the prologue and
  restored by each return, the rest in spill slots): the frame
  (`Frame.ofFunc`, the backend's layout: slots at their offsets, spill
  slots, the return address at `B - 8`, `B` being the caller's `rsp` at
  its `call`, and, in a protected frame only (`Frame.ofFunc f a true`;
  emission builds only unprotected frames today, and milestone 11's P2b1
  wires protection into it), the stack protector's canary at `[B - 16, B - 8)`, above
  every slot; `frameOf`, the flat semantics' view of its size and slot
  offsets, projects the unprotected frame; size, which
  counts the return address, a multiple of 16, so that `rsp = B - size`
  is aligned at calls); the prologue (grow the stack, probing each new page as the
  spike does, so exhaustion faults in the guard by a stack access); each
  `Mx` instruction as a fixed Kraken sequence through scratch registers;
  each block's parallel moves for its edge arguments; System V calls
  (`rdi`…`r9`, `rax`, the stack aligned, callee-saved registers
  untouched or saved); epilogue and `ret`. Symbols: external names as
  is, internal-linkage symbols and local labels qualified by
  `Opts.unitTag` (distinct labels across a link, LINKING.md). Data from
  the `DataItem`s. Then the asm library's `Program` (sections, symbols,
  `.size`, alignment) and the model (`ObjSection`s of sized Kraken
  directives with the encoder's sizes), and the asm library's
  `Program.check`, then `unitChecks`, `commLabelFree`, distinct
  definitions and the interim `Emit.NoDynForms`, each
  failure an internal error (see `emit` and decision D5;
  `checkCodeModel .nonPic` is not run: see *Open points*). The frame and call sequences move to the asm
  library's proved frames and calls when they are on its `main`
  (kim-em/lean-verified-asm#5); until then they are this lane's, in
  `Backend/X64/Frame.lean`, and `Emit.funcItems` (`Backend/X64/Emit.lean`)
  also knows their shape. When the function is within the CFI limits
  (`cfiFits`) it splits the emitted code at the prologue and at each
  epilogue to interleave the CFI (`prologueCfi`, `epilogueCfi`,
  `withEpilogues`); otherwise it emits the code without CFI. So the
  switch touches both files.
* **Relation** (generalising `Spike/CodegenProof/Sim.lean`): at each
  `Mx` instruction boundary (`BodyAt`) `rsp` is the flat stack pointer, each
  virtual register's value is at its location (`Assignment.loc`), the
  machine's mapped data bytes are the flat memory's except the frame's
  own bytes (spill slots, saved registers), the `pc` is the address of
  the instruction's sequence, the callee-saved registers and the
  pending boundary crossings (`ctl`) are related as in the spike. At a
  function's entry (`EntryAt`) the parameters are where the call put
  them, before the prologue stores them into their homes; just after a
  call returns or a volatile load's access (`ContAt`) the result, if the
  instruction has a destination, is in `rax` (or `%xmm0`), its home
  still to be written by `callRet`, every other home current. The index
  bounds the target steps left to complete the current source step (for
  a `vload`, up to its read).
  When the source's `vexec` succeeds, a volatile access's sequence
  makes one machine access for its volatile access, of its width at the
  operand's address (when it fails, the source goes wrong first): a `vstore` is
  a `store`'s sequence (its final write), a `vload` a memory `mov`'s
  (its read, then the zero extension and the move to the destination's
  home). The step of that access is labelled with it (`Open.memLabel`,
  access-exact), so it matches the `.vol` event (`Abi.AccsMatch.vol`);
  the sequence's other accesses (a store's memory source, the homes'
  reads and writes, spill slots) are ordinary, labelled steps that match
  no source event, erasable as every ordinary access is while the
  volatile ranges are empty (`volRanges = []`, until c-1c). The source
  checks a store's memory source as the ordinary read it is
  (`Mx.vexec` reads it under `Mx.ordReserved`), so one that touches a
  volatile byte of the layout (`FlatLayout.vols`) goes wrong in `Mx`.
  The access instruction is labelled (`volLabel`, just before it in
  `SCtx.instrAt`'s code for the instruction's block position, which
  every body proof runs through `SCtx.bodyFrom`), and the unit's table
  of volatile accesses (`Obj.vols`) lists that label with the access's
  kind and width: the table has one entry per `Mx.vload` and `Mx.vstore`,
  at its volatile read or final write, in code order (`unitVols`,
  `emit_vols_eq`), and each entry labels its access instruction
  (`emit_vols`).
  `Proof/Emit/OpenAccess.lean` (one access per load or store directive,
  when its bytes do not wrap past `2 ^ 64`, as the loaded image's mapped
  bytes ensure; `ev_accessAt`), `SimVol.lean`
  (`simAt_body_last`: a quiet prefix, the labelled access's instruction,
  then any suffix, as a `vload`'s `callRet`) and `SimMem.lean`
  (`simAt_vstore`, `simAt_vload`). A `vload`'s tail after its access
  runs as a call's return does: `Placement.callPre` covers the access,
  `callRet` the tail, and `ContAt`'s site (`ContSite`) is a call or a
  `vload`, so the tail is `cont_reach`'s (`SimEntry.lean`).
* **Statements.** `Emit.correct` (`EmitCorrectStatement`,
  Proof/Emit/Correct.lean; proved, `emitCorrect` in Proof/Emit/Gaps.lean):
  for every assignment `al` valid for each function of the units, if
  `emit` succeeds on every unit (giving `objs`), every unit is `Mx.Ok`
  (a separate premise: emission's success does not imply it), there is
  one option per unit, one base list per object and one base per section
  of each object (a link alone does not ensure this: `Obj.component`
  drops a section with no base), the foreign components are foreign,
  the placed objects link with them into `L` under the profile `prof`
  (`Link.link … envRet prof = .ok L`), `Open.LinkLoaded L st F s₀ prof`,
  and the interface matches the units (`IfaceMx`), then
  `RefinesBy (Abi.EvMatch ⟨Open.addrNat L, []⟩) (Open.lts (Open.image L
  st F)) (Open.init s₀) (Mx.lts ms FL …) (Mx.init FL (flatOf s₀))` (up to
  the ABI event relation, with no volatile ranges: a machine `.mem`
  label's accesses match a block of source `.vol` events in order,
  possibly empty, as each ordinary access is erased; the simulation
  erases every ordinary access and chooses the one-event match,
  `AccsMatch.vol`, at a successful `vload` or `vstore`) with
  `FL := Emit.layout L objs st`, for every profile `prof`; the
  layout's well-formedness is not part of it. `Emit.data` (our data bytes are the `DataItem`s'
  encodings at `L`'s addresses); `Assignment.Valid (spillAll f)` and
  `Assignment.Valid (place f)` (`place_valid`).
* **Totality.** `Emit.total'` (Proof/Emit/TotalText.lean): from the
  checker's specification on emission's fragment (`CheckSpec`),
  `Mx.Ok m → NamesOk' o m → unitChecks m (emitUnit o m al).sections =
  true → Emit.NoDynForms m → ∃ o', emit o m al = .ok o'`, for every assignment `al` (the
  pipeline uses `place` on the allocated unit). `Mx.Ok` alone is not
  enough: `unitChecks` refuses, whatever the assignment, a unit that
  emission's call sequences cannot carry: a function or declaration
  with more than 22 INTEGER or 8 SSE parameters (`Emit.regsFit`; 7 and
  22 INTEGER parameters emit, 23 are refused), or a call with more such
  operands (`Emit.callArgsOk`). `Main.total_intake` discharges these premises for the
  compiler's own pipeline.

### 3.6 Output, linking and the linked-image check (lane F)

The driver compiles each `.c` input (`frontend → compileUnit`,
`Driver/Main.lean` and `Driver/CUnit.lean`, with a unit tag from the
file's resolved path, `CUnit.tagOf`, so that `a/io.c` and `b/io.c`
differ, made distinct within one invocation by `CUnit.uniqueTag`), prints `Obj.asm` with the asm library's
printer (trusted), assembles with `as` and links with the host linker,
in link order. A unit outside the slice (the intake, or
`CompileError.rejected`) gets its reasons and exit status 1. Then, on
the linked executable of a freestanding link (`-nostdlib`, which the
driver links statically without PIE, with its own startup code): an ELF reader (`Target/Elf.lean`) produces a `RawImage`; the
placement of each of our sections is read from its start label
(`ObjSection.start`, a local symbol kept in the symbol table); the
foreign components are the image's other sections and symbols, opaque
(`Link.opaquePiece`), with the arity of each foreign function our units
call taken from our declarations (`ImageCheck.protoOf`: its counts of
INTEGER-class and SSE parameters and its result's class; for a variadic
prototype, of its fixed parameters, not a call's arguments); `Link.link` gives `L`, and
`LinkCheck.check L R` must pass, or `lean-cc` fails (PLAN.md, *Testing*,
item 6). An independent disassembler (`objdump`) is compared with the
asm library's decoder on our code. `check_initMem` and the code checks
discharge the parts of `LinkLoaded` that are about the image's bytes;
what remains (the loader maps the sections as `RawImage.dataByte` says,
the stack and guard) is in `docs/TRUST.md`. A link with the host C
library is linked with eager binding, a PIE or not as gcc links by
default or the user asks (`-Wl,-z,now -Wl,--emit-relocs` and no `-pie`
or `-no-pie` of the driver's, `Driver.hostLinkArgs`,
`CheckImage.dynLinkFlags`; docs/design/CODE-MODELS.md)
and checked by the dynamic reader (lane D; the dynamic loader's
assumptions are in `docs/TRUST.md`). In a hosted executable's link, a
static or lazily bound link by the effective linker options (the
user's `-static`, or `-z lazy` as the last binding option) is outside
the check (`Driver.uncheckedReason`; a freestanding `-nostdlib` link,
which the driver links `-static` itself, is checked), and a final
link checks nothing when it has no lean-cc unit to check: no C compiled
in the invocation and no unit record in its inputs
(`Driver.uncheckedFinalNote`); or, after the earlier checks (a
freestanding link's `main` check, `CLinkCheck.mainProblem`, refuses
first; and a link that seems to have discarded every unit it includes
is refused, `ImageCheck.allDiscarded`), a link that includes none of the
recorded units (an archive of lean-cc's units of which it took no
member), or whose kept units have no code or data (a kept unit whose
only definitions are common symbols is not one of these: its commons
are checked, through the link's evidence, docs/design/COMMON-EVIDENCE.md). In each such executable link
the driver notes on standard error that the check was not run, or
refuses the link under `-fvcc-require-image-check`; a `-shared` link
refuses each of these cases, and static and lazy links, outright (any
`-z lazy`, even one a later `-z now` overrides, which an executable's
link treats as eager, `Driver.sharedRefusal`)
(docs/DRIVER.md, *Shared objects*) (the note is a temporary deviation from PLAN.md,
*Testing* item 6, recorded in `docs/TRUST.md`, *The linked-image check
in the driver*, which lists the cases). The placeholder backend
(`Skeleton/Backend.lean`) and the hand-built fixture ASTs
(`Skeleton/Fixture.lean`, `Skeleton/Ast.lean`, `--fixture=`) are removed:
the fixtures compile from their `.c` sources.

## 4. The main theorems (milestone 3)

**As stated (lane G).** The statements are in `VerifiedCCSpec/Correctness.lean`
as definitions (`TotalStatement`, `RefinesStatement`,
`NoStuckStatement`, `SafeStatement`), proved from the lanes' lemmas: `Chain`
(`Main/Compose.lean`) for refinement, no-stuck and safety (for any
schedule whose passes meet the contract); for totality (proved
for any schedule whose passes meet the contract and x86-64's
`Opt.X64Keeps`: docs/design/OPT.md, section 2.4), `total_of_passes` (`Main/Compose.lean`) with the link
conjunct from `Links.total_of_compiles`, combined in `Main/Total.lean`
(`Main.total_intake`), and the `WellTyped` instance in
`Main/Theorems.lean`; the proved theorems are in `Main/Theorems.lean` (`scripts/main-proved.txt`). They differ from the sketch below in these points:
the units are a `List (Opts × Ast.Program)` (each unit with its options,
so no unit can be left out of the compilation by a short `opts`); each
statement quantifies the link's profile `prof : Link.Profile` (an
executable or a shared object, CODE-MODELS.md section 10) and passes it
to its link premises (and the three semantic statements to their load
premise; totality has none, and passes `prof` to `ForeignFor` and
`Link.link`); the
link premise is `LinkedFrom compile units bases foreign envRet L prof`, for
the compiler `compile : Compiler` the statement is applied to (`bases`
one per object, foreign components marked foreign), and the proved
instance is `LinkedFrom compileObj …` (`compileObj` is `compileUnit`
with the compiler-side fields forgotten; `Main.linkedFromObj_of` turns
it into the proofs' `LinkedFromObj` over `compileUnit`); the target
is `Open.lts (Open.image L st F)` from `Open.init s₀`, where
`S := srcAt T units foreign` is the resolved source (`srcJ T units`
with the units' commons that a foreign regular definition overrides
rewritten to retained declarations, `C.Linked.overrideCommons`) and `F := Open.ifaceOf S (units.map (·.1.unitTag))` its interface (in the
target-parametric `RefinesAt` and `SafeAt`, of which the statements are
the instances at `Target.x86_64_linux`); the source premise is `S.WF`
under `Open.LinkLoaded … prof` (`Link.LinkLoaded` and the boundary's
addresses); the conclusions are stated through the boundary relation
`abiRel F L st` (`Abi.EvMatch`), not on equal traces: refinement's
is `RefinesBy (abiRel …)`; no-stuck's, for every target behaviour, a
source behaviour it improves (`ImprovesBy (abiRel …)`) that is not
stuck; safety's, a source behaviour that the target's matches
(`SameBy`), or an environment violation (`envBad`) after a matched
prefix, or a stack-exhaustion fault after a chopped one; `ArityAgrees` is gone, since the
boundary relation reads arguments at the C event's widths
(`Abi.AbiMatch`), though the link model's arity gates remain until
ABI-MATCH's PR C3 (`LinkError.noArity`, `Linked.wfErrors`, mirrored by
`ForeignFor.arity` and `hasArity`); and `Accepted` is a
parameter of `TotalStatement`, proved at two instances:
`TotalIntakeStatement` (`Intake p ∧ Bounds p ∧ Names p`,
`Main.compile_total`) and `TotalWTStatement` (`WellTyped
Target.x86_64_linux p ∧ InSlice p ∧ Bounds p ∧ Names p`,
`Main.compile_total_wt`). The source's
initial state is one of `ImageStart units S L s₀`'s (`∃ c₀, ImageStart
units S L s₀ c₀ ∧ …`: for a startup memory `m` of `S`, `C.InitMem`,
that matches the loaded image, `ImageMem`, the waiting state
`(.wait [] (pin units S L m), [])` of its pinned form (the image's
placement recorded), or undefined behaviour from startup if that form's
initialisers are not defined; so the safety premise asks
safety of the image-matching starts only;
…`): the open C semantics' states carry the trace so far (`State × List
Event`), so a startup memory `m₀` gives `(.wait [] m₀, [])`, and a unit
whose static initialisers are undefined (`¬ C.StartupOK`) starts in
undefined behaviour; the target keeps no trace. Theorem 2' assumes the
intake predicate `Main.Intake` of each unit (`Slice.InSlice ∧
Frontend.Typed ∧ Proof.Progress.Scoped`), under which lane A proves
progress (`C.progress_units`); the safe-program corollary assumes `Safe`
from every image-matching initial state (`ImageStart units S L s₀`). The pipeline checks between
passes (`Compile.checkLowered`: `Typed`, `Scoped`, `Lc.Ok`;
`Compile.checkLinearised`, after milestone 9's second prune,
`Cfg.prune`: the back end's `ready`, for x86-64 lane D's `ShapeExtra`,
then the bridge's `progExtra`, then the dynamic slots' discipline,
`DynOk.checkUnit`), internal errors that correctness assumes and totality owes
(`total_of_passes`, docs/COMPLETENESS.md rows 6 to 9a). The
whole-program corollary is not stated yet: see *Open points*.

In `VerifiedCCSpec/Correctness.lean` (lane G), stated over the trusted definitions
only (`C.openLTS`, `C.closedLTS`, `C.InitMem`, `C.Linked.WF`,
`C.EnvSpec`, `Open.lts`, `Link.link`, `Link.LinkLoaded`, `Sem.Refines`,
`Sem.Behaves`, `Beh.Improves`, `Slice.InSlice`, `Bounds`, the
frontend's `WellTyped`) and the compiler (`compileUnit`). With

```lean
/-- The source program of a list of units. -/
def srcOf (units : List Ast.Program) : C.Linked := { target := Target.x86_64_linux, units }

/-- The totality premises, as first sketched (the proved instances are
`TotalIntakeStatement` and `TotalWTStatement`, above, which also take
`Names`). -/
structure Accepted (p : Ast.Program) : Prop where
  wellTyped : WellTyped p          -- lean-c-frontend, milestones 5 and 6
  slice : Slice.InSlice p
  bounds : Bounds p

/-- A foreign component's functions take, in the target lifting, the
number of arguments our units declare them with. -/
def ArityAgrees (S : C.Linked) (c : Link.Component) : Prop :=
  ∀ d ∈ c.defs, d.func = true → ∀ n, S.declArity d.name = some n → d.arity = some n
```

**Theorem 1 (totality).** (Proved for any schedule whose passes meet
the contract and x86-64's `Opt.X64Keeps`: docs/design/OPT.md, section
2.4.) `TotalStatement` (`VerifiedCCSpec/Correctness.lean`),
in outline, with `units : List (Opts × Ast.Program)` (tagged units) and
`Main.srcOf T units` the C program of their sources at the C-level
target `T` (not the `srcOf` of plain programs above):

```lean
(∀ o p, o.TagOk → Accepted p → ∃ obj, compile o p = .ok obj) ∧
∀ units, (∀ u ∈ units, u.1.TagOk ∧ Accepted u.2) → (units.map (·.1.unitTag)).Nodup →
  (Main.srcOf Target.x86_64_linux units).WF → ∃ objs, units.mapM (fun u => compile u.1 u.2) = .ok objs ∧
    (∀ n ∈ definedNames units, ∃ o ∈ objs, ∃ d ∈ o.defs, d.name = n ∧ d.weak = false ∧
      (d.func = true ↔ n ∈ definedFuns units)) ∧
    (∀ o ∈ objs, ∀ d ∈ o.defs, d.name ∈ definedNames units) ∧
    ∀ prof bases foreign envRet, Placed objs bases foreign → ForeignFor units foreign envRet prof →
      ∃ L, Link.link (placedComps objs bases ++ foreign) envRet prof = .ok L ∧
        ∀ n, n ∈ L.exported ↔ n ∈ definedFuns units
```

The second conjunct, *the objects link*, is described below with its
premises (`ForeignFor`: what each check of `Link.link` asks of foreign
code; `Placed`: the layout).

The link's profile `prof` (an executable or a shared object) is
quantified, not fixed: the objects link at either.

The artifact is an `X64.Object` (`compileObj`; `compileUnit` returns
the `X64.Obj` wrapper with the compiler's own fields), whose `checked`
field is `asm.check.isEmpty = true`: the asm library's checker accepts
the in-memory program. The host assembler may still reject it (an
out-of-range displacement, docs/TRUST.md): that is outside Theorem 1,
one of the boundaries listed below.
When assembly succeeds, that the printer and the assembler encode the
program faithfully is trusted (docs/TRUST.md).
The toolchain failures are at their own boundaries (PLAN.md): the
assembler rejecting the printed program, driver I/O, unresolved foreign symbols (`Link.link`'s `undefinedRef`,
which the second conjunct excludes under `ForeignFor.defines`),
final placement (relocation ranges, checked by `LinkCheck`), host
limits.

**Theorem 2 (refinement, separate compilation with foreign components:
the primary form).** As first sketched; the statement is `RefinesAt`
(`VerifiedCCSpec/Correctness.lean`), which differs as *As stated*, above,
lists.

```lean
theorem compile_refines (E : C.EnvSpec)
    (units : List Ast.Program) (opts : List Opts) (objs : List X64.Obj)
    (hc : (opts.zip units).mapM (fun (o, p) => compileUnit o p) = .ok objs)
    (hwf : (srcOf units).WF)
    (bases : List (List Nat)) (foreign : List Link.Component)
    (hfor : ∀ c ∈ foreign, c.foreign = true ∧ ArityAgrees (srcOf units) c)
    (envRet : Label) (L : Link.Linked)
    (hl : Link.link ((objs.zip bases).map (fun (o, b) => o.component b) ++ foreign) envRet = .ok L)
    (st : Link.Linked.Stack) (s₀ : MachineState) (hld : Link.LinkLoaded L st s₀) :
    ∃ m₀, C.InitMem (srcOf units) m₀ ∧
      Sem.Refines (Open.lts (L.toImage st) (srcOf units)) (.wait s₀ [])
                  (C.openLTS (srcOf units) E) (.wait [] m₀)
```

Reading: every behaviour of the loaded linked image is either a
behaviour of the linked C units in an environment that keeps the
contracts `E`, or extends a trace prefix after which some source
execution reaches undefined behaviour or the environment breaks its
contract, or is a permitted stack-exhaustion fault after a source trace
prefix (`Beh.Improves`). The foreign components are the environment:
their ABI conformance (callee-saved registers, return to the pushed
address, the free stack) is the target lifting's, trusted
(TARGET-SEMANTICS.md); their behaviour is `E`, and a component that does
not meet `E` only makes the guarantee end at its violation. Calls between
our units, compiled separately, are Kraken calls in the image and
internal calls in `srcOf units`: neither trace has them. The link
premise `hl` contains the unit-tag distinctness (`duplicateLabel`) and
symbol resolution; `hwf` is the source's linking condition
(`C.Linked.WF`: among its fields, at most one definition of each symbol
and compatible types of its declarations), a premise on the link
configuration.
`E.imageArea` must contain the loaded image's footprint, a premise on
`E` of all three statements (decision 12, option a: `∀ x,
Open.footprint L st F x → E.imageArea x`, with `F` the interface of
the resolved source above; the footprint is
the stack with the 16 bytes below it (for a shared object,
`Link.Linked.profile`, the 16 bytes alone), the `.text` hull, our pieces of
every kind and the symbol table's objects, `Target/X64/Open.lean`): the
theorems assume an environment that keeps its allocations out of our
image (`EnvSpec.imageArea`), and an allocation inside it is the
environment's violation. The composition discharges `ImageAreaOK` from
it (`Main.imageAreaOK_of_footprint`: the 16 bytes below the stack, in
either profile's footprint, and the units' symbols, by
`Proof.Emit.symsInFootprint_of`, from the link's placement
and the interface against the units, `IfaceMx`, integration round 3).

**Theorem 2' (no unexpected stuck states).** (Proved, as Theorem 2, for
any schedule whose passes meet the contract: docs/design/OPT.md,
sections 2.1 and 2.4.)
Under the premises of
Theorem 2 and, as sketched, `∀ p ∈ units, Slice.InSlice p` (as stated,
`NoStuckStatement` takes `Main.Intake` of each unit, which adds `Typed`
and `Scoped`: `ScopeTests.checkGap` checks an AST that is `InSlice`
but neither, whose unbound use has no C rule, `Red.localVar`;
and it starts from the same `ImageStart` state, `C.progress_units`
lifted to every start by `ProgressStatement.of_units`): the proof reuses refinement's `ImageStart` witness, and every
target behaviour is permitted by a source behaviour that is not
`.stuck` (the spike's `spike_no_stuck`), so a stuck target is possible
only after a prefix at which the source is `BadAfter`. Uses lane A's
`C.progress_units`.

**Corollary (safe programs).** If moreover `Sem.Safe (C.openLTS (srcOf
units) E) (.wait [] m₀)` for every `m₀` with `C.InitMem` (as stated,
`SafeStatement` asks safety of the image-matching starts only,
`ImageStart`, above), every target
behaviour is a source behaviour, or an `envBad` extension, or a
permitted fault after a source prefix.

**Corollary (whole program).** With the foreign components the C
library and the startup files, the closed target (`Open.closedLTS`:
the startup's call in at `main` is the silent `Open.CStep.boot`; the
return of that initial invocation, to an empty pending stack, is the
event `X64Event.mainExit n`, `Open.CStep.mainRet`, with the status from
`%eax`, after which the environment has control with exit processing
pending, while the return of a later environment call in to `main`, a
callback, is an ordinary `retOut` (a call of `main` from our own code
returns inside the units); on the source side the initial return becomes a call
of `exit`, `.extCall "exit" [r] sp`, `C.Closed`'s `mainRet`, when
`exit`'s contract precondition holds after the return (it reads the
caller's C edition, the history as `Event.eraseLog (m.histView log)`,
which keeps of each earlier return's snapshot the addresses in its
recorded mask, while the initial return from `main` contributes neither
a `retOut` to the history nor a new mask, the argument view and the shared-memory view, not only the
status; C17 5.1.2.2.3p1), and is
undefined otherwise, `mainRetUB`, with no event to match; the ABI relation
matches the call with `mainExit`, leaving `sp` free; lane G) refines
`C.closedLTS (srcOf units) E` from `.start m₀ args`, where `args` are
the arguments the target was started with (`ProgArgs.OK`), placed in
the source memory as the startup placed them on the target (`ArgsMem`:
the same bytes, the same addresses, revealed to the environment). The
arguments must match even for `main(void)`: the environment can observe
them (glibc's `program_invocation_name`, library contracts during
`exit`). Proposed, not stated or proved: it also needs the C
library's contracts as a restriction of the target's responses (see
*Open points*, on the whole-program corollary); then, from Theorem 2 by a lemma that closing both sides
preserves refinement, and one that adding the matching argument blocks
to both startup memories preserves it. Theorem 2 starts from an
`InitMem` memory, which the memory with the arguments is not (the
arguments, even none, allocate blocks and advance the clock), so the
closed start needs either an argument-aware startup relation in the
open statement or this second lemma.

`scripts/main-proved.txt` lists the proved theorems (`compile_refines`,
`compile_no_stuck`, `compile_safe`, `compile_total` and
`compile_total_wt`, module `Main.Theorems`) with their statements,
`scripts/main-statements.txt` the tracked statements, and
`scripts/main-theorems.txt` keeps the spike's three (see
`docs/design/HYGIENE.md` for what a change to a tracked statement
requires).

### How they compose

With `lcs = lower <$> units`, `ls = linearise <$> lcs`, `gs = ssa <$> (prune <$> ls)`
(the middle end, `Compile.middle`), `rs` the passes' outputs at each unit's level, `gs₁ = middles os lcs = rs.map prune` (the units
after each unit's level's passes and the prune, `Compile.middleAt`; milestone 8, PR
1b-ii-a: the selection, bridge and emission facts are stated over
`gs₁`), `ms = selUnits (rulesOf os) gs₁`
(each unit `u` selected with the rules of its own options, `rulesFor` of
`os[u]`, `os = units.map (·.1)`; before milestone 8's PR 1a, `select <$> gs`), the allocated, destructed units `as = prepare <$> ms` (`prepare =
Destruct.unit ∘ Regalloc.unit`), `objs = emit …` of `as` (the components
of `hc`; `compileWith` unfolds to them, the back end's `emit` allocating
and destructing first), `FL = Emit.layout L objs st` and
`f₀ = flatOf s₀`:

```
Open.lts (Open.image L st (ifaceOf …))  ⊑  Mx.lts as FL     Emit.correct     (E, up to the ABI event relation)
Mx.lts as FL                    ⊑  Mx.lts ms FL             Destruct.correct, then
                                                            Alloc.correct    (milestone 7)
Mx.lts ms FL                    ⊑  Cfg.flatLTS gs₁ FL       Select.correct_units (D)
Cfg.flatLTS gs₁ FL              ⊑  Cfg.lts gs₁ E            Bridge.correct   (C), FL.WF from Main.layout_wf
                                                            (Proof.Emit.layout_wf_of_gaps),
                                                            m₀ = pin … m, m from piece 1 (StartMemPiece);
                                                            InitRel of m₀ from Bridge.init
                                                            (Main.bridgeInit_of_pieces)
Cfg.lts gs₁ E                   ⊑  Cfg.lts rs E             Prune.prune_refines (milestone 9)
Cfg.lts rs E                    ⊑  Cfg.lts gs E             Opt.run_refines  (milestone 8)
Cfg.lts gs E                    ⊑  Cfg.lts (ls.map prune) E Ssa.correct      (milestone 7)
Cfg.lts (ls.map prune) E        ⊑  Cfg.lts ls E             Prune.prune_refines (milestone 9)
Cfg.lts ls E                    ⊑  Lc.lts lcs E             Linearise.correct (B)
Lc.lts lcs E                    ⊑  C.openLTS (srcOf units) E Lower.correct   (A)
```

the first a `RefinesBy` up to the ABI event relation (`Abi.EvMatch`,
`Proof/Emit/Correct.lean`), the others each a `Refines` from the related
initial states, chained by `Sem.Refines.trans` and composed with the
first. Theorem 2' adds `C.progress` to the source end, as
`spike_no_stuck` does; it and Theorem 2 are proved for any schedule
whose passes meet the contract. Totality's proof (for the units after
the passes, `middleAt`, so for any schedule whose passes meet the
contract and x86-64's `Opt.X64Keeps`: docs/design/OPT.md, section 2.4)
chains `Lower.total`, `Linearise.ok`
(with `Ssa.ssa_ok` and `Opt.run_pre`, and `Ssa.ssa_shapeExtra`,
`Ssa.ssa_progExtra` and `Opt.middleAt_x64` for
the checks after the middle end), `Select.ok` and `Emit.total` (of the allocated, destructed unit:
allocation and destruction keep `Mx.Ok`, the names and emission's checks
against given sections, `Proof/Alloc/Keep.lean`, `Proof/Destruct/Keep.lean`
and `Proof/Destruct/Names.lean`; the sections' own placeability,
`dirPlaceable`, is not carried over, since allocation changes the spill
offsets and destruction the code, and `Main.total_intake` proves it for
the emitted unit's sections from `Placeable.emitUnit_placeable'`). The composition lives in `Main/Compose.lean`
(lane G); each lemma's exact statement is fixed by the owning lane's
first PR and agreed with lane G before its proof starts.

## 5. What the spike contributes

| Spike | Milestone 3 |
|---|---|
| `Sem/Behaviour.lean` (`LTS`, `Beh`, `Refines`, `BSim`, `BSim.refines`, `Refines.trans`) | used by every pass, extended (now `VerifiedCCSpec/Sem/Behaviour.lean`: a `.trap` behaviour and `BSim.trap`, for `__builtin_trap`) |
| `Spike/Mem.lean` | already superseded by `C/Mem.lean` |
| `Spike/Lang.lean`, `ConstProp*` | replaced: the C semantics, `Lc`, `Cfg`; constant propagation returns as milestone-8 SCCP on `Cfg` |
| `Spike/Flat.lean` | its design promoted into `IR/Cfg/Flat.lean` (flat bytes, `frameBase`, reserved regions, `EnvMem`, `EnvSP`, `envTop`, ordered environment accesses), with static slot offsets |
| `Spike/Bridge/*` | the invariant's shape (`TA`, `Inv`, `StateRel`, `InitRel`, `ExportReach`, `Inv.cons`) promoted into `Bridge/*`; the memory lemmas (`Ops`, `Access`, `Ptr`, `Reserved`) ported to `C.Mem` |
| `Spike/Codegen.lean` | replaced by selection, assignment and emission; kept: `rsp` equals the flat stack pointer at instruction boundaries, a probe for each new stack extent, padding to 16 before calls, relative branch targets. Dropped: zeroing slots (C objects start indeterminate), the stubs for externals (linking puts foreign functions in the image) |
| `Spike/CodegenProof/*` | the Kraken toolkit (`Instr`, `Exec`, `Steps`, `Wp`, `Bytes`, `Guard`, `Exhaustion`, `Env`, `React`, `Diverge`, `Trace`, `Layout`, `Compile`'s `labels_of_compile`/`extent_of_compile`) generalised into `Proof/Emit/*`, as copies; the spike's files stay untouched |
| `Spike/EndToEnd.lean`, `LinkedSingle.lean` | milestone-2 evidence; `EndToEnd`'s theorems are still listed in `scripts/main-theorems.txt`, while the proved milestone-3 theorems are in `scripts/main-proved.txt` |
| `Target/X64/Machine.lean`, `Loaded.lean`, `Link.lean`, `LinkCheck.lean` | kept; `Target/X64/Open.lean` adds the boundary on top, with its own events (`Abi.X64Event`, related to `C.Event` by `Abi.EvMatch`; D7) |

## 6. Growth

* **Milestone 7 (SSA, proved allocator, rule-based selection),
  complete** (SSA.md, *Status*, lists what it leaves open). The
  design is `docs/design/SSA.md`: SSA construction as a `Cfg → Cfg`
  pass, the allocator as a proved renaming of `Mx` registers followed by
  a placement that is `Assignment.Valid`, destruction as an `Mx → Mx`
  pass after allocation, and selection from proved rules with a
  build-time coverage check. SSA.md section 10 lists the PRs and what
  each proves. The renaming and destruction are wired in:
  `Backend.x64.emit` runs `prepare` (`Regalloc.unit`, then
  `Destruct.unit`, `Backend/X64/Prepare.lean`) before emitting with
  `place`, which puts the heaviest colours in the allocatable
  callee-saved registers and the rest in spill slots, numbered densely
  by rank (a parallel copy's scratch colour is placed like any other);
  `Emit.correct` holds for every valid assignment (SSA.md section 5.6).
  SSA construction (`Compile.ssa`, SSA.md section 3) runs
  between `linearise` and `select`, and `checkLinearised` after it:
  `Proof.Ssa.correct` is a `Refines` on `Cfg.lts`, from the backward
  simulation `Proof.Ssa.bsim` (`Proof/Ssa/Correct.lean`), whose relation replays a
  certificate of renaming environments, proved consistent for every
  well-formed input with distinct block parameters; construction keeps
  `Cfg.Ok`, `ShapeExtra`, `progExtra` and the bridge's premises
  (`Proof/Ssa/Preserve.lean`, `Proof/Ssa/Fresh.lean`). SSA form is
  `Cfg.Ssa` (`IR/Cfg/Ssa.lean`), decided soundly by `Cfg.Ssa.check`.
  Destruction's proof (`Proof/Destruct/*`) is a `BSim` with
  an index under which the destructed code runs the sequentialised
  moves one per step and the source runs the edge at their end; the
  argument that the moves are the parallel copy is
  `Proof.Destruct.seq_spec`.
* **Milestone 8 (optimisations).** Each is `Cfg → Cfg` (or `Mx → Mx` for
  back-end ones), returning `noChange` or a proved result, or a result
  checked by a proved validator, and is proved against `Cfg`'s semantics
  over block memory (above the bridge), where provenance-based alias
  analysis, slot promotion and allocation removal are sound
  (MEMORY-SPIKE.md: lazily revealed addresses). The theorem chain gains
  one `Refines` per pass.
* **Milestone 13 (AArch64).** A second `Backend` with its own machine
  language, selection and emission, and its own target semantics; the
  theorems are stated per back end, and the chain above `Cfg` is shared.
* **Later language slices.** Floating values (the IR already has
  `Sty.flt`, binary32 and binary64; selection lowers the floating
  operations, calls and returns, proved since #692's S3a; the intake
  admits them since S3b, #878), volatile accesses as their own instructions, so the
  event correspondence is by construction (`vload` and `vstore`, a
  volatile lvalue's read and an assignment's store, are in the IR, its
  semantics and the memory bridge since volatile part (c)'s c-1a, and
  selection lowers them by fixed rules since c-1b-ii; the lowering to
  them and the target's volatile ranges are later stages; an automatic volatile object's initialisation, whose
  writes make events, the explicit ones by `C.Step.initVol` (through
  `Mem.Initialise`) and the implicit zeros by `C.Step.initZeroVol` (writing
  the bytes directly), neither through `Mem.Store`, so also into a `const`
  object, which `vstore`'s `Mem.Store` refuses, needs its own path in the
  lowering; a static one's bytes are installed at
  startup, with no event), aggregates lowered in `lower`
  with the shared classifier, and the varargs builtins in variadic
  definitions (the definitions are in the slice since varargs-defs PR
  1a; incoming stack parameters are in the slice since #755,
  `Bounds.maxParams` 22; calls of variadic functions since
  call-stack-args, with at most 22 INTEGER arguments, 16 of them on the
  stack, and 8 SSE ones, all in registers).

## 7. Work breakdown

Seven lanes. Each owns exactly the files listed (new files in its
directories included); `VerifiedCC.lean`'s import list is append-only by
any lane. Tests for a lane's modules are its own files. Changes to the
trusted base (`C/`, `Target/`, `docs/C-SEMANTICS.md`,
`docs/TARGET-SEMANTICS.md`, `docs/TRUST.md`, `VerifiedCCSpec/Correctness.lean`) go
through `needs-human-review` PRs.

**Lane A — Lowering and the C side.**
Owns `VerifiedCC/IR/Types.lean`, `IR/Expr.lean`, `IR/Instr.lean`,
`IR/Lc.lean`; new `IR/Expr/Sem.lean` (evaluation of `Expr` over `C.Val`),
`IR/Instr/Sem.lean` (instruction rules over `C.Mem`, shared with lane B),
`IR/Lc/Sem.lean`, `IR/Lc/SemTests.lean`; `Compile/Lower.lean`; new
`Frontend/Bounds.lean`, `Frontend/Typed.lean` (now in
`VerifiedCCSpec/Frontend/`); new `Proof/Lower/*`,
`Proof/Progress/*` and `Proof/CStep/*` (proofs only; no change to the C definitions).
Delivers `Lc.lts`, `Lc.Ok`, `Lower.correct`, `Lower.total`,
`C.progress` (and `C.progress_units`, which the composition uses).

**Lane B — The CFG language and linearisation.**
Owns `IR/Cfg.lean`; new `IR/Cfg/Sem.lean`, `IR/Cfg/Check.lean`,
`IR/Cfg/SemTests.lean`; `Compile/Linearise.lean`; new
`Proof/Linearise/*`. Delivers `Cfg.lts`, `Cfg.Ok`, `Cfg.check` and its
soundness, `Linearise.correct`, `Linearise.ok`.

**Lane C — The memory bridge.**
Owns `Bridge/Layout.lean` (and `FlatLayout.WF`); new `IR/Cfg/Flat.lean`,
`IR/Expr/Flat.lean` (flat evaluation of `Expr`, shared with lane D),
`Bridge/*.lean` (invariant, memory lemmas ported from `Spike/Bridge`,
`InitRel`, `init`, proof). Delivers `Cfg.flatLTS`, `FlatLayout.WF`,
`Bridge.InitRel`, `Bridge.correct`, `Bridge.init`.

**Lane D — Instruction selection.**
Owns `Backend/X64/Mx.lean`, `Backend/X64/Select.lean`; new
`Backend/X64/Mx/Sem.lean`, `Backend/X64/Mx/SemTests.lean`,
`Proof/Select/*`. Delivers `Mx.lts`, `Mx.Ok`, `select`,
`Select.correct`, `Select.slots`, `Select.ok` (and `Select.ok_of_cfgOk`,
from `Cfg.Ok` and `ShapeExtra`, which the composition uses).

**Lane E — Frames, calls and emission.**
Owns `Backend/X64/Alloc.lean`, `Backend/X64/Emit.lean`,
`Backend/X64/Obj.lean`, `Backend/X64.lean`; new `Backend/X64/Frame.lean`,
`Backend/X64/Seq.lean` (the Kraken sequence of each `Mx` instruction),
`Proof/Emit/*` (the generalised Kraken toolkit). Delivers `emit`,
`frameOf`, `Emit.layout`, `Assignment.Valid`, `Emit.correct`,
`Emit.data`, `Emit.total` (and `Emit.total'`, which the composition
uses).

**Lane F — Driver, output and the linked image.**
Owns `Driver/*`, `tests/run.sh`, `tests/fixtures/`, `tests/intake/`,
`tests/lean/DriverTests.lean`; new `Target/Elf.lean` (ELF reader to
`RawImage`), `Target/Foreign.lean` (placement from start labels, foreign
components from the image), the disassembler comparison (planned as
`scripts/disasm-compare.sh`; implemented in the driver's image check,
`Driver/CheckImage.lean`); extensions of
`Target/LinkCheck.lean` (trusted base); the removal of
`Skeleton/Backend.lean` and, once the fixtures compile from `.c`,
`Skeleton/Fixture.lean` and `Skeleton/Ast.lean`. Delivers `.c` → `.s` →
`.o` → linked executable through `compileUnit`, the check in the
delivery path, and the four-way gcc interop tests on the fixtures.

**Lane G — Statements, composition and hygiene.**
Owns `VerifiedCCSpec/Correctness.lean`, new `Main/Compose.lean`,
`Compile/Pipeline.lean`, `Compile/Error.lean`, `Backend/Target.lean`; new
`Target/X64/Open.lean` (D7) with its section of `docs/TARGET-SEMANTICS.md`;
`docs/design/COMPILER-ARCH.md`, new `docs/COMPLETENESS.md` (the failure
census), `docs/TRUST.md`, `scripts/main-theorems.txt`,
`tests/statement-deps/`, `lakefile.toml`, `STATUS.md`. Delivers
`Open.lts`, `Open.closedLTS`, Theorems 1, 2, 2' and the corollaries, the
hygiene wiring (axioms, kernels, statement dependencies) on them.

### Interfaces between lanes

| From → to | Interface | Where |
|---|---|---|
| A → B | `Lc` syntax; `Lc.lts`; the shared instruction rules | `IR/Lc.lean`, `IR/Lc/Sem.lean`, `IR/Instr/Sem.lean` |
| A → B, C, D | `Sty`, `Temp`, `Expr`, `Instr` | `IR/Types.lean`, `IR/Expr.lean`, `IR/Instr.lean` |
| B → C, D | `Cfg` syntax; `Cfg.lts`; `Cfg.Ok` | `IR/Cfg.lean`, `IR/Cfg/Sem.lean`, `IR/Cfg/Check.lean` |
| B, milestone 7 → D | `ShapeExtra` (checked by `Compile.checkLinearised`; for the totality domain, `Main.lin_checks_of_slice` and `Ssa.ssa_shapeExtra`) | `Proof/Select/Ok.lean`, `Compile/Pipeline.lean`, `Main/Compose.lean` |
| C → D, E | `FlatLayout`, `FrameLayout`, `FlatLayout.WF`; `Cfg.flatLTS`; flat `Expr` evaluation | `Bridge/Layout.lean`, `IR/Cfg/Flat.lean`, `IR/Expr/Flat.lean` |
| D → E | `Mx` syntax; `Mx.lts`; `Mx.Ok` | `Backend/X64/Mx.lean`, `Backend/X64/Mx/Sem.lean` |
| E → F | `Obj`, `ObjSection.start`, `Obj.component` | `Backend/X64/Obj.lean` |
| E → C | `Emit.data` (data bytes of the image) | `Proof/Emit/Data.lean` |
| G → E, F | `Open.lts` (the target, with `Abi.X64Event`, related to `C.Event` by `Abi.EvMatch`) | `Target/X64/Open.lean`, `Target/X64/Event.lean`, `Target/X64/Abi.lean` |
| all → G | the top-level lemma of each lane, statement as in section 3 | each lane's `Proof/*/Main.lean` |

### Order constraints

1. This skeleton first; every lane branches from it.
2. **Semantics definitions before proofs.** Each lane's first PR is its
   semantics (or, for E and F, its output format) with definition-only
   tests: `Lc.lts` and the shared instruction rules (A), `Cfg.lts` (B),
   `Cfg.flatLTS` and `FlatLayout.WF` (C), `Mx.lts` (D), `Open.lts` (G).
   B's proof needs A's; C's needs B's; D's needs C's; E's needs D's and
   G's. The statements of section 3 are agreed in these PRs.
3. **Executable passes do not wait for proofs.** `lower`, `linearise`,
   `select` and `emit` can be written in parallel against the skeleton
   syntax; as soon as all four have real bodies, lane F wires `.c` end
   to end (the placeholders' internal errors disappear), then the
   linked-image check, then removes the placeholder backend.
4. **Critical path:** the bridge (C) and the Kraken simulation (E) are
   the largest proofs. Both start on day one with what needs no other
   lane: C ports the spike's memory lemmas to `C.Mem`; E generalises the
   spike's Kraken toolkit and proves each `Mx` instruction's sequence.
5. **Trusted base early:** `Target/X64/Open.lean` (G) and the `LinkCheck`
   extensions (F) go to human review as soon as they are written; the
   statements of Theorems 1 and 2 in `VerifiedCCSpec/Correctness.lean` follow when
   the lanes' top-level lemma statements are agreed.
6. **Waiting on other repositories:** `WellTyped` (lean-c-frontend 5, 6)
   for the final form of Theorem 1 (lane A's `Typed` bridges the gap;
   done: `Main.compile_total_wt`);
   the asm library's frames and calls (lean-verified-asm 5) for lane E's
   switch to its building blocks; neither blocks starting.

## 8. Open points

* ~~`Open.lts` and callbacks: the spike's lifting has one `envRet` label
  for every call in~~. Resolved (lane G, `Target/X64/Open.lean`): each
  call in (`Open.Step.callIn`) is to an address in our code (`OurCode`),
  with a return address of the environment's choice (`ForeignRet`) in its
  return slot, recorded in its `env` frame, and `retOut` happens when
  control reaches it. Whether the address is a function the environment
  may call is the source's (`C.CallInTarget`; elsewhere the call in is the
  environment's violation, `C.EnvViolation`). A static function's label is
  `Open.localLabel unitTag name`.
* ~~The C semantics identifies callbacks by symbol name~~. Resolved (PR
  10's fourth review, lane G3): `C.Event.callIn` carries the callee's
  address (`C.CallInTarget`), and so does `Open.Step.callIn`. Two units' escaped static functions of one name
  are two callees on both sides.
* The environment's return address of a call in is not the address of
  an intercepted external (`I.ext`; `Open.ForeignRet`, lane G3, found by
  lane E; see it, and TARGET-SEMANTICS.md, *Known gaps*, for the
  reason). Lane E's `RetNotExt` is
  `ForeignRet`'s second half. (Since decision 50's PR C2c, `ForeignRet`
  excludes the foreign function symbols and the addresses of the labels
  our placed pieces mention (`ourRefs`) instead, and `RetNotExt`, `Image.ext`, `Open.extOf` and
  `Open.extOf_lookup` are gone: docs/design/ABI-MATCH.md, section 3.)
* The target's interface tied `Image.ext` to the units' declarations
  (lane G3): `Open.extOf` took some of the units' declarations, and
  `Open.extOf_lookup` gave, under its premises, the `Image.ext` entry of
  such a declaration, until decision 50's PR C2c, which left only the
  names (`Iface.extNames`). No width comes from the interface now: the
  ABI relation reads a call's arguments at the widths of the C event's
  values (`Abi.AbiMatch`, `ArgsAt`). That a compiled call passes each
  argument at its C value's width (a fixed argument at its parameter's
  declared type; a variadic call's trailing argument at its
  default-promoted type, C17 6.5.2.2p7) is the lowering's and
  selection's (lanes A, D, E: the chain from the C call
  through `Mx.callExt`'s `abiArgs`).
* `Open.LinkLoaded` now asks a guard of at least a page
  (`Boundary.guard`, `Open.guardMin`; lane E's prologue probe) and
  `Open.objsFit` (foreign definitions of the objects our units declare
  are at least as large as the declarations; lane E's `Open.Private ⊆
  FlatLayout.Private`). Both are loader/link facts the driver must
  establish: the loader chooses the stack (`Link.Linked.Stack`), and
  `objsFit` is a Boolean of the linked program and the units, which the
  driver's link check runs (`ImageCheck.ifaceProblems`, given the C
  units' interface `CUnit.ifaceOfTagged` by `postLink`). Since
  integration round 3 it also asks `Open.declsFit` (its docstring lists
  the checks; an object only sizeless declarations declare,
  `Iface.objAligns`, has only its address's alignment checked), another
  such Boolean, for the layout's
  symbol fields and `symsCovered` of the declared symbols.
* The whole-program corollary (`Open.closedLTS` refines `C.closedLTS`)
  does not follow from Theorem 2 as sketched in section 4: the closed C
  semantics has no `envBad` (its environment keeps every contract), while
  the closed target's environment is the real C library, whose responses
  `Open.closedLTS` does not restrict. A target behaviour permitted only by
  a source contract violation then has no closed source counterpart. The
  corollary needs the foreign components' `Meets` (PLAN.md: the C library
  meets its contracts) as a restriction of the target's responses, or a
  closed source that keeps `envBad`; lane G states it once that is
  decided.
* `checkCodeModel .nonPic` (lean-verified-asm) treats an undefined
  symbol of default visibility as preemptible, reachable only through the
  GOT; our link model (LINKING.md) has no GOT and resolves every
  reference directly, so emission's calls and `rip`-relative references to
  symbols other units define fail that check, and emission does not run
  it. Open for lane F: either undefined references get hidden visibility
  (which changes what LinkCheck's checks of global symbols see), or the
  link model's no-preemption assumption is what replaces the check.
* ~~**Combined load-and-compute steps and reveal choices**~~. Resolved:
  see `RedUB.placed` (`VerifiedCCSpec/C/Expr.lean`) and
  `CombinedLoadUB`, proved from it (`combinedLoadUB`,
  `Proof/CStep/Placed.lean`); `Lower.correct` is proved. As first
  recorded (lane A3; it needed a decision on the trusted C semantics): `Red.compound`, `Red.incDec`,
  `Red.ptrCompound` and `Red.ptrIncDec` load and compute in one step,
  with the load's reveal or expose placement chosen existentially, and
  `Step.exprUB` needs a `RedWrong` redex. The Lc code loads first (the
  placement is chosen then) and computes afterwards. Counterexample in
  slice 1: the environment calls back `void cb(int *q)` with `q == &gp`,
  `gp` a shared `int *` global; `cb` does `gp = &z;` (`z` a static `int`,
  not yet placed) then `*q += 4;`. The `int` load of `gp`'s pointer
  fragments exposes `z` at a fresh address; the placement whose low 32
  bits are `0x7FFFFFFC` makes the addition overflow, so the Lc code may
  be undefined, while the C step is defined (other placements succeed)
  and no `RedUB` covers the redex. Proposed fix: `RedUB` cases making
  each combined step undefined if some result of its `Load` has no
  completion, as `RedUB.ptrToIntRange` does for the conversion.
* `Bounds` and `Names` are the named source predicates beyond the slice
  (`Frontend.Bounds`, `Frontend.Names`); any further one needs a
  stated reason here and in `docs/COMPLETENESS.md`. (`Typed` and
  `Scoped` are decidable facts of the AST, checked by the intake and
  the pipeline:
  they are premises of `Lower.total` and, through `Intake`, of
  `TotalIntakeStatement`, while `TotalWTStatement` takes `WellTyped`
  and `InSlice` instead, which imply them, `WellTyped.typed_of` and
  `WellTyped.scoped_of_wt`.
  `Typed` asks a positive size only of the objects a unit defines or
  declares and uses, the ones `Lower.unit` keeps: an unused declaration
  (not a definition) of an object of type `double` or `int[]` gets no
  startup block and is not lowered, so it does not stop compilation;
  PR 21's first review, `tests/intake/accept/unused-*.c`.)
* The closed corollary is planned to assume that the units define
  `int main(void)` with external linkage. That is the proposed theorem's
  own restriction, not the target's: `Open.CStep.boot` boots at the
  address of the label `main` when that is a valid call in (an address of
  our code, `OurCode`, with the full premise of `Open.Step.callIn`: the
  conditions on the incoming stack and return address, a clear direction
  flag, and `EnvMem` with no operations at boot), and checks no C signature (a
  `main` that takes parameters passes it too), and C17 5.1.2.2.1p1 also allows `int main(int argc, char
  *argv[])`, which the closed C semantics boots (`C.MainDef`) and whose
  corollary needs a target start with the System V entry stack
  (docs/C-SEMANTICS.md, *The program's arguments*).
* **Premises of the composition** (`Main/Compose.lean`; all discharged
  now: `Main/Theorems.lean` proves the statements' instances at
  `Compile.compileObj`, see their types there; the statements'
  premises are in `VerifiedCCSpec/Correctness.lean`; and
  the items below record how; an item's "owed" is its status when
  written, where it names no proof):
  the intermediate semantics are fixed (`Lc.lts`, `Cfg.lts`,
  `Cfg.flatLTS`, `Mx.lts`, each from `(.wait [] m₀, [])` or `Mx.init`),
  and `Chain.refines` uses the lanes' theorems: `Proof.Lower.correct`,
  `Linearise.correct`, `Linearise.ok`, `Bridge.correct`,
  `Proof.Opt.freshAllocs_of_slotDisc` (since milestone 8's PR 1b-ii-a;
  `Linearise.freshAllocs` before), `Opt.run_refines`, `Bridge.InitRel.stackMapped`,
  `Select.correct_units` (each unit with its own options' rules and
  compare-and-branch mode; before
  milestone 8's PR 1a, `Select.correct`), `Select.ok_of_cfgOk`, `Proof.Emit.emitCorrect` and
  `Proof.Iface.ifaceMx`. The one field of `Chain` left is `bridge_init`
  (lane C's `Bridge.init` for a loaded linked image; see 3.3), which
  `Main/Start.lean` proves from three pieces: `StartMemPiece` (a startup
  memory of the source of the shape `StartShape`), `StartBlocksPiece`
  (it is a `Bridge.StartMem`; proved, `Main/StartBlocks.lean`
  `startBlocksPiece`, with the blocks' sizes in `Main/StartSize.lean`
  `startSize`) and `DataImagePiece` (under `C.InitAddrsOK`, which
  the pinned `StartupOK` gives when the bridge relation is assembled,
  the loaded flat memory is its `Bridge.DataImage`). Its premises are
  `LinkedFrom`'s placement facts too (one base per section, each
  aligned), which `layout_wf` and `Emit.data` need. `StartMemPiece` is
  proved (`Main/StartMem.lean`, `startMemPiece`): the addresses'
  alignment comes from `FlatLayout.WF.globalAlign` (unit objects) and
  `Open.declsFit` (environment objects, through `objsOf` for complete
  declarations and `objAlignsOf` for incomplete ones), and the
  environment objects' bytes are mapped by `declsFit` and
  `Link.InitMem.mapped`. `DataImagePiece` is proved too
  (`Main/DataImage.lean`, `dataImagePiece`), so `Main/Theorems.lean`
  proves `compile_refines : RefinesStatement`, `compile_no_stuck :
  NoStuckStatement` (with `C.progress_units`) and `compile_safe :
  SafeStatement` with no obligation left as a hypothesis, from
  `Chain.ofPieces`, for any schedule whose passes meet the contract
  (docs/design/OPT.md, section 2.1; totality too, with x86-64's
  `Opt.X64Keeps`: section 2.4 there). They are
  listed in `scripts/main-proved.txt` (axioms, statement type, kernels);
  their statements stay tracked through `scripts/main-statements.txt`
  (docs/design/HYGIENE.md).
  - `Bridge.Correct` (lane C) takes `FL.WF gs`, `InitRel`,
    `ImageAreaOK gs E FL`, `ProgOk gs`, `FuncSymsUnique gs` and
    `FreshAllocs' gs E m₀` of the units after the passes `gs`
    (`middles`; see its statement): `layout_wf`, `bridge_init`,
    `Main.imageAreaOK_of_footprint`, `progOk_of_pipeline`,
    `Main.funcSymsUnique_at` (`Main/Compose.lean`, from
    `Proof.Lower.defSyms_srcAt` and `Proof/Lower/SymsUnique.lean`) and,
    since milestone 8's PR 1b-ii-a, `Proof.Opt.freshAllocs_of_slotDisc`
    from `Opt.Pre.slots` (docs/design/OPT.md, section 2.2; the earlier
    route was `Linearise.freshAllocs`, `Proof/Linearise/Fresh.lean`, kept
    by SSA, `Ssa.freshAllocs`).
  - The semantic gaps lane C2's `Bridge.correct` (d9413b4) still takes as
    premises are closed by the semantics and drop when lane C3 ports to
    main: `CallInNamesUnambiguous` (call-ins by address),
    `IdleAllowed E` (`C.Step.envIdle` needs no permission of the
    contract, so `Open.Step.envIdle` during any external call has a
    source counterpart), `EnvAllocOwnedBad`
    (`C.Mem.ValidAddr` makes an environment allocation over a live
    revealed block of the units a violation, C test
    `env_alloc_over_unit_bad`), and `TermStep.RetNoneVoid` (lane D2: the
    flat and `Mx` semantics leave a missing return value arbitrary).
  - `Select.correct_units` (lane D2; `Select.correct` before milestone
    8's PR 1a; its corollaries for one rule list are `Select.correct_with`,
    `correct_with []` for `-O0`, and `Select.correct`, `Rules.opt` for the
    other levels) takes `∀ g ∈ gs, Cfg.Ok g ∧
    ShapeExtra g`, `FL.WF gs` and the stack mapped in `f₀`, for the
    units after the passes (`middles`): `Pre.ok` of `Main.pre_middles`
    (`Linearise.ok` gives it of the linearised units, and the passes keep
    `Pre`), `Main.shapeExtra_of_pipeline` (the pipeline's check after the
    passes, `Compile.checkLinearised`), `layout_wf` and
    `InitRel.stackMapped`. Totality likewise passes `ShapeExtra`
    (`lin_checks`) to selection's `Mx.Ok` (`total_of_passes`'s
    `select_ok`): `Cfg.Ok` alone does not give it.
  - `Emit.correct` (lane E, `EmitCorrectStatement`, m3-laneE3 4bf80d2):
    a theorem (lane E7, `Proof.Emit.emitCorrect`, `Proof/Emit/Gaps.lean`),
    no longer a chain field. It is applied to the allocated, destructed
    units (`prepare` of the selected ones), whose semantics is
    `Mx.lts`/`Mx.init`, the flat memories `Mx.FMem` and the loaded
    image's flat memory `Proof.Emit.flatOf`. Its premise `Mx.Ok` of the
    prepared units is `Proof.Destruct.prepare_ok` of the selected units'
    `Mx.Ok`, which is `Select.ok_of_cfgOk` (`Cfg.Ok ∧ ShapeExtra`), and
    `IfaceMx` (of the prepared units) from `iface_lower`.
    `Proof.Destruct.prepare_correct` (`Proof.Destruct.correct`, given
    `Mx.Ok` of the allocated units, then `Proof.Alloc.correct`) then
    refines the prepared units' `Mx.lts` to the selected units'. `LinkGaps.symsCovered` is
    `symsCovered_of` (the symbols' classification `symClass_of`), and
    `EmitGaps` is `emitGaps_of` (`Proof/Emit/Gaps.lean`: its fields
    `extDirect` and `extIndirect`, from `extDirect_of` and
    `extIndirect_of`; earlier `entry_of_iface`, `extDirect_of_iface` and
    `extDecl_of_iface`). Lane E's
    `emitCorrect_of_hyps` gives it from `EmitHyps`; `RetNotExt` became
    `Open.ForeignRet`'s second half (and is gone since PR C2c, above) and
    the guard size is `Open.Boundary.guard`. The `FlatLayout.WF` conjunct is a separate field
    (`layout_wf`). Lane E's obligations needed `RetW` at each call in
    (every return of the function the environment calls at the width
    `entriesOf` gave the entry), until decision 50's PR C2c (#558)
    removed it; it was proved, as first planned, from the lowering's
    signature (`Lower.sigOf` of the C return type, whose width is
    `C.abiWidth`, as `Open.abiSig` takes it), `Lc.Ok`'s return check
    (`Stmt.check`), and linearisation and selection keeping the
    terminators' types (lane C2's `ProgOk.rets`).
  - `Emit.correct`'s remaining gaps (lane E5; `EmitGaps`,
    `Proof/Emit/Assemble.lean`, and `LinkGaps`, `Proof/Emit/PlacedLink.lean`,
    list them with their reasons). Derived: `TermInv.frame`,
    `CallPlaced` (`direct`, `indirect`, `noUndefInternal`, `guardRW`),
    `ExtIntercepted.extInj`, and the
    link's `guard16`, `funcLabels`, `instrSized`, `zeroInert` (see
    `emitCorrect` for where each comes from; emission's checks,
    `unitChecks`, an internal error of `emit`, are a premise of
    `Emit.total'`, discharged in `Main.total_intake`). Not derivable from `EmitCorrectStatement`'s premises as first
    stated (it now takes the interface premise `IfaceMx`, and
    `emitCorrect` derives these: see it):
    the interface `F` against the units (`ExtIntercepted.direct`,
    `.indirect`, and through `Open.objsFit` the
    declared objects of `symsCovered`) needs a premise relating `F` to
    `ms` in the chain's `emit_correct` (integration round 3: the premise
    `Proof.Emit.IfaceMx`, which `Main.iface_lower` proves from the
    lowering, lane A22, `Proof/Iface/Mx.lean`; `EntryIface.entry`, that a function the
    layout finds at an address is placed there, needs no such premise: it is `findByAddr_entry_of`,
    `Proof/Emit/LinkFacts.lean`, from the functions' labels); one base per section (`cover`)
    is now a premise of `LinkedFrom` and `EmitCorrectStatement`
    (lane E6, `BasesCover`); `StoreWritable` is
    derived (lane E6, `storeWritable_of`: `Open.Ops.alloc` allocates no
    read-only byte, `OInv` carries `HeapRO`, and the link rejects a
    modifiable object of ours in read-only data,
    `Link.LinkError.readOnlyObject`; a `const` declaration is read-only
    once lowering marks it, Integration A); `ShapeStep` is
    derived (lane E6, `shapeStep_of`: Kraken's step keeps the mapped
    bytes, `X64.keeps_step`, and the environment keeps the guard, the
    stack and its allocations' writability). An indirect external call at widths other than
    the declaration's is undefined in C already (lane E6 corrects E5's
    note): `C.ExtDefOK` checks every declaration against the definition
    type `t` whether or not a contract gives `t` (6.2.7p2), and
    `ExtTypeOK` the call's type against `t` (6.5.2.2p9); compatible
    prototyped types lower to one signature
    (`Proof.Common.sigOf?_compat`; since issue #687 a variadic
    declaration's signature need only be a prefix of a call's, its result
    the call's, `Lc.DeclSigOK`). The intermediate languages now go
    wrong on it: `Lc.ExtSigOK` is a premise of `Lc`'s and `Cfg`'s
    (block and flat) external call (`extSigOK_of_extCallOK` gives it
    from C's check, for lane A), `Mx.callIndExt` asks `Mx.declFits`.
    `ExtIntercepted.indirect` then followed from `ExtDecl` (the units'
    declared foreign functions of at most six parameters are `F`'s at
    their declared widths). Today the two facts are apart: the call's
    signature against the declaration is `Mx.declFits`'s, checked at the
    call, and `EmitGaps.extIndirect` (`extIndirect_of`) gives only that
    an indirect foreign call's target address is outside our code and
    is no admissible return address of the environment.
    Proved: see `emitGaps_of`, from `Open.LinkLoaded` (which keeps a
    declared foreign symbol out of our code) and `IfaceMx`, the latter of
    which the composition gets from `Main.iface_lower`. `ExtDecl` ranged over the unit's
    declarations (see it), and lowering keeps only the used ones (`C.usedSyms`, as `C.unitSyms`;
    an unused declaration has no block, so no pointer to it is called),
    and `Open.extOf` filters likewise and to at most six arguments, so an
    unused or uncalled seven-parameter prototype does not falsify
    `Boundary.arity` (historical: `extOf` went with PR C2c, and an
    arity is a prototype's count of fixed INTEGER-class parameters, #707). The call's own bound is emission's `callArgsOk`
    (at most six arguments per call then; since stack arguments and
    S2b2b of #692, 22 INTEGER ones and eight SSE ones, counted apart,
    each SSE one 32 or 64 bits), and `unitChecks` also bounds every
    function and declaration to 22 INTEGER and eight SSE parameters
    (`regsFit`; six INTEGER ones until stack parameters, #755); both are premises of `Emit.total'`,
    discharged in `Main.total_intake` (`unitChecks_of_lower`, see it:
    from `Bounds`, which checks every declaration the unit keeps, and the
    typing facts of the calls).
  - Where the owed chain fields can be proved (`prog_ok` and
    `syms_unique` are now proved, see above): `prog_ok`, `syms_unique`,
    `layout_wf` and `RetW` are about predicates that lanes C and E
    define (`Bridge.ProgOk`, `Bridge.FuncSymsUnique`, `FlatLayout.WF`,
    `Emit.layout`, lane E's `RetW`), applied to lanes A and B's `lower`
    and `linearise`. On lane G's branch these are placeholders (`lower`
    always fails, `linearise` drops the functions), so the fields could
    only be "proved" vacuously, which proves nothing about the real
    passes. They are proved at integration, once those branches are
    merged and ported to main: `prog_ok` from `Lc.Ok` through
    `Linearise.ok` and the lowering's types; `syms_unique` from
    `C.Linked.WF.oneDef` and `Typed`, with `localLabel` keeping static
    symbols apart; `layout_wf` from lane E's layout facts (on m3-integrate2,
    `Main.layout_wf` proves the stack's bounds and the frames, and
    `Proof.Emit.LayoutGaps` the rest, the symbols' fields; since
    integration round 3 the stack's alignment is `X64.Loaded.stackAlign`,
    `FuncLabelsDistinct` is `funcLabelsDistinct_of` under lane E6's one
    base per section, and `LayoutGaps` is `Proof.Emit.layoutGaps_of`
    (`globalAlign` by `globalAlign_of`, from the aligned sections of
    `LinkedFrom`; `symAddr`, `sym`, `oneSize`, `disjoint` from the
    symbols' classification, `Proof/Emit/SymFields.lean`), given the
    theorem `Main.iface_lower`); `RetW` from
    `Lower.sigOf`, `Lc.Ok`'s return check and `ProgOk.rets` (on
    m3-integrate2, `EmitGaps.retW` is `Proof.Emit.retW_of_progOk`, from
    `ProgOk.rets` and selection's returns, `Proof/Emit/RetW.lean`, until
    PR C2c, #558; the
    entries' widths against `entriesOf`, `EmitGaps.entry`, were
    `entry_of_iface`; `EmitGaps` has no such field today, and a
    function's placement is `findByAddr_entry_of`).
  - Totality of emission (lane E's `Emit.total'`) needs `CheckSpec` (see
    it; first owed
    upstream, kim-em/lean-verified-asm#14, now proved here against the
    pinned checker, `Proof.Emit.checkSpec` in `Proof/Asm/CheckSpec.lean`, and passed to `Emit.total'`
    by `Main.total_intake`), and `Mx.Unit.Ok`, `NamesOk'`,
    `unitChecks` and the interim `Emit.NoDynForms` of the unit it emits (see its statement;
    `Main.total_intake` gets them for the prepared selected unit). For
    `NamesOk'` see its definition, and `Opts.TagOk`, a premise of
    `TotalStatement` (the driver must choose tags such as `u1`). No frame size and no
    immediate is bounded: emission loads every large frame offset and
    every immediate through `ldImm`, whose second form prints `2 ^ 63`,
    so emission's totality has no frame bound, offsets taken modulo
    `2 ^ 64` (`Proof/Emit/Tests.lean`, `large_offsets_printable` and
    `large_offsets_sweep`, check particular offset sequences); that such a frame
    runs is correctness's concern (the stack bound), not totality's.
    `total_of_passes` takes it as `names_ok`.
  - **Totality is proved** (lane T): `Main.compile_total :
    TotalIntakeStatement` (`Main/Total.lean`, `Main/Theorems.lean`), no
    hypothesis, standard axioms only, for any schedule whose passes meet
    the contract and x86-64's `Opt.X64Keeps` (docs/design/OPT.md,
    section 2.4). Its domain is `Intake p ∧
    Bounds p ∧ Names p`, with `Opts.TagOk` of each unit's options
    (`VerifiedCCSpec/Correctness.lean`, trusted;
    docs/C-SEMANTICS.md, *Implementation limits of totality*). The
    debts: `CheckSpec` proved against the pinned checker
    (`Proof/Asm/CheckSpec.lean`, `checkSpec`); `lin_checks`
    (`Proof/Lower/LinChecks.lean`); `NamesOk'` of the selected unit
    from the source (`Proof/Emit/TotalUnit.lean`, `namesOk'_of`: names
    from `Names`, `names_sound`; sizes from `Bounds`; alignments from
    `Bounds.alignPow2` and `Slice.checkAlign`; references from the
    lowered bodies, `Proof/Lower/EmitFacts.lean` and
    `Proof/Emit/TotalSource.lean`, `select_good`); `unitChecks`
    (`unitChecks_of_lower`: parameter counts from `Bounds`, which bounds
    every function the unit keeps; calls resolved and declared at their
    widths from `Typed.calleeCompat` and `Slice.checkStaticDecl`, which
    rejects every used function without a body whose linkage is not
    external;
    `dirPlaceable` for every unit and assignment,
    `Proof/Emit/Placeable.lean`). `NamesOk.align` now concerns
    initialised objects only. Three AST-only counterexamples (a used
    declaration of seven parameters reached only through an
    initialiser's `flat` item; a bodyless function with no linkage; a
    bodyless static whose `definition` field claims one) were closed in
    the trusted `Bounds` and `Slice`.
  - **The objects link** (decision 53, item 2): `TotalStatement`'s
    second conjunct, for linked units (`C.Linked.WF`) with distinct
    tags, says their objects link (`Link.link`) with any foreign
    components fit for them (`ForeignFor`, one field per check of
    `Link.link` on foreign code) at any placement apart from them
    (`Placed`, the placement's layout conditions), and that the link exports exactly the functions the
    units define with external linkage (`definedFuns`). `Main/LinkOk.lean` (`link_ok`) is the combinatorics of
    `Link.link`'s checks given what our components satisfy (`OursOk`);
    `Main/Links.lean` proves `OursOk` of the compiled objects
    (`Setting.oursOk`: labels from `uLabels`, distinct across units by
    the tags, `encTag_inj`, and `C.Linked.WF.oneDef`; references from
    `emitFunc_ok` and the initialisers' `WF.initOK`; writable objects
    by `sameObjType`, `constObj_of_decls`) and the conjunct from the
    first (`total_of_compiles`).
* ~~The lanes' semantics and lemmas against the untraced C semantics~~.
  Resolved: the C, Lc and block `Cfg` semantics carry the trace (for
  example `C.progress_units` and `Linearise.correct`, from `(.wait []
  m₀, [])`), and `Main/Theorems.lean` uses them. As first recorded: the lanes'
  semantics and lemmas (m3-laneA-correct, m3-laneA-progress,
  m3-laneC2) were against the C semantics before PR 10's third review:
  the open state without the trace, contracts without the log. They do
  not build on m3-slice c38c71f (`IR/Cfg/Sem.lean`: `Contract.allowed`
  now takes the log), so lane G2 has not merged them; it carries lane
  A's definitions that the statements and the pipeline use (`Typed`,
  `Bounds`, `Scoped`, `Lc.Ok`) verbatim. Each lane's lemma is to be
  restated with the trace (for example `Main.ProgressUnits`, the shape
  of `C.progress_units` from `(.wait [] m₀, [])`).
* **Entry zeroing of temporaries** (lane D; closed by SSA.md 10, PR 6b).
  `Cfg.flatLTS` starts every temporary of an activation at zero but the
  temp entry parameter, which holds the first argument (`FTemps.start`).
  The selected entry block zeroes the registers of only the temporaries
  live at the start of the entry block (`Select.entryTemps`, the least
  solution of `Cfg` liveness, `Live.solve_least`), other than the temp
  entry parameter, whose register it sets from the first argument's,
  and `Select.correct` relates the registers to a
  flat state that agrees with the semantics' on the live temporaries
  (`Proof/Select/Live.lean`; SSA.md 5.4, *As implemented*). A function
  in which, on every path of its control-flow graph, each temporary is
  written before it is read zeroes nothing. The paths are the graph's,
  not the executions': liveness does not evaluate branch conditions, so
  a temporary read only in the arm of a constant branch that is never
  taken is still zeroed.
* **Writable bytes and the environment's own objects** (lane D3). A
  program store in `Cfg.flatLTS` and `Mx.lts` writes only `writableB`
  bytes: the stack, the units' objects that are not read-only (also the
  objects they only declare, writable as the declaration says), and the
  environment's live allocations outside the units' symbols. One gap
  remains. The environment's own static objects (`C.EnvStatic`, reached
  through external objects at startup) have no place in the layout, so a
  defined store to one would be `wrong` on the flat side: the bridge
  excludes them (`Bridge.StartMem.noOther`), and admitting them needs the
  layout to know the foreign writable data. A declaration (not a
  definition) of a `const` object, `const volatile` included, is
  read-only in `Lc.Global`, as its C block is (`InitBlock.objEnv`, or its
  declared type, `C.ConstAt`): a store to
  it is undefined in C and refused by `Mx`, and a foreign definition in
  read-only memory satisfies it. Only a `const` object is read-only
  (`Lower.global`: a `const` type, `C.constObj`, and the frontend's
  `GlobalVar.readOnly` or a declaration): the frontend's flag on an
  object whose type is not `const` is ignored, since its C block is
  writable and placing it in `.rodata` would fault where C is defined
  (`Bridge.StartBlock.writable`).
