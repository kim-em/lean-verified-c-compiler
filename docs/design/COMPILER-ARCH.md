# The milestone-3 compiler: architecture

Status: **design for milestone 3**, with a Lean skeleton (types and
signatures only) in this commit. It fixes the passes, the intermediate
languages, the proof shape each pass owes, the main theorem shapes and
how they compose, and the split into parallel lanes with file ownership.
It is designed from PLAN.md (*The compiler*, *The memory bridge*, *The
correctness theorems*, milestones 3, 7, 8 and 13), `docs/C-SEMANTICS.md`,
`docs/TARGET-SEMANTICS.md`, `docs/design/MEMORY-SPIKE.md`,
`docs/design/LINKING.md` and the milestone-2 spike; no other compiler,
semantics or paper about one was consulted.

The statements in this document marked *(to prove)* are not in Lean:
PLAN.md forbids placeholders for them, so they live here until a lane
proves them. Lean names in them are those of the skeleton where it
exists, and otherwise the names the owning lane must use.

## 1. The pipeline

```
 LeanCFrontend.Ast.Program            frontend's elaborated AST (trusted elaboration)
   │  Slice1.check, Bounds1           named, decidable source predicates
   │  lower                ─────────  Compile/Lower.lean          (lane A)
   ▼
 Lc.Unit                              lowered C: one evaluation order, pure typed operands,
   │                                  structured control, slots as C blocks (block memory)
   │  linearise            ─────────  Compile/Linearise.lean      (lane B)
   ▼
 Cfg.Unit  (block memory)             basic blocks with block parameters, alloc/free of slots
   │   ┊ [milestone 7: SSA construction; milestone 8: optimisations, all Cfg → Cfg]
   │  (memory bridge: same program,   Bridge/*                    (lane C)
   │   blocks → flat bytes)
   ▼
 Cfg.Unit  (flat memory, layout FL)   ── target-neutral above this line ──
   │  B.select   (B = x64)  ────────  Backend/X64/Select.lean     (lane D)
   ▼
 Mx.Unit                              x86-64 operations over virtual registers, flags fused
   │  B.emit: spillAll, frames,  ───  Backend/X64/{Alloc,Emit}    (lane E)
   │  calls, sequences, asm check
   ▼
 Obj = LeanX86Asm.Program x86_64      the asm library's checked program (the artifact of
       + its Kraken model             totality), and its sections as sized Kraken directives
   │  print (trusted) → as → ld   ──  Driver                      (lane F)
   ▼
 linked ELF ──ELF reader──▶ RawImage ──LinkCheck.check L R──▶ accepted or lean-cc fails
```

`Compile.compileUnit o p = compileWith Backend.x64 o p`
(`VerifiedCC/Compile/Pipeline.lean`) is the function both main theorems
are about.

### Decisions

* **D1. Every semantics is an open semantics of a list of units.** The C
  semantics is defined for linked units (`C.Linked`, `C.openLTS L E`),
  with calls between units internal and silent. Every intermediate
  semantics (`Lc`, `Cfg` over blocks, `Cfg` over flat memory, `Mx`) has
  the same shape: a list of units, the same events (`C.Event`), the
  environment as the rest of the process. Each pass is per unit, so its
  simulation is stated for `units.mapM pass`, and separate compilation
  composes by `Refines.trans` with no separate linking argument. Foreign
  components are always the environment.
* **D2. `Lc` and `Cfg` (block memory) reuse the C semantics' values and
  memory** (`C.Val`, `C.Mem`, `C.Mem.Load`, `C.Mem.PtrAdd`, …) and its
  symbol resolution, so lowering and linearisation relate equal memories
  and equal values: no memory injection, no value relation. Every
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
  `select` are total functions with no error type. `emit` has one error
  branch: the final run of the asm library's checker, proved to pass.
  Every other failure is unrepresentable.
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
  `Target/Open.lean`: the same `X64.Step` for the unit's instructions,
  with boundary steps labelled by `C.Event` (argument widths from the
  external functions' signatures; `exit`, `abort`, the environment's
  silent step; `EnvOp.alloc`/`free` annotations checked against the
  mapping). The spike's lifting and theorems stay as milestone-2
  evidence. This is a trusted-base change (`needs-human-review`).
* **D8. The target is a parameter below `Cfg`** (`Backend.Backend`,
  `VerifiedCC/Backend/Target.lean`): a machine language, a total
  selection, an emission, an artifact. Above `Cfg` the target enters only
  through the frontend's data layout (`LeanCFrontend.Target`) and the
  flat layout's stack convention.

## 2. Intermediate languages (skeleton in this commit)

| Module | Contents |
|---|---|
| `IR/Types.lean` | `Bits`, `Sty` (integers with width and signedness, pointers), `Temp t` (typed by index), `SlotId`/`SlotDecl`, `SymRef`, `Sig`, `Label` |
| `IR/Expr.lean` | `Expr t`: temporaries, constants (bit patterns, representable by construction), integer operators at one type (C's, with their undefined cases), shifts, comparisons, conversions, symbol and slot addresses, null |
| `IR/Instr.lean` | `Instr`: `set`, `load`, `store`, `ptrAdd`, `ptrCmp`, `ptrDiff`, `ptrToInt`, `intToPtr`, `ptrTruth`, `call`; each maps to one rule of the C semantics |
| `IR/Lc.lean` | `Lc.Stmt` (`instr`, `seq`, `ite`, `block`, `loop`, `exit n`, `scope`, `ret`), `Func`, `Global`, `FuncDecl`, `Unit` |
| `IR/Cfg.lean` | `Cfg.Inst` (`op`, `alloc`, `free`), `Edge`, `Term`, `Block` (with parameters), `Func`, `Unit` |
| `Bridge/Layout.lean` | `FrameLayout`, `FlatLayout` |
| `Backend/X64/Mx.lean` | `Mx.VReg`, `Addr`, `Opnd`, `Instr` (flags fused, fixed-register instructions as pseudo-instructions), `Term`, `Block`, `Func`, `Unit` |
| `Backend/X64/Alloc.lean` | `Loc`, `Assignment`, `spillAll` (the milestone-3 allocator; real) |
| `Backend/X64/Obj.lean` | `Obj` (checked asm program + model sections + symbol definitions), `Obj.component` (real) |
| `Compile/Error.lean` | `CompileError` (`rejected`, `internal`), `Opts` (`unitTag`) |
| `Compile/{Lower,Linearise}.lean`, `Backend/X64/{Select,Emit}.lean` | the passes' signatures with **placeholder bodies, marked `PLACEHOLDER (lane X)`** |
| `Backend/Target.lean`, `Backend/X64.lean`, `Compile/Pipeline.lean` | `Backend`, `x64`, `compileWith`, `compileUnit` |

Restricted by construction (PLAN.md, *Typed intermediate languages*):
an ill-typed operand is unrepresentable (`Expr t`, `Temp t`); pointer
operations exist only as instructions, so the memory model sees each;
`Mx` has no flags, no pointer operations and no physical registers; an
oversized displacement or immediate is representable and has a general
lowering, so no bound on it is a premise. Not structural, and so stated
and checked: `Cfg.Ok` (labels unique, edges to defined blocks with
matching arity and types, slots declared, entry without parameters;
milestone 7 adds `Cfg.Ssa`), `Mx.Ok` likewise, `FlatLayout.WF`,
`Assignment.Valid`.

The placeholders are total and unreachable in the pipeline (`lower`'s
placeholder fails first), so the driver still reports that code
generation for C is not implemented; no theorem mentions them.

## 3. The passes

For each: input → output, the simulation relation, the proof shape, and
totality. "Target" and "source" are the pass's own (the pass's output is
the target of its simulation).

### 3.1 Lowering (lane A): `lower : Ast.Program → Except CompileError Lc.Unit`

* **What it does.** Decides `Slice1.check` and `Bounds1` (below) and
  rejects with every reason. Otherwise: picks one evaluation order per
  full expression (left to right, a call's arguments before the call);
  flattens each full expression into instructions on fresh temporaries;
  `&&`, `||`, `?:` into `ite`; conversions to `Expr.conv` or no-ops;
  pointer arithmetic to `ptrAdd` with the element size; `while`/`do`/
  `for`/`break`/`continue` to `block`/`loop`/`exit`; each C block's
  automatic objects to a `scope`; parameters to slots; the frontend's
  initialisers kept as `DataItem`s; internal-linkage symbols marked.
  Structurally recursive over the AST.
* **Semantics** (`IR/Lc/Sem.lean`, lane A): `Lc.lts (us : List Lc.Unit)
  (E : C.EnvSpec) : LTS Lc.State C.Event`, open, with `C.Mem`, the C
  semantics' `CallStep`-style internal and external calls (`ToAbiList`,
  `ExposeClosure`, `extCall`), its returns (`retInternal`, `retOut`), and
  its environment steps and contract checks reused, not restated. The
  symbols of `us` are those of the C units in the same order, so the
  startup memory is the same `C.InitMem`.
* **Symbol numbering (one order for the whole chain).** Block `i` of
  every startup memory is symbol `i` of `C.Linked.syms`: for each unit in
  order, its globals in the frontend's order, then its functions
  (declarations and definitions mixed) in the frontend's order, each
  symbol at its first occurrence (`dedup` of `unitSyms`). `Lc` carries
  this order from the C units (lane A), and `Cfg` keeps `Lc`'s (lane B:
  `Cfg.syms` must not renumber, e.g. globals, then declared, then
  defined functions), so "equal memories" in `Lower.Match` and in the
  linearisation's relation is literal equality of `C.Mem`, with the same
  `C.InitMem (srcOf units)` at both ends. The bridge (lane C) and
  emission (lane E) map symbols to addresses by name, so they do not
  depend on the order.
* **Relation.** `Lower.Match i (t : Lc.State) (s : C.State)`: equal
  memories; the Lc continuation is the lowering of the C continuation's
  remaining statements and of the part of the current full expression
  not yet evaluated in the chosen order; the C runtime expression has
  `val v fp` exactly at the subexpressions already evaluated, and the Lc
  temporaries hold those `v`; slots ↔ the C activation's blocks (equal
  block identifiers); index `i` = the number of Lc steps left before the
  next C step (instructions with no C step of their own, such as exits).
* **Proof shape.** `BSim (Lc.lts lcs E) (C.openLTS (srcOf units) E)`. Each
  Lc instruction is matched by `Plus` C steps that reduce the
  corresponding nodes in the chosen order (`Plug` admits it). Where C
  has undefined behaviour the Lc program need not (unsequenced conflicts,
  `NoConflict`/`WriteClash`, indeterminate uses that Lc copies): the
  `SilentBad` disjunct. Also lane A: `C.progress1`, that an `InSlice1`
  program's C execution is never stuck, for the no-stuck theorem.
* **Totality.** `Lower.total` *(to prove)*: `Accepted p → ∃ q, lower p =
  .ok q ∧ Lc.Ok q`. Until the frontend's `WellTyped` exists
  (lean-c-frontend milestones 5 and 6), lane A proves it from a decidable
  typing predicate on the AST that states exactly the typing facts the
  lowering uses (`Frontend.Typed1`), and later `WellTyped p → Typed1 p`;
  `Typed1` is about the AST, never about the lowering's result.
* **`Bounds1`** (new, `Frontend/Bounds1.lean`): every function type the
  unit defines or calls has at most six parameters. Justification: the
  first slice passes arguments in the six integer argument registers, and
  the target lifting's `extCall` reads exactly those (`Boundary.arity`).
  The varargs/ABI slice removes it. Nothing else: frame sizes and
  displacements have a general lowering, and symbol distances are
  premises on the link.

### 3.2 Linearisation (lane B): `linearise : Lc.Unit → Cfg.Unit`

* **What it does.** One `Cfg` block per straight-line run; `ite` →
  `branch`; `loop` → back edge; `exit n` → `jump` to the continuation of
  the `n+1`-th enclosing construct, preceded by `free` of every scope it
  leaves; `scope ss s` → one `alloc ss` (the instruction takes the list of
  the scope's slots), `s`, `free ss` on every exit except a return; `ret`
  is not preceded by `free`: the return itself frees every live slot of
  the activation, *after* converting the return value (as the C
  semantics' `retOut` converts the value with the activation's objects
  alive, then frees them). Freeing before `ret` would make returning
  `&local` to the environment undefined in `Cfg` (the pointer's block
  dead at the conversion) while it is defined in C (lane B, branch
  `m3-laneB`). No block parameters. Structurally recursive.
* **Semantics** (`IR/Cfg/Sem.lean`, lane B): `Cfg.lts (gs : List
  Cfg.Unit) (E : C.EnvSpec)`, the instruction rules shared with `Lc`
  (lane A's `IR/Instr/Sem.lean`); edges transfer their arguments to the
  target block's parameters simultaneously.
* **Relation.** Equal memories and temporaries; the Cfg position (block,
  instruction index) is the linearisation of the Lc statement and
  continuation stack; the set of allocated slots equals the Lc scopes
  open. Index: Lc structural steps (`seq` reassociation, entering `block`
  and `loop`) and Cfg jumps, each decreasing a measure on the other side.
* **Totality.** `Linearise.ok` *(to prove)*: `Lc.Ok q → Cfg.Ok
  (linearise q)`, with `Cfg.check` (a decidable checker proved sound for
  `Cfg.Ok`) as the debugging aid.

### 3.3 The memory bridge (lane C)

* **Two semantics of one `Cfg` program.** `Cfg.lts gs E` (blocks) and
  `Cfg.flatLTS gs FL` (`IR/Cfg/Flat.lean`): flat bytes, one machine stack
  growing down from `Image.top`, globals at `FL.symAddr`, each
  activation's frame at the frame base `B` (the spike's `frameBase`)
  with slot `s` at `B - off s`, the rest of the frame reserved, values
  64-bit patterns, pointer operations as integer operations, `alloc` and
  `free` without effect on bytes, the environment's accesses checked
  against the reserved regions (the spike's `EnvBadAccess`, `EnvMem`,
  `envTop`, `StackReserved`). The flat semantics has no `EnvSpec`: the
  environment is unconstrained there, as on the machine; contract
  violations are `envBad` on the block side only, which `Improves`
  permits.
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
* **Statement.** `Bridge.correct` *(to prove)*: for every `FL` with
  `FL.WF gs` and initial memories with `Bridge.InitRel gs FL m₀ f₀`,
  `Refines (Cfg.flatLTS gs FL) (Cfg.flatInit FL f₀) (Cfg.lts gs E)
  (.wait [] m₀)`. And `Bridge.init` *(to prove)*: a loaded linked image
  (`LinkLoaded L st s₀`) of the emitted units, with linking well formed
  on the source (`C.Linked.WF`), has some `m₀` with `C.InitMem
  (srcOf units) m₀` and `InitRel gs FL m₀ (flatOf s₀)` (it uses lane E's
  `Emit.data`: our data bytes are the encodings of the `DataItem`s).
* **Totality.** Nothing to compute: the bridge changes no program.

### 3.4 Instruction selection (lane D): `select : Cfg.Unit → Mx.Unit`

* **What it does.** Each temporary becomes one virtual register, each
  block parameter an `Mx` block parameter, slots are kept. Each `Cfg`
  instruction at each type has a baseline tile: integer operators at
  their width (signed overflow is undefined in `Cfg`, so the wrapping
  machine operation refines it), division as `Mx.div` (undefined cases
  of `Cfg` are where the hardware faults), shifts as `Mx.shift` (the
  hardware masks; in range wherever `Cfg` is defined), comparisons and
  branches fused with their test, conversions as `movx`/`mov`, pointer
  operations as integer ones, slot addresses as `lea` of `Base.slot`,
  symbol addresses as `lea` of `Base.sym`, `alloc`/`free` as nothing,
  calls as `Mx.call`. Total by exhaustive matching; milestone 7 turns
  these tiles into the baseline rules of the rule DSL, whose coverage
  check is then this exhaustiveness.
* **Semantics** (`Backend/X64/Mx/Sem.lean`, lane D): `Mx.lts ms FL`, over
  the same flat memory and layout as `Cfg.flatLTS`, virtual registers
  holding 64-bit values, the same events and environment rules.
* **Relation.** Same memory, same stack and frames; each virtual
  register holds its temporary's flat value (its low bits, at the
  temporary's width); positions related tile by tile; index = the `Mx`
  instructions left in the current tile.
* **Statement.** `Select.correct` *(to prove)*: for every `FL`,
  `Refines (Mx.lts (gs.map select) FL) (Mx.init FL f₀) (Cfg.flatLTS gs
  FL) (Cfg.flatInit FL f₀)`; and `Select.slots`: selection keeps every
  function's slots and signature.
* **Totality.** `Select.ok` *(to prove)*: `Cfg.Ok g → Mx.Ok (select g)`.

### 3.5 Assignment and emission (lane E): `emit : Opts → Mx.Unit → (Mx.Func → Assignment) → Except CompileError Obj`

* **What it does.** For each function and its assignment (`spillAll`
  in milestone 3: every virtual register its own spill slot): the frame
  (`frameOf`: slots at their offsets, spill slots, the return address at
  `B - 8`, size a multiple of 16 minus 8 so that `rsp` is aligned at
  calls); the prologue (grow the stack, probing each new page as the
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
  `Program.check` (and `checkCodeModel .nonPic`), whose failure is the
  one internal error. The frame and call sequences move to the asm
  library's proved frames and calls when they are on its `main`
  (kim-em/lean-x86-64-asm#5); until then they are this lane's, behind
  `Backend/X64/Frame.lean`, so the switch is local.
* **Relation** (generalising `Spike/CodegenProof/Sim.lean`): at each
  `Mx` instruction boundary `rsp` is the flat stack pointer, each
  virtual register's value is at its location (`Assignment.loc`), the
  machine's mapped data bytes are the flat memory's except the frame's
  own bytes (spill slots, saved registers), the `pc` is the address of
  the instruction's sequence, the callee-saved registers and the
  pending boundary crossings (`ctl`) are related as in the spike; index
  = Kraken instructions left in the current sequence.
* **Statements** *(to prove)*: `Emit.correct`: if `emit` succeeds on
  every unit, the objects link with foreign components into `L`, and
  `LinkLoaded L st s₀`, then with `FL := Emit.layout L objs st`,
  `FL.WF gs` and `Refines (Open.lts (L.toImage st) (sigsOf …)) (.wait s₀
  []) (Mx.lts ms FL) (Mx.init FL (flatOf s₀))` for every valid
  assignment; `Emit.data` (our data bytes are the `DataItem`s'
  encodings at `L`'s addresses); `Assignment.Valid (spillAll f)`.
* **Totality.** `Emit.total` *(to prove)*: `Mx.Ok m → ∃ o', emit o m
  spillAll = .ok o'`, through `emit_check` (the asm library's checker
  accepts every emitted program).

### 3.6 Output, linking and the linked-image check (lane F)

The driver compiles each `.c` input (`frontend → compileUnit`), prints
`Obj.asm` with the asm library's printer (trusted), assembles with `as`
and links with the host linker, in link order. Then, on the linked
executable: an ELF reader (`Target/Elf.lean`) produces a `RawImage`; the
placement of each of our sections is read from its start label
(`ObjSection.start`, a local symbol kept in the symbol table); the
foreign components are the image's other sections and symbols, opaque
(`Link.opaquePiece`), with the arity of each foreign function our units
call taken from our declarations; `Link.link` gives `L`, and
`LinkCheck.check L R` must pass, or `lean-cc` fails (PLAN.md, *Testing*,
item 6). An independent disassembler (`objdump`) is compared with the
asm library's decoder on our code. `check_initMem` and the code checks
discharge the parts of `LinkLoaded` that are about the image's bytes;
what remains (the loader maps the sections as `RawImage.dataByte` says,
the stack and guard) is in `docs/TRUST.md`. The placeholder backend
(`Skeleton/Backend.lean`) is removed when the fixtures compile from their
`.c` sources.

## 4. The main theorems (milestone 3)

**As stated (lane G).** The statements are in `Main/Correctness.lean`
as definitions (`TotalStatement`, `RefinesStatement`,
`NoStuckStatement`, `SafeStatement`) until they are proved, and
`Main/Compose.lean` proves them from the lanes' lemmas (`Chain`,
`total_of_passes`). They differ from the sketch below in these points:
the units are a `List (Opts × Ast.Program)` (each unit with its options,
so no unit can be left out of the compilation by a short `opts`); the
link premise is `LinkedFrom compileUnit units bases foreign envRet L`
(`bases` one per object, foreign components marked foreign); the target
is `Open.lts (Open.image L st (ifaceOf units))` from `Open.init s₀`
under `Open.LinkLoaded` (`Link.LinkLoaded` and the boundary's
addresses); `ArityAgrees` is gone, since the open semantics takes the
widths of every boundary function from the source declarations
(`Open.ifaceOf`), not from the foreign components; and `Accepted` is a
parameter of `TotalStatement` until `WellTyped` exists. The source's
initial state is `C.openInit`'s (`∃ c₀, C.openInit (srcOf units) c₀ ∧
…`): the open C semantics' states carry the trace so far (`State × List
Event`), so a startup memory `m₀` gives `(.wait [] m₀, [])`, and a unit
whose static initialisers are undefined (`¬ C.StartupOK`) starts in
undefined behaviour; the target keeps no trace. Theorem 2' assumes the
intake predicate `Main.Intake` of each unit (`Slice1.InSlice1 ∧
Frontend.Typed1 ∧ Proof.Progress.Scoped1`), under which lane A proves
progress (`C.progress1_units`); the safe-program corollary assumes `Safe`
from every initial state of `C.openInit`. The pipeline checks between
passes (`Compile.checkLowered`: `Typed1`, `Scoped1`, `Lc.Ok`; a hook for
lane D's `ShapeExtra`), internal errors that correctness assumes and
totality owes (`total_of_passes`, docs/COMPLETENESS.md rows 6 to 8). The
whole-program corollary is not stated yet: see *Open points*.

In `Main/Correctness.lean` (lane G), stated over the trusted definitions
only (`C.openLTS`, `C.closedLTS`, `C.InitMem`, `C.Linked.WF`,
`C.EnvSpec`, `Open.lts`, `Link.link`, `Link.LinkLoaded`, `Sem.Refines`,
`Sem.Behaves`, `Beh.Improves`, `Slice1.InSlice1`, `Bounds1`, the
frontend's `WellTyped`) and the compiler (`compileUnit`). With

```lean
/-- The source program of a list of units. -/
def srcOf (units : List Ast.Program) : C.Linked := { target := Target.x86_64_linux, units }

/-- The totality premises: the frontend's judgement and the named source
predicates, each decidable and independent of the compiler. -/
structure Accepted (p : Ast.Program) : Prop where
  wellTyped : WellTyped p          -- lean-c-frontend, milestones 5 and 6
  slice : Slice1.InSlice1 p
  bounds : Bounds1 p

/-- A foreign component's functions take, in the target lifting, the
number of arguments our units declare them with. -/
def ArityAgrees (S : C.Linked) (c : Link.Component) : Prop :=
  ∀ d ∈ c.defs, d.func = true → ∀ n, S.declArity d.name = some n → d.arity = some n
```

**Theorem 1 (totality).**

```lean
theorem compile_total (o : Opts) (p : Ast.Program) (h : Accepted p) :
    ∃ obj, compileUnit o p = .ok obj
```

The artifact is `Obj`, which carries `obj.asm.check.isEmpty = true`: the
asm library's checker accepts it, so the assembler does not reject it.
The other toolchain failures are at their own boundaries (PLAN.md):
driver I/O, unresolved foreign symbols (`Link.link`'s `undefinedRef`),
final placement (relocation ranges, checked by `LinkCheck`), host
limits.

**Theorem 2 (refinement, separate compilation with foreign components:
the primary form).**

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
symbol resolution; `hwf` is the source's linking condition (one
definition, identical types), a premise on the link configuration.

**Theorem 2' (no unexpected stuck states).** Under the premises of
Theorem 2 and `∀ p ∈ units, Slice1.InSlice1 p`: the same `m₀`, and every
target behaviour is permitted by a source behaviour that is not
`.stuck` (the spike's `spike_no_stuck`), so a stuck target is possible
only after a prefix at which the source is `BadAfter`. Uses lane A's
`C.progress1`.

**Corollary (safe programs).** If moreover `Sem.Safe (C.openLTS (srcOf
units) E) (.wait [] m₀)` for every `m₀` with `C.InitMem`, every target
behaviour is a source behaviour, or an `envBad` extension, or a
permitted fault after a source prefix.

**Corollary (whole program).** With the foreign components the C
library and the startup files, the closed target (`Open.closedLTS`, the
startup's one `callIn main`, `retOut v` as `exit v`; lane G) refines
`C.closedLTS (srcOf units) E` from `.start m₀`. Proved from Theorem 2 by
a lemma that closing both sides preserves refinement.

`scripts/main-theorems.txt` then lists `compile_total`,
`compile_refines` and `compile_no_stuck` (module `Main`), replacing the
spike's three; the statement-dependency golden files are regenerated and
the changes to `docs/C-SEMANTICS.md`/`docs/TARGET-SEMANTICS.md` made in
the same PR (`docs/design/HYGIENE.md`).

### How they compose

With `lcs = lower <$> units`, `gs = linearise <$> lcs`, `ms = select <$>
gs`, `objs = emit …` (the components of `hc`; `compileWith` unfolds to
them), `FL = Emit.layout L objs st` and `f₀ = flatOf s₀`:

```
Open.lts (L.toImage st)         ⊑  Mx.lts ms FL             Emit.correct     (E)
Mx.lts ms FL                    ⊑  Cfg.flatLTS gs FL        Select.correct   (D)
Cfg.flatLTS gs FL               ⊑  Cfg.lts gs E             Bridge.correct   (C), FL.WF from Emit.correct,
                                                            InitRel and m₀ from Bridge.init
Cfg.lts gs E                    ⊑  Lc.lts lcs E             Linearise.correct (B)
Lc.lts lcs E                    ⊑  C.openLTS (srcOf units) E Lower.correct   (A)
```

each a `Refines` from the related initial states, chained by
`Sem.Refines.trans`. Theorem 2' adds `C.progress1` to the source end, as
`spike_no_stuck` does. Totality chains `Lower.total`, `Linearise.ok`,
`Select.ok` and `Emit.total`. The composition lives in `Main/Compose.lean`
(lane G); each lemma's exact statement is fixed by the owning lane's
first PR and agreed with lane G before its proof starts.

## 5. What the spike contributes

| Spike | Milestone 3 |
|---|---|
| `Sem/Behaviour.lean` (`LTS`, `Beh`, `Refines`, `BSim`, `BSim.refines`, `Refines.trans`) | used as is by every pass |
| `Spike/Mem.lean` | already superseded by `C/Mem.lean` |
| `Spike/Lang.lean`, `ConstProp*` | replaced: the C semantics, `Lc`, `Cfg`; constant propagation returns as milestone-8 SCCP on `Cfg` |
| `Spike/Flat.lean` | its design promoted into `IR/Cfg/Flat.lean` (flat bytes, `frameBase`, reserved regions, `EnvMem`, `EnvSP`, `envTop`, ordered environment accesses), with static slot offsets |
| `Spike/Bridge/*` | the invariant's shape (`TA`, `Inv`, `StateRel`, `InitRel`, `ExportReach`, `Inv.cons`) promoted into `Bridge/*`; the memory lemmas (`Ops`, `Access`, `Ptr`, `Reserved`) ported to `C.Mem` |
| `Spike/Codegen.lean` | replaced by selection, assignment and emission; kept: `rsp` equals the flat stack pointer at instruction boundaries, a probe for each new stack extent, padding to 16 before calls, relative branch targets. Dropped: zeroing slots (C objects start indeterminate), the stubs for externals (linking puts foreign functions in the image) |
| `Spike/CodegenProof/*` | the Kraken toolkit (`Instr`, `Exec`, `Steps`, `Wp`, `Bytes`, `Guard`, `Exhaustion`, `Env`, `React`, `Diverge`, `Trace`, `Layout`, `Compile`'s `labels_of_compile`/`extent_of_compile`) generalised into `Proof/Emit/*`, as copies; the spike's files stay untouched |
| `Spike/EndToEnd.lean`, `LinkedSingle.lean` | milestone-2 evidence; leave `main-theorems.txt` when Theorems 1, 2, 2' arrive |
| `Target/X64.lean`, `Loaded.lean`, `Link.lean`, `LinkCheck.lean` | kept; `Target/Open.lean` adds the `C.Event` boundary on top (D7) |

## 6. Growth

* **Milestone 7 (SSA, proved allocator, rule-based selection).** SSA
  construction is a `Cfg → Cfg` pass establishing `Cfg.Ssa` (block
  parameters already have the simultaneous-transfer semantics); there is
  no separate destruction pass: selection keeps block parameters as
  `Mx` block parameters, and the parallel moves on edges are emission's,
  under the allocator's assignment. The allocator is an `Mx.Func →
  Assignment` with `Assignment.Valid` proved, replacing `spillAll` inside
  `Backend.x64.emit`; registers become `Loc.reg`, emission's proof is
  already for every valid assignment. Selection's tiles become DSL rules,
  each an IR pattern, the `Mx` sequence and side conditions, proved
  against `Mx`'s semantics, whose instructions are proved against Kraken
  in emission; tiling terminates structurally; coverage is a build-time
  check.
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
* **Later language slices.** New `Sty`s (floats, then their registers in
  `Mx`), new `Instr`s (volatile accesses as their own instruction, so the
  event correspondence is by construction), aggregates lowered in `lower`
  with the shared classifier, varargs and stack arguments (removing
  `Bounds1`).

## 7. Work breakdown

Seven lanes. Each owns exactly the files listed (new files in its
directories included); `VerifiedCC.lean`'s import list is append-only by
any lane. Tests for a lane's modules are its own files. Changes to the
trusted base (`C/`, `Target/`, `docs/C-SEMANTICS.md`,
`docs/TARGET-SEMANTICS.md`, `docs/TRUST.md`, `Main/Correctness.lean`) go
through `needs-human-review` PRs.

**Lane A — Lowering and the C side.**
Owns `VerifiedCC/IR/Types.lean`, `IR/Expr.lean`, `IR/Instr.lean`,
`IR/Lc.lean`; new `IR/Expr/Sem.lean` (evaluation of `Expr` over `C.Val`),
`IR/Instr/Sem.lean` (instruction rules over `C.Mem`, shared with lane B),
`IR/Lc/Sem.lean`, `IR/Lc/SemTests.lean`; `Compile/Lower.lean`; new
`Frontend/Bounds1.lean`, `Frontend/Typed1.lean`; new `Proof/Lower/*`,
`C/Progress.lean` (proofs only; no change to the C definitions).
Delivers `Lc.lts`, `Lc.Ok`, `Lower.correct`, `Lower.total`,
`C.progress1`.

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
`Select.correct`, `Select.slots`, `Select.ok`.

**Lane E — Frames, calls and emission.**
Owns `Backend/X64/Alloc.lean`, `Backend/X64/Emit.lean`,
`Backend/X64/Obj.lean`, `Backend/X64.lean`; new `Backend/X64/Frame.lean`,
`Backend/X64/Seq.lean` (the Kraken sequence of each `Mx` instruction),
`Proof/Emit/*` (the generalised Kraken toolkit). Delivers `emit`,
`frameOf`, `Emit.layout`, `Assignment.Valid`, `Emit.correct`,
`Emit.data`, `emit_check`, `Emit.total`.

**Lane F — Driver, output and the linked image.**
Owns `Driver/*`, `tests/run.sh`, `tests/fixtures/`, `tests/slice1/`,
`tests/lean/DriverTests.lean`; new `Target/Elf.lean` (ELF reader to
`RawImage`), `Target/Foreign.lean` (placement from start labels, foreign
components from the image), `scripts/disasm-compare.sh`; extensions of
`Target/LinkCheck.lean` (trusted base); the removal of
`Skeleton/Backend.lean` and, once the fixtures compile from `.c`,
`Skeleton/Fixture.lean` and `Skeleton/Ast.lean`. Delivers `.c` → `.s` →
`.o` → linked executable through `compileUnit`, the check in the
delivery path, and the four-way gcc interop tests on the fixtures.

**Lane G — Statements, composition and hygiene.**
Owns `Main/Correctness.lean`, new `Main/Compose.lean`,
`Compile/Pipeline.lean`, `Compile/Error.lean`, `Backend/Target.lean`; new
`Target/Open.lean` (D7) with its section of `docs/TARGET-SEMANTICS.md`;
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
| C → D, E | `FlatLayout`, `FrameLayout`, `FlatLayout.WF`; `Cfg.flatLTS`; flat `Expr` evaluation | `Bridge/Layout.lean`, `IR/Cfg/Flat.lean`, `IR/Expr/Flat.lean` |
| D → E | `Mx` syntax; `Mx.lts`; `Mx.Ok` | `Backend/X64/Mx.lean`, `Backend/X64/Mx/Sem.lean` |
| E → F | `Obj`, `ObjSection.start`, `Obj.component` | `Backend/X64/Obj.lean` |
| E → C | `Emit.data` (data bytes of the image) | `Proof/Emit/Data.lean` |
| G → E, F | `Open.lts` (the target with `C.Event`) | `Target/Open.lean` |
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
5. **Trusted base early:** `Target/Open.lean` (G) and the `LinkCheck`
   extensions (F) go to human review as soon as they are written; the
   statements of Theorems 1 and 2 in `Main/Correctness.lean` follow when
   the lanes' top-level lemma statements are agreed.
6. **Waiting on other repositories:** `WellTyped` (lean-c-frontend 5, 6)
   for the final form of Theorem 1 (lane A's `Typed1` bridges the gap);
   the asm library's frames and calls (lean-x86-64-asm 5) for lane E's
   switch to its building blocks; neither blocks starting.

## 8. Open points

* ~~`Open.lts` and callbacks: the spike's lifting has one `envRet` label
  for every call in~~. Resolved (lane G, `Target/Open.lean`): each
  `callIn` pushes a return address of the environment's choice in foreign
  code, recorded in its `env` frame, and `retOut` happens when control
  reaches it. Calls in are by address, at the entries of `Open.ifaceOf`;
  a static function's entry is at `Open.localLabel unitTag name`, which
  lane E must use for its label.
* ~~The C semantics identifies callbacks by symbol name~~. Resolved (PR
  10's fourth review, lane G3): `C.Event.callIn` carries the callee's
  address (`C.CallInTarget`), and so does `Open.Step.callIn` (the address
  of the entry's label). Two units' escaped static functions of one name
  are two callees on both sides.
* The environment's return address of a call in is no foreign function's
  address (`Open.ForeignRet`, lane G3, found by lane E): otherwise
  `retOut` and `extCall` both apply at it. Chosen over a priority between
  the two steps, which would mislabel either a return or a call
  (TARGET-SEMANTICS.md, *Known gaps*). Lane E's `RetNotExt` is
  `ForeignRet`'s second half.
* The target's interface ties `Image.ext` to the units' declarations
  (lane G3): `Open.extOf` takes the prototyped declarations, and
  `Open.extOf_lookup` proves that for well-formed units the signature
  intercepted is every prototyped declaration's. That a compiled call's
  argument widths are its callee's declared parameter widths is the
  lowering's and selection's (lanes A, D, E: the chain from the C call
  through `Mx.callExt`'s `abiArgs`).
* `Open.LinkLoaded` now asks a guard of at least a page
  (`Boundary.guard`, `Open.guardMin`; lane E's prologue probe) and
  `Open.objsFit` (foreign definitions of the objects our units declare
  are at least as large as the declarations; lane E's `Open.Private ⊆
  FlatLayout.Private`). Both are loader/link facts the driver must
  establish: the loader chooses the stack (`Link.Linked.Stack`), and
  `objsFit` is a Boolean of the linked program and the units, which the
  driver's link check is to run (lane F, not yet wired in).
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
* `Bounds1` is the only new source predicate; any further one needs a
  stated reason here and in `docs/COMPLETENESS.md`. (`Typed1` and
  `Scoped1` are not totality premises: they are facts of the frontend's
  output, checked by the pipeline, which `WellTyped` is to imply.)
* The closed corollary must assume that the units define `int main(void)`
  with external linkage (the closed C semantics boots only that form,
  `C.MainDef`; otherwise it has no boot step), as the closed target does
  (`Open.CStep.boot` boots only `Open.mainEntry`, at the label `main`).
* **Premises of the composition still open** (`Main/Compose.lean`,
  fields of `Chain` besides the lanes' lemmas):
  - `Bridge.Correct` (lane C, `Bridge/Correct.lean` on m3-laneC3) takes
    `FL.WF gs`, `InitRel`, `ProgOk gs`, `FuncSymsUnique gs` and
    `FreshAllocs' gs E m₀` of the linearised units `gs` (chain field
    `bridge_correct`). Discharges: `FL.WF` is `layout_wf` (owed by lane C
    with lane E's layout facts); `InitRel` and `m₀` are `bridge_init`
    (lane C's `Bridge.init`, owing `StartMem`/`DataImage` from the loaded
    image; `C.InitMem.envBytes` now lets the environment's static data
    hold whole pointers, so foreign data with relocated addresses has a
    startup memory); `ProgOk` is owed from `Lc.Ok` and the lowering's
    types through `Linearise.ok` (`prog_ok`); `FuncSymsUnique` is owed
    from `C.Linked.WF` and `Typed1`'s distinct symbols (`syms_unique`);
    `FreshAllocs'` is lane B3's `Linearise.freshAllocs` for `Lc.Ok` units
    (`fresh_allocs`, m3-laneB3 5a2bada, `Proof/Linearise/Fresh.lean`).
  - The semantic gaps lane C2's `Bridge.correct` (d9413b4) still takes as
    premises are closed by the semantics and drop when lane C3 ports to
    main: `CallInNamesUnambiguous` (call-ins by address),
    `IdleAllowed E` (forbidden silent divergence is the violation
    `C.Step.envIdleBad`, so `Open.Step.envIdle` during any external call
    has a source counterpart: the `envBad` behaviour), `EnvAllocOwnedBad`
    (`C.Mem.ValidAddr` makes an environment allocation over a live
    revealed block of the units a violation, C test
    `env_alloc_over_unit_bad`), and `TermStep.RetNoneVoid` (lane D2: the
    flat and `Mx` semantics leave a missing return value arbitrary).
  - `Select.correct` (lane D2, 2cdb811) takes `∀ g ∈ gs, Cfg.Ok g ∧
    ShapeExtra g`, `FL.WF gs` and the stack mapped in `f₀` (chain field
    `select_correct`). `Cfg.Ok` is `Linearise.ok` (`cfg_ok`, lane B3),
    `FL.WF` is `layout_wf`, the stack is `InitRel.stackMapped`
    (`stack_mapped`, lane C2's `Bridge/Start.lean`), and `ShapeExtra` is
    the **hook** `sel_ok` in `Compile.compileWith`: m3-laneD2 is not
    merged into lane G3, because it predates PR 10's third and fourth
    reviews and its `Mx` semantics finds call-ins by name
    (`findByName`), which `C.Event.callIn` by address breaks; lane D3
    ports it, and lane G then adds `ShapeExtra.check` to the pipeline.
  - `Emit.correct` (lane E, `EmitCorrectStatement`, m3-laneE3 4bf80d2):
    the chain's field `emit_correct` has its shape plus the premise
    `Mx.Ok` of the selected units, which the chain derives from
    `Select.ok_of_cfgOk` (`mx_ok`: `Cfg.Ok ∧ ShapeExtra`). Lane E's
    `emitCorrect_of_hyps` gives it from `EmitHyps`; `RetNotExt` is now
    `Open.ForeignRet`'s second half and the guard size is
    `Open.Boundary.guard`. The `FlatLayout.WF` conjunct is a separate field
    (`layout_wf`). Lane E's obligations need `RetW` at each call in: every
    return of the function the environment calls has the width
    `entriesOf` gives the entry. Owed by lane G, from the lowering's
    signature (`Lower.sigOf` of the C return type, whose width is
    `C.abiWidth`, as `Open.abiSig` takes it), `Lc.Ok`'s return check
    (`Stmt.check`), and linearisation and selection keeping the
    terminators' types (lane C2's `ProgOk.rets`); not provable on this
    branch until `Mx` and the lowering are merged.
  - Where the owed chain fields can be proved: `prog_ok`, `syms_unique`,
    `layout_wf` and `RetW` are about predicates that lanes C and E
    define (`Bridge.ProgOk`, `Bridge.FuncSymsUnique`, `FlatLayout.WF`,
    `Emit.layout`, lane E's `RetW`), applied to lanes A and B's `lower`
    and `linearise`. On lane G's branch these are placeholders (`lower`
    always fails, `linearise` drops the functions), so the fields could
    only be "proved" vacuously, which proves nothing about the real
    passes. They are proved at integration, once those branches are
    merged and ported to main: `prog_ok` from `Lc.Ok` through
    `Linearise.ok` and the lowering's types; `syms_unique` from
    `C.Linked.WF.oneDef` and `Typed1`, with `localLabel` keeping static
    symbols apart; `layout_wf` from lane E's layout facts; `RetW` from
    `Lower.sigOf`, `Lc.Ok`'s return check and `ProgOk.rets`.
  - Totality of emission (lane E's `Emit.total'`) needs `CheckSpec` (the
    asm library's checker accepts emission's fragment; owed upstream,
    kim-em/lean-verified-asm#14) and `NamesOk'` of the selected unit:
    the unit tag a plain label (`Opts.TagOk`, now a premise of
    `TotalStatement`: the driver must choose tags such as `u1`), plain
    symbol names without `.`, distinct symbol labels, alignments at most
    `2 ^ 16`, frames and sizes below `2 ^ 63`, every referenced symbol
    declared, valid data-initialiser names, and (an emission gap) no
    immediate `2 ^ 63`. `total_of_passes` takes it as `names_ok`, owed
    from the source predicates and the tag (lanes A and E).
* The lanes' semantics and lemmas (m3-laneA-correct, m3-laneA-progress,
  m3-laneC2) are against the C semantics before PR 10's third review:
  the open state without the trace, contracts without the log. They do
  not build on m3-slice c38c71f (`IR/Cfg/Sem.lean`: `Contract.allowed`
  now takes the log), so lane G2 has not merged them; it carries lane
  A's definitions that the statements and the pipeline use (`Typed1`,
  `Bounds1`, `Scoped1`, `Lc.Ok`) verbatim. Each lane's lemma is to be
  restated with the trace (for example `Main.Progress1Units`, the shape
  of `C.progress1_units` from `(.wait [] m₀, [])`).
