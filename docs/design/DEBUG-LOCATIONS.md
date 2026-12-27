# DWARF variable locations with a proved validator (milestone 11, D2)

Status: **design; nothing here is built yet.** This is the design note
that docs/design/HARDENING.md asks for before D2's first PR ("D2b1
onwards: variable locations"). It was written against main `6708021bd`
(25 Dec 2026). The coordinator ruled its open points O1 to O6 on 25 Dec
(section 9).

PLAN.md stays the authority (*The compiler*, *Debug information*;
*Testing*, items 5 and 7). So does HARDENING.md, for the trust
classification (section 3, *Variable locations*), the exit criteria
(section 7, *Debug information*) and the ruled subset (section 9,
Q11 (a)). Where this note and either of them differ, they win and this
note is wrong.

No other compiler's source, verified compiler or formal C semantics was
consulted. The sources are DWARF 4 and DWARF 5, as registered in
docs/SOURCES.md by HARDENING.md, the System V AMD64 psABI's DWARF
register numbering, and the host's `gdb` and GCC used as black boxes.

## 1. What is claimed

PLAN.md: "location lists for parameters and locals. A proved validator
checks that each location entry describes a register or stack slot
holding the variable's value under the simulation relation. It covers
DWARF expressions, pieces, PC ranges and inline scopes. Claim only the
subset the validator covers."

### The subset

Q11 is ruled (a) (coordinator, 20 Dec).

**Registers.** `DW_OP_reg0`…`DW_OP_reg15`, which are the psABI's DWARF
numbers 0 to 15 for the sixteen general-purpose registers
(`Backend/X64/Emit.lean`'s `dwarfReg`), and `DW_OP_regx 17`…`32` for
`%xmm0`…`%xmm15`.
- DWARF register 16, the return-address column, is never a location.
- A register location denotes the register's low `n` bytes, `n` being
  the object's size, which must fit in the register.

**Slots.** An `%rsp`-relative slot, `DW_OP_breg7 k`, denoting the `n`
bytes at `%rsp + k`.

**Pieces.** `DW_OP_piece` composites of those, whose piece sizes sum to
the object's size.

**Scope of the claim.**
- The locations are over half-open PC ranges, and only for the *active*
  frame.
- Each is validated at every machine-instruction boundary of each
  range.
- CFA-relative forms and caller frames are a later extension, after the
  CFI rows are verified.
- A debugger reaches a suspended caller's frame through the CFI rows
  (decision 63:a, unverified), so that frame's values are outside the
  claim, even where its entries are ours.

### The claim

This is D2a's statement. It is written to be read on its own, and goes
into Kim's digest with D2a's text.

> **What a variable location means.** Take a program compiled by
> `lean-cc` with `-g` and run on a machine. Stop it at any instruction
> of a compiled function at which the debug information gives a
> variable `v` of that function a location. The debugger reads `v`'s
> bytes from that location: a register, a stack slot, or a combination
> of them.
>
> The guarantee concerns the run up to that point, provided the source
> program has not yet done something undefined and the environment (the
> C library, the caller, the operating system) has kept its contract so
> far. For such a run, there is one execution of the C program that the
> compiler's correctness proof pairs with the machine's run up to that
> point. In that execution, all of the following hold:
> - `v`'s object exists: the stop is inside its lifetime.
> - Every byte of `v` that has a determinate value in that execution
>   equals the byte the debugger reads. A pointer's bytes are those of
>   the address the compiled program uses for the object it points to.
> - The same C execution serves every variable given a location at
>   that stop, so the values shown together are values the C program
>   holds together.
>
> Nothing is claimed about a byte the C program has not determined, for
> example the bytes of `int x;` before its first assignment: the
> debugger shows whatever the slot holds, as it does for GCC's code. A
> location is never given outside the object's lifetime. Where the
> compiler cannot prove a location, the variable is shown as optimised
> out.

This fixes two readings of HARDENING.md section 3, which the coordinator
confirmed (O4).

- **Determinacy is per byte.** A location list is static, and whether a
  value is determinate is a property of the run. So an entry claims
  nothing about an indeterminate byte.
  - This is the bridge's `ByteRel` (`Bridge/Rel.lean`): `.undef`
    relates to any byte.
  - The claim is about representation bytes (C17 6.2.6.1p4). Padding
    bytes and the bytes of an incomplete pointer representation are
    determinate only as the C memory has them.
  - HARDENING.md section 3 is amended with this PR to say the same.
- **The witness is tied to the stop's position** (coordinator, 25 Dec,
  after D2a's first review). A source state with the run's trace alone
  is not enough: within an event-free stretch it could be one from
  before an assignment, where the variable is still indeterminate. So
  D2a2's claim also asks the witness to be at the source position the
  debugger displays for the stop, read back from the line rows (D2e0).
  The form of that position is Kim's ruling, ledger 230, still
  pending: (b3) the statement's position, or (b2) the full expression's,
  which needs its position carried in the C semantics' expression
  states. Under (b3) the position is not the continuation's alone: the
  state carries the current statement (`State.stmt`), and a sequence
  continuation the remaining ones, so it can name a next statement
  while the current one still runs. Which state or origin information
  gives the position in each covered case is part of that design, and
  bare statements' positions also depend on D1b4 (HARDENING.md).
  Either way, a lag remains among source states with the same
  displayed position, such as the iterations of an event-free loop at
  one point. D2a2 states that residual. A step counter in the position,
  which would remove it, was rejected: the machine carries no such
  count.
- **What "the same displayed position" means.** The debugger displays
  a line row: a file, a line and a column. The emitter writes column 0
  and one row per source line (`Backend/X64/Lines.lean`), so distinct
  source points share a row: in `int x; x = 7; return x;` on one line
  the assignment and the `return` have one row, though the variable's
  value differs between them (C17 6.5.16.1p2, 6.8p4); a prefix map or
  the placeholder row can merge positions of different files or lines
  too. D2a2 will require only that the witness's position has the
  stop's displayed row, so the residual lag covers every source state
  whose position has that row, distinct statements on one line among
  them; D2d must establish that the row at each covered stop's address
  is the row of the position of the source state the bridge relates
  the stop to. A claim that told such statements apart would need the
  producer to write rows that differ for them (columns, say), a further
  producer dependency that is not planned.
- **Pointer bytes.** Every stored pointer fragment, `.frag p j` at any
  offset of any object (byte 7 of `p` copied to byte 0 of an `unsigned
  char`, say), is claimed as byte `j` of the address that one placement
  of the stop's memory, the same for every byte of the stop, gives `p`,
  also when `p`'s pointee is dead; a stored integer byte (`.int`) is
  compared as it is, also in a pointer object. That dead pointees'
  fragments are compared unconditionally is the coordinator's ruling
  (P1.2 (a)) over the repository's model of representations, which keeps
  a stored byte stable (docs/C-SEMANTICS.md), not a requirement of C17:
  6.2.4p2 makes the pointer's value indeterminate when its pointee's
  lifetime ends, and 6.2.6.1p4 and 7.24.2.1p2 let a byte be copied while
  the pointee lives, but neither asks that a later character read of
  the dangling pointer object recover its old bits. D2d needs the
  bridge's flat addresses to be such a placement. A stronger form,
  where the placement also puts each variable with a slot location at
  that slot's machine address, is a possible strengthening at D2d
  (Q-b).
- **The source execution is existential.** The simulations are backward
  (COMPILER-ARCH.md D6), and the source is nondeterministic: the order
  of evaluation, the `LoadChar.pick` cases, and the `initS` versus
  `Step.initIndet` choice at a declaration without an initialiser. So
  the claim is about some source execution that the composed relation
  pairs with the machine's run. It is *one* such execution for the
  whole stop, not one per variable. If an unspecified choice allows
  only `(a, b) = (0, 1)` or `(1, 0)`, a stop showing `(0, 0)` is a
  violation (C17 5.1.2.3p3, 6.5p3).

**The covered prefix.** The claim is over the machine run's prefix that
`Sem.RefinesBy` matches before an excuse, under the main theorems'
premises (`VerifiedCCSpec/Correctness.lean`).
- An excuse is a source prefix ending in undefined behaviour or in
  `envBad`.
- After an excuse the target may continue at a valid PC with no live
  source object, and nothing is claimed there.

**Well-formed entries.** Each accepted entry interprets successfully at
every boundary of its range: every register and slot it names exists,
and its pieces cover exactly the object's bytes. This holds whether or
not any byte is determinate. So a location that fails to evaluate, or
misses a piece, is a rejection, not a vacuous claim.

### Not claimed in D2's first slices

- objects with static storage duration (O1: the first follow-up after
  D2e1, section 8);
- variable length arrays and other dynamic allocations (O2: no
  location);
- the prologue and the epilogue, for locals and for parameters (O3, and
  section 3);
- any level whose pass set D2g has not yet covered (section 8, D2d);
- compound literals, which have no source name;
- the hidden result pointer of a function returning in memory, which is
  not a C variable;
- caller frames.

A variable left out still gets a DIE where its declaration would shadow
another (section 4, *Scopes*). It then has no `DW_AT_location`, so
`gdb` shows it as optimised out instead of finding the outer one.

## 2. What the compiler does today

The facts the design rests on. Citations are to main `6708021bd`.

**Every named automatic object is a slot, at every level.**
- Lowering puts each parameter and local of a function in a slot, with
  `SlotId` the index in `params.map (·.var) ++ locals`
  (`Compile/Lower.lean`, `funcScalar` and `funcMem`, `slotOf`; on the
  proof side `funcCtx` and `funcVars`, `Proof/Lower/CodeFunc.lean`).
- No local becomes a temporary.
- `-O1`, `-O2`, `-O3`, `-Os` and `-Og` add only the Cfg passes of
  `Compile/Opt/Pass.lean`'s `schedule` (`fold`, `cmpbr`) and
  selection's optional rules (`Backend/X64/Rules/Opt.lean`). None
  removes a slot access. Slot promotion (M8's M3) is on main but not
  enabled.

**Slot identity survives every pass.**
- Lowering: `SlotR slotOf σ locals` (`Proof/Lower/SimAlloc.lean`) binds
  the Lc slot of `x` to `x`'s block.
- Linearisation keeps the slot map (`cact`, `Proof/Linearise/Corresp.lean`).
- SSA leaves slots alone (`middleFunc_slots`).
- Selection maps `.slot s` to `Base.slot s`.
- Register allocation and destruction keep `Func.slots`
  (`Func.rename_slots`, `Destruct.unit`).
- Emission's frame gives each slot an offset (`Frame.ofFunc`, `frameOf`).

**A slot binding is not liveness.** An activation's slot map
(`Cfg.Act.slots`) and its live list are separate. A slot keeps its
binding after its block is freed, and a loop can bind the same slot to
a fresh block. Liveness is membership of the *current* block in the
live list, with the block alive in memory.

**The name is not kept.**
- `SlotDecl` holds the id, size, alignment, `regLike` and type, not the
  variable.
- The frontend's `LocalVar` has a `name` unique within the function, the
  C identifier `source` (empty for a compound literal) and the
  declarator position `loc`.
- A C block's storage is the `locals` list of its `Stmt.block`, lowered
  to `Lc.Stmt.scope`. That list is the block's allocations, not its
  scope: two blocks can both have empty lists, and the list has no
  point of declaration.

**Lifetimes have no code.**
- Cfg's `alloc` and `free` produce no `Mx` code: selection stutters over
  them.
- Linearisation emits them explicitly on every transfer that enters or
  leaves a scope: a `goto`'s exit frees and entry allocations are
  instructions on its path (`Compile/LineariseTests.lean`).
- Parameters are bound at the call's entry (`BindParams`), with no
  `alloc` instruction.

**The stack pointer is fixed in the body.**
- There is no frame pointer (`%rbp` is allocatable), no `push` or `pop`
  in a body, and no dynamic frame (`Emit.NoDynForms`).
- Calls store stack arguments in the reserved outgoing area, and only
  the `call`'s own push moves `%rsp`, into the callee.
- At every instruction boundary of a function body, `%rsp` is `B - size`
  (`FrameOK.sp`, `Proof/Emit/Correct.lean`), and slot `s` is at the
  constant `%rsp + (size - off s)` (`Frame.rspOff`).
- `%rsp` moves only:
  - in the prologue, by `grow`'s probed steps of at most 4096 bytes;
  - in the epilogue, by `shrink`'s steps of up to `2 ^ 30` bytes, then
    `ret`;
  - across a `call`.

**Parameters reach their slots late.** A parameter's slot holds the
argument only after the synthetic entry block's `paramStores`
(`Backend/X64/Select.lean`). Before that, the argument is in one of two
places:
- **Before the homes are written:** in its argument register
  (`%rdi`…`%r9`, `%xmm0`…`%xmm7`), or, from the seventh INTEGER
  parameter on, in the caller's stack area at `[B + 8j]`.
- **After the prologue's `paramMove` and `stackParamMove`** (which
  itself uses `%rcx`): in its virtual register's home, a callee-saved
  register or a spill slot.

At the slot level, selection's `R.entry` relates the pre-store `Mx`
memory to flat memory that already holds the argument. So before the
store, the slot agrees with neither Cfg nor C.

**The emission relation holds only at some boundaries.** `Match`
(`Proof/Emit/Correct.lean`) has a running branch with three kinds of
state:
- before each `Mx` instruction or terminator of a block (`BodyAt`);
- at a nonvariadic function's entry (`EntryAt`, which requires
  `a.fn.va = none`);
- at a continuation (`ContAt`): just after a call, and after a volatile
  load's access.

It also has separate wait and fault branches. It does not hold at the
other machine-instruction boundaries inside one `Mx` instruction's
emitted sequence, nor at a variadic function's entry code. Off the
reserved bytes (`MemAgree.agree`, with `R` being `Mx.accReserved`),
machine memory agrees with `Mx` memory, and slot bytes are not
reserved. That is a statement about machine versus `Mx` memory, not
about `Mx` versus Cfg or C.

**Positions are partial.** D1b1's `PosTable` gives a position to each
positioned `Mx` instruction and terminator. Synthetic code has `none`
and continues the current row: the entry block's moves, SSA
destruction's split blocks and the post-branch trampolines. Emission
expands the table to one entry per directive (`codePos`), and
instruction sizes do not depend on the layout, so each instruction's
offset from its function's label is known at emission time.

## 3. The location forms D2 emits

**Slot entries.** For a variable in its slot: `DW_OP_breg7 (size - off s)`.
- There is one entry per contiguous run of certified boundaries in the
  function's layout (section 5). A variable can need several entries:
  its lifetime can be split by block layout, and by the holes of
  section 4.
- For a parameter, the runs start only after its `paramStores` store has
  completed.

**Parameters before that point** get no location in D2's first slices:
neither the argument register nor the home. The windows are short:
the prologue and the entry block's moves. Certifying them needs a
per-parameter carrier at each boundary (an argument register until its
home is written, then the home, with `stackParamMove`'s use of `%rcx`
and the stack parameters' moving displacement `8 + 8j` to `size + 8j`
in between), and a relation for variadic entries, where `EntryAt` does
not hold. That is the extension D2b3 in section 8.

**Nothing in the prologue or the epilogue** (O3, ruled (a)). There,
`%rsp` moves, and a step's offset alone would not show that the
storage is in its lifetime: lowering can free a block's locals before
control reaches the epilogue.

**Registers and pieces in the body** first appear with D2g, when slot
promotion puts a variable in a register (section 8). Before D2g, the
interpreter, the validator and the read-backs cover registers and
pieces on hand-built fixtures only. No compiled parameter is passed in
two registers today: an aggregate parameter is refused by the intake
(`tests/intake/reject/struct-param.c`).

## 4. Ranges, lifetimes and scopes

A range is a set of machine-instruction boundaries of one function. D2
computes it on `Mx`, then maps it to PCs with the per-directive walk of
`codePos`.

### Lifetime

Since `alloc` and `free` have no code, lifetime is a static fact of the
Cfg that selection receives.

**The analysis.** D2b1b computes, at each Cfg instruction and
terminator, the set of slots *definitely allocated* there. It is a
forward must-analysis:
- seeded at the function's entry with the parameters' slots;
- `alloc` adds and `free` removes;
- meets are intersections.

It relies on linearisation having made every scope entry and exit an
explicit `alloc` or `free` on the transfer's own path, including a
`goto` out of or into a block (C17 6.2.4p6, 6.8.6.1p1). D2b1b proves
that this analysis's sets agree with the activation's live slots under
`Linearise.Rel`.

**Origins.** Selection, register allocation and destruction carry, for
every `Mx` instruction and terminator they emit, its *origin*: the Cfg
point it came from, or `none`. This is the `OriginTable`, beside the
`PosTable`, which no semantics reads.
- A synthetic instruction has the origin its construction justifies.
- The entry block's moves have the function's entry.
- A split block's moves have the edge's source terminator.
- A trampoline has the branch it serves.
- Where no origin is justified, the origin is `none`, and the boundary
  is unavailable for every variable.

### Holes inside tiles

`Match` holds only at the boundaries of section 2. Selection's `R.run`
relates a state in the middle of a source-aligned tile (the `Mx` code
one Cfg instruction selects) to the flat state at the tile's start.

A boundary is a *hole* for `v` when it lies strictly after the first
machine instruction of a tile that may modify `v`'s bytes and at or
before that tile's last instruction. At a hole, the slot can hold part
of the new value. An example is `x = y` for a two-word structure, where
`copyTile` has written `x.a` but not `x.b`.

A tile may modify `v` when it contains any memory effect whose byte
range is not proved disjoint from `v`'s slot. Disjointness is computed
from the effective address and the width. The effects are:
- a store (ordinary, volatile or atomic);
- a read-modify-write (`xchg`, `lock xadd`, a compare-exchange);
- the `va_start` and `va_copy` tiles' stores;
- a call.

A store through a pointer register is disjoint only when the address is
provably another slot's, or a global's. Otherwise it may alias `v` and
is not disjoint.

Holes are excluded from `v`'s ranges. The boundaries of other tiles
stay. For those, D2b2 proves the debug relation of section 5.

### Calls

These are the cases at a call:
- **Before the call,** while its arguments are set up: those writes go
  to the outgoing area, which is not a slot. The call tile is a hole
  for `v` only from its `call` instruction on, and only if `v`'s address
  has escaped.
- **During the call,** our frame is not active, and nothing is claimed.
  That includes a callback that re-enters the same function: it has its
  own active activation, whose entries are checked as any other.
- **After the return** (`ContAt`), `Match` holds again. The
  environment's writes to an escaped `v`, during the call (`envStep`),
  at its return (`extRet`'s operations) or by a callback in between,
  are in the source memory through those events. That includes a
  callee's write through a hidden result pointer into a caller's slot.

### Scopes

DWARF's lexical blocks and a variable's place in them control which
declaration `gdb` finds for a name (C17 6.2.1p4).

**The scope tree.** D2b1a builds it from the AST's block occurrences, not
from the blocks' allocation lists (`Lc.Func.dbg`, `Compile/LowerDbg.lean`):
- each `Stmt.block` occurrence is a scope, the half-open range of the
  nodes of its lowering (a `Lc.Stmt.scope`) in the lowered body's
  pre-order (the lowered tree's order: a `for`'s step follows its body);
- a variable's scope is the block in which it is declared, and its
  declaration point the node of its `Stmt.init` (C17 6.8p3);
- formal parameters are children of the subprogram.

**Visibility.** Each declaration's *visibility* is separate from its
object's lifetime. It is the set of source points from just after the
completion of its declarator to the end of its block (C17 6.2.1p4, p7):
the nodes from its declaration point (the `Stmt.init` node, which holds
the initialiser and no code of the declarator) to the end of its
scope's range (`DbgInfo.visible`;
a parameter's is the whole body). It changes only at declaration
points and block ends, statement boundaries, so it is the same at
every point of one full expression, whichever position ledger 230
gives a stop. A node index is carried to each Cfg instruction by the
node table (D2b1a', beside the position table) and from there to each
`Mx` boundary by the origin table (D2b2).
- In `int x = 1; { use(x); int x = 2; use(x); }` the inner `x` is
  alive at the first `use` but not visible there, so the first stop
  shows the outer `x`.
- A jump over a declaration does not make it visible earlier.

**Lexical blocks.**
- A `DW_TAG_lexical_block`'s ranges are the boundaries whose origin is
  inside the block.
- A variable's entries are limited to boundaries where it is both alive
  and visible.
- A shadowing declaration with no location (a block-scope `static`
  before O1's follow-up, a VLA) still gets its DIE in its block, with
  no `DW_AT_location`, so `gdb` does not show the outer variable there.

## 5. The validator and its soundness

### The validator (D2c)

A decidable check. It is not trusted: its soundness is proved. Its
inputs are:
- the Cfg unit that selection received;
- the prepared `Mx` unit with its origin, variable and scope tables;
- the emission's frame and sequence layout;
- the proposed entries.

It re-derives the lifetime analysis and visibility from the Cfg and
the scope tree, and does not trust D2b1b's annotations. It checks the
origin table against selection's and preparation's construction
(D2b2), so a boundary cannot be bound to the wrong Cfg point.

**First, the shape of the entries.**
- Every entry's endpoints are certified boundaries of one function, or
  that function's end label.
- `lo < hi`.
- A variable's entries are pairwise disjoint.
- A lexical block's ranges lie within its parent's.

**Then each boundary in a slot entry's range** must satisfy all of:
1. `v` is the variable the table binds to slot `s`, and `L` is
   `DW_OP_breg7 (size - off s)` for this function's frame, with the
   object's size.
2. The boundary is in the body, after the prologue and before the
   epilogue, so `%rsp = B - size`.
3. The boundary's origin is a Cfg point where `s` is definitely
   allocated and `v` is visible. For a parameter, the point must also
   be after its `paramStores` store.
4. The boundary is not a hole for `v`.

**For a lexical block,** every boundary in its ranges has its origin
inside the block's scope.

Rejections fail the build under the zero-rejection rule (PLAN.md
*Testing*, item 7): `lean-cc` reports an internal error. Shrinking a
range to what the validator will accept is the producer's job (D2e1),
before validation. The validator never drops an entry.

### The debug relation (D2b2)

`DbgAt` relates a machine state at any boundary of our code to the
source state that section 1 names. It is defined from the run's prefix:
- the `Match` state at the last `Mx` or continuation boundary;
- the instructions executed since, within one tile;
- the tile's selection state under `R.run`.

D2b2 proves, for boundaries that are not holes, that the slot bytes
there equal those at that `Match` state. A tile that does not modify `v`
leaves them as they were.

### Soundness (D2d)

`validate_sound`: for every accepted entry, every machine state on the
covered prefix at a boundary of its range with the entry's activation
active, and one related source state for the whole stop (`DbgAt`):
- `v`'s current block is in the activation's live list and alive;
- its determinate bytes equal the bytes `L` denotes, with pointer bytes
  as the bridge maps them;
- `L` interprets successfully with exactly `v`'s size;
- for a lexical block, the stop's source point is inside the block's
  scope.

The proof composes per-pass facts:
- **Lowering:** `SlotR` gives `v`'s block as the Lc slot's.
- **Linearisation:** `cact` keeps the slot map and the memory, and the
  analysis's sets agree with the live slots (D2b1b).
- **The bridge:** `ActRel.slots` gives the slot's flat address, and
  `MemInv.contents` the byte relation.
- **Selection and emission:** `R`, `Match`, `MemAgree.agree` and
  `FrameOK.sp` give the machine address `%rsp + size - off s` and byte
  equality at `Match` states.
- **`DbgAt`:** extends that to the other non-hole boundaries.

D2d proves this for `-O0`, whose composition has no Cfg pass
(`passesAt_schedule_O0`). Section 8 says how the other levels follow.

## 6. Variable identity (D2b1a, D2b2)

**D2b1a** adds a `VarTable` per function: `List (SlotId × VarInfo)`
(`IR/Dbg.lean`, on `Lc.Func.dbg` with the scope tree). The `VarInfo`
holds:
- the C identifier (`LocalVar.source`);
- the declarator position (`LocalVar.loc`);
- the type;
- whether it is a formal parameter;
- for a block-scope object, its scope in the scope tree and its
  declaration point.

The table is produced by lowering from the function's objects in slot
order (`funcVars`, whose index is the slot), by a walk of the AST and
its lowering together, as the positions are (`LowerPos`). No semantics
reads it. Where the lowered body is not of the shape the walk expects,
the subtree's blocks get no scope and its objects no declaration
point: they are then visible nowhere, which claims less.

D2b1a proves (`LowerDbg.tables_rows` … `tables_decl`):
- each row is the `i`-th object, the slot lowering gives it, with its
  identifier, declarator position and type, and `param` exactly for the
  parameters;
- two rows never share a slot;
- an unnamed object (a compound literal, a GNU range designator's
  temporary) has no row;
- each scope's range lies in its parent's, the parent first;
- a row with both a scope and a declaration point has the point in its
  scope's range.

The walk, not a proof, gives the scope and declaration point of a row;
a row may have neither (an object with no executable declaration, as
one the frontend keeps from a discarded `sizeof(({ int x = 1; x; }))`),
and is then visible nowhere. The last two invariants hold by
normalisation (a range is cut to its parent's, a point outside its
scope dropped); the corpus test compares the walk's raw output with the
tables, and the scopes with an independent enumeration of the body's
`scope` nodes. D2b1a'
carries the node indices through linearisation and the Cfg passes
(the node table, beside `PosTable`), and D2b1b adds the lifetime
analysis of section 4.

**D2b2** carries the tables through selection, register allocation and
destruction, and preserves each binding. It proves:
- that the origin table is the construction's (section 4);
- the `DbgAt` relation of section 5.

Because slot ids are indices that every pass keeps, neither PR changes
an existing relation.

## 7. Output and read-back

**Levels and versions.**
- Variable information is emitted at debug level 2 (`-g`, `-g2`), for
  DWARF 4 and 5.
- At level 1 there are line tables only, as GCC does at `-g1`.
- At `-gdwarf-2` and `-gdwarf-3`, line tables only, with no variable
  DIEs (O6, ruled (a)).
- `-g0` emits nothing.
- Each choice is recorded and replayed with the existing
  `debugLevel` and `dwarfVersion` (docs/DRIVER.md).

**D2e1, the DWARF producer** (not trusted). It writes the C compilation
unit:
- `DW_TAG_compile_unit`, with `DW_AT_stmt_list` referencing the
  assembler's line program;
- `DW_TAG_subprogram`;
- `DW_TAG_lexical_block`, with `DW_AT_ranges`;
- `DW_TAG_formal_parameter` and `DW_TAG_variable`, with
  `DW_AT_location` a location-list reference;
- the type DIEs of every claimed variable's type.

The sections:
- **DWARF 5:** `.debug_loclists` and `.debug_rnglists`, with
  `.debug_addr` and `.debug_str_offsets` as needed.
- **DWARF 4:** `.debug_loc` and `.debug_ranges`.

Declarations in headers need their files in the line program's file
table, so the producer adds every declaration file to `Program.files`,
under the same prefix maps as D1b3b. The C CU replaces the assembler's
own CU, as HARDENING.md's D1b3 describes.

D2e1 needs the companion's debug sections on the printed path
(HARDENING.md section 8; drafted, ledger 227).

**D2e2 and D2e3 (TRUSTED)** read the object's DWARF 5, then DWARF 4,
back. The expected entries are not read from the object. They are
regenerated by replaying the compile (`CUnit.compileRecorded`, whose
assembly hash already binds the replay to the object), and the
replay's validated entries are compared with the object's.

The comparison binds:
- each variable's name, type tree and DIE ancestry;
- its location expressions and ranges after relocation against the
  object's code labels;
- each lexical block's ranges;
- the string, address and range sections those fields use.

It applies to the CUs of recorded units. Other CUs in the object, such
as a GCC unit in a partial link, pass through unchecked. Units are
matched by their records, not by file and directory names, which prefix
maps can make collide. The existing policies of D1b3b-ii stay:
- compressed sections are refused;
- `--strip-debug` delivers no claim, and says so in its notice.

**D2e4 (TRUSTED)** does the same on the linked program, in the checked
link and `--check-image`, at the checked image's addresses. A unit
whose sections the link discarded delivers no claim, and its DIEs must
be gone.

**D2f, the oracle** (Testing item 5).
- **Observation points.** Each is a call `obs(k)` of an opaque
  external function, with a stable id `k`, placed in the source and
  compiled in.
- **Breakpoints and stops.** `gdb` breaks on `obs`, and the stop is
  read in the caller's frame after `finish`. That is the active frame
  again, at the boundary after the call. Each stop is identified by
  `k`, its hit ordinal and its activation, recursive and callback
  stops included.
- **Expected values.** They come from a second build of the same source
  in which `obs(k)` is replaced by a call that prints the observed
  variables. It is compiled at `-O0`, and only for fixtures whose
  observed values are unique, with no unspecified order affecting them
  (C17 6.5p3). Pointers are compared by the object they point to, not
  by their numeric value. Indeterminate objects are not observed by
  printing, which would read them (C17 6.3.2.1p2).
- **Cross-check.** GCC `-O0 -g` under `gdb` on the same fixtures (O5),
  where its printed values must equal the expected ones.
- **Availability.** Measured against a predeclared list of eligible
  variable and stop pairs per fixture. An absent stop is a failure, an
  optimised-out value counts against availability, and a wrong value is
  a separate failure.
- **The every-boundary claim** is tested apart from `gdb`, on
  instruction addresses. Validator fixtures check entries at:
  - half-open endpoints;
  - a parameter's store;
  - a structure copy's first store;
  - a split edge;
  - an unknown-alias store;
  - shadowing;
  - the neighbouring valid boundaries of each.
- **The read-backs' tests.** Each has a positive case and mutations of
  an otherwise valid artifact, each with its expected verdict: a
  changed expression, a shifted range, a changed DIE parent or type,
  and a deleted entry.

## 8. The PR series

This refines HARDENING.md section 5's table. TRUSTED marks a PR under
that document's section 3 rule.

| PR | Goal | Trust | Needs |
|---|---|---|---|
| D2a1 | the interpreter of the subset for the active frame (`Dwarf.VarLoc.read`) | TRUSTED (a new VerifiedCCSpec definition, docs/TRUST.md) | nothing |
| D2e0 | the line rows read back: `.debug_line` decoded to its sequences, and a lookup from a code address to the file, line and column of the row whose interval holds it (from its row's address to the next row's, the last one to the sequence's `end_sequence`), with object addresses relocated and linked ones as placed | TRUSTED (Driver, docs/TRUST.md) | D1b3b (landed) |
| D2a2 | section 1's claim, with the witness tied to the stop's displayed source position (ledger 230) | TRUSTED (new VerifiedCCSpec definitions, docs/TRUST.md) | D2a1, D2e0, ledger 230 |
| D2b1a | the variable table, the scope tree and visibility on `Lc`, with their lowering invariants | not trusted | nothing |
| D2b1a' | linearisation generic in its annotations; the node table through linearisation and the Cfg passes | not trusted | D2b1a |
| D2b1b | the lifetime analysis, with its agreement with the live slots under `Linearise.Rel` | not trusted | nothing |
| D2b2 | the tables through selection, allocation and destruction; the origin table; `DbgAt` | not trusted | D2b1a', D2b1b |
| D2c | the validator of section 5 | not trusted | D2a2, D2b2 |
| D2d | `validate_sound` at `-O0` | not trusted | D2c |
| D2e1 | the producer of section 7 | not trusted | D2d, D1b3b (landed), the companion's debug sections |
| D2e2, D2e3 | the object read-backs, DWARF 5 then DWARF 4 | TRUSTED (Driver, docs/TRUST.md, tests/run.sh's `debug` area) | D2e1 (D2e3 also D2e2) |
| D2e4 | the linked read-back | TRUSTED (Driver, docs/TRUST.md) | D2e2, D2e3 |
| D2s | static storage: `DW_OP_addr` (O1's follow-up) | TRUSTED (the subset's extension, the read-backs) | D2e4 |
| D2f | the oracle, the availability measurement and the every-boundary fixtures | not trusted (tests) | D2e2, D2e3, D2e4 |
| D2b3 | the parameter windows: argument registers, homes and stack parameters, and the variadic entry relation | not trusted | D2d |
| D2g | each accepted level by its actual pass set: `-O`/`-O1`, `-O2`, `-O3`, `-Os`, `-Og` | not trusted | D2f, the passes' own simulations |
| D2h | inline scopes | TRUSTED (the read-backs' readers) | D2g, milestone 8's inliner, the companion's inline DIEs |
| D2p | the compile-time measurement: the whole compiler with `-g` and the validator on `sqlite3.c`, at most 3× `gcc -O1`, per-pass time and peak memory, the validator's among them (HARDENING.md section 7) | not trusted (measurement) | D2f, milestone 12's SQLite build |

**Levels.** Until D2g covers a level, the producer emits variable DIEs
at that level with no `DW_AT_location`: names and types, no claim. The
levels above `-O0` run `fold` and `cmpbr` and selection's optional
rules, whose simulations must be shown to keep slot bytes and the
origin table before their locations are claimed.

D2g states, per pass:
- the obligation when a live variable changes representation (from its
  slot to a register under promotion, with its new entries certified on
  each side of the change);
- its body register and piece entries;
- its availability.

D2g covers every accepted level, and a deferral needs Kim's scope
ruling (HARDENING.md section 7).

**D2h** requires an identity per inline instance, with its own origin,
ranges and locations. Two inlined calls of one callee share an abstract
declaration but not their values, and an observation tells them apart.

**D2s, static storage** (O1, ruled (a): out of D2's exit, the first
follow-up after D2e1). `DW_OP_addr` needs only a relocation in the
debug section. What blocks it:
- the extension of Q11's subset to `DW_OP_addr`, a coordinator ruling;
- a binding from each source declaration (a global, or a block-scope
  `static`, whose lowered name is not its C identifier) to the symbol
  and the prevailing definition the link resolves it to (C17 6.2.2p2,
  6.2.4p3);
- D2e4's linked read-back, which checks the relocated address in the
  image.

## 9. Open points

Ruled by the coordinator on 25 Dec:

- **O1: objects with static storage duration.** *Ruled (a):* out of D2,
  recorded as D2s, the first follow-up after D2e1 (section 8). Without
  DWARF, `gdb` finds a global only through the symbols the image
  retains. A stripped image retains none, and a block-scope `static`'s
  symbol does not carry its C name in its scope.
- **O2: VLAs.** *Ruled (a):* no location. A VLA's address is held in a
  virtual register whose home is chosen later (docs/design/VLA.md), and
  a location for it would need `DW_OP_deref` and a placement and
  live-instance proof of its own.
- **O3: the prologue and the epilogue.** *Ruled (a):* nothing is
  emitted for locals there, nor, in D2's first slices, for parameters
  (section 3; D2b3 adds the parameters' windows). The prologue's rows
  are the definition's line (`Backend/X64/Lines.lean`), but D1 writes
  no explicit prologue-end marker, so where `gdb`'s `break f` stops is
  its own heuristic. A stop inside the prologue shows the variables as
  optimised out.
- **O4: the readings of section 1.** *Ruled:* both confirmed.
  Determinacy is per byte, and the source execution is existential
  over related source executions, one for the whole stop.
- **O5: the reference for D2f.** *Ruled:* printing fixtures,
  cross-checked against GCC `-O0 -g` (section 7).

- **O6: DWARF 2 and 3.** *Ruled (a):* `-gdwarf-2` and `-gdwarf-3`,
  which are accepted today, give line tables only, with no variable
  DIEs (section 7). This keeps every accepted invocation building, and
  claims nothing that is not checked. docs/DRIVER.md's `-g` text says
  so when D2e1 lands. The options not taken were refusing `-g2` with
  those versions, and emitting DWARF 3's `.debug_loc` with its own
  read-back.
