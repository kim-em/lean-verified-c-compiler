# DWARF variable locations with a proved validator (milestone 11, D2)

Status: **design; nothing here is built yet.** This is the design note that
docs/design/HARDENING.md asks for before D2's first PR ("D2b1 onwards:
variable locations. *Design pending: fixed in its own design note before
its first PR*"). It was written against main `6708021bd` (25 Dec 2026).

PLAN.md stays the authority (*The compiler*, *Debug information*;
*Testing*, items 5 and 7). So does HARDENING.md, for the trust
classification (section 3, *Variable locations*), the exit criteria
(section 7, *Debug information*) and the ruled subset (section 9,
Q11 (a)). Where this note and either of them differ, they win and this
note is wrong. The open points are in section 9, each with a
recommendation. A recommendation becomes binding only when the
coordinator rules on it.

No other compiler's source, verified compiler or formal C semantics was
consulted. The sources are DWARF 5 and DWARF 4, as registered in
docs/SOURCES.md by HARDENING.md, and the host's `gdb` and GCC used as
black boxes.

## 1. What is claimed

PLAN.md: "location lists for parameters and locals. A proved validator
checks that each location entry describes a register or stack slot
holding the variable's value under the simulation relation. It covers
DWARF expressions, pieces, PC ranges and inline scopes. Claim only the
subset the validator covers."

Q11 is ruled (a) (coordinator, 20 Dec). The subset is:
- a register (`DW_OP_reg0`…`DW_OP_reg16`, and `DW_OP_regx` for the
  vector registers);
- an `%rsp`-relative slot (`DW_OP_breg7 k`);
- `DW_OP_piece` composites of those;
- over half-open PC ranges;
- for the *active* frame only, validated at every instruction boundary
  of each range.

CFA-relative forms and caller frames are a later extension, after the
CFI rows are verified. A debugger reaches a suspended caller's frame
through the CFI rows (decision 63:a, unverified), so a caller frame's
values are outside the claim, even when its location entries are ours.

The claim, for an entry of variable `v` with range `[lo, hi)` and
location `L`, made of every validated entry of every compiled function:

> At every reachable machine state of a covered execution whose
> program counter is an instruction boundary in `[lo, hi)` of our code,
> with the active frame the one the entry describes, the composed
> simulation relates the state to a source state in which `v`'s object
> is in its lifetime. Every byte of that object that is determinate at
> that source state equals the byte `L` denotes. For a pointer byte, it
> equals the byte of the target address the bridge assigns it.

Two readings of HARDENING.md section 3 are fixed here.
- **Determinacy is per byte.** A location list is static, and whether a
  value is determinate is a property of the run. So an entry claims
  nothing about an indeterminate byte. An uninitialised `int x;` has
  its location from the start of its lifetime, and a debugger shows
  whatever its slot holds, as with GCC. HARDENING.md's sentence "a
  location is claimed only for an object … whose source value at that
  state is determinate" is met byte by byte, not by gaps in the ranges.
  The bridge's `ByteRel` (`.undef` relates to any byte) is exactly this
  reading.
- **"The related source state" is existential.** The simulations are
  backward (COMPILER-ARCH.md D6), and the source is nondeterministic:
  the order of evaluation, the `LoadChar.pick` cases, and the
  `initS`/`Step.initIndet` choice at a declaration without an
  initialiser. So the claim is about some source state that the
  composed relation pairs with the machine state on that execution, not
  about every source state with the same trace.

Not claimed in D2's first slices (each is a later extension in section
8, or out of scope):
- objects with static storage duration: globals and `static` locals,
  whose DWARF form `DW_OP_addr` is outside Q11's subset (section 9, O1);
- variable length arrays and other dynamic allocations, which have no
  fixed `%rsp` offset;
- compound literals, which have no source name;
- the hidden result pointer of a function returning in memory, which is
  not a C variable;
- caller frames.

## 2. What the compiler does today

The facts the design rests on. Citations are to main `6708021bd`.

- **Every named automatic object is a slot, at every level.**
  - Lowering puts each parameter and local of a function in a slot, with
    `SlotId` the index in `params.map (·.var) ++ locals`
    (`Compile/Lower.lean`, `funcScalar` and `funcMem`, `slotOf`; on the
    proof side `funcCtx` and `funcVars`, `Proof/Lower/CodeFunc.lean`).
  - No local becomes a temporary.
  - `-O1` and `-O2` add only `fold`, `cmpbr` and selection's optional
    rules (`Compile/Opt/Pass.lean`'s `schedule`; `Backend/X64/Rules/Opt.lean`).
    None removes a slot access.
  - Slot promotion (M8's M3) is on main, but not enabled.
- **Slot identity survives every pass.**
  - The lowering relation is `SlotR slotOf σ locals`
    (`Proof/Lower/SimAlloc.lean`): the Lc slot of `x` is bound to `x`'s
    block.
  - Linearisation keeps the slot map (`cact`, `Proof/Linearise/Corresp.lean`).
  - SSA leaves slots alone (`middleFunc_slots`).
  - Selection maps `.slot s` to `Base.slot s`, and register allocation
    and destruction keep `Func.slots` (`Func.rename_slots`, `Destruct.unit`).
  - Emission's frame gives each slot an offset (`Frame.ofFunc`, `frameOf`).
- **The name is not kept.** `SlotDecl` holds the id, size, alignment,
  `regLike` and type, not the variable. The frontend's `LocalVar` has a
  `name` unique within the function, the C identifier `source` (empty
  for a compound literal) and the declarator position `loc`. A scope is
  the `locals` list of the enclosing `Stmt.block`, lowered to
  `Lc.Stmt.scope`.
- **Lifetimes have no code.** Cfg's `alloc` and `free` produce no `Mx`
  code: selection stutters over them. So a lifetime's start and end
  have no program counter of their own.
- **The stack pointer is fixed in the body.** There is no frame pointer
  (`%rbp` is allocatable), no `push` or `pop` in a body, and no dynamic
  frame (`Emit.NoDynForms`). Calls store stack arguments in the
  reserved outgoing area, and only the `call`'s own push moves `%rsp`,
  into the callee.
  - At every instruction boundary of a function body, `%rsp` is `B - size`
    (`FrameOK.sp`, `Proof/Emit/Correct.lean`).
  - Slot `s` is at `%rsp + Frame.rspOff fr (off s)`, the constant
    `size - off s`.
  - `%rsp` moves only in the prologue (`grow`'s probed steps), in the
    epilogue (`shrink`, `ret`) and across a `call`.
- **Parameters arrive in registers.** From the function's entry until
  the entry block's `paramStores` (`Backend/X64/Select.lean`), a
  parameter's slot does not yet hold the argument.
  - Before the prologue's `paramMove`, the argument is in its argument
    register (`%rdi`…`%r9`, `%xmm0`…`%xmm7`) or at `[B + 8j]`.
  - After it, the argument is in its virtual register's home, a callee-saved
    register or a spill slot.
  - Selection's relation `R.entry` relates the pre-store `Mx` memory to
    flat memory that already holds the argument.
- **The emission relation is per `Mx` instruction.** `Match`
  (`Proof/Emit/Correct.lean`) holds in three kinds of state: before
  each `Mx` instruction (`BodyAt`), at the function's entry
  (`EntryAt`), and just after a call (`ContAt`). It does not hold at the
  machine-instruction boundaries inside one `Mx` instruction's emitted
  sequence.
  - Memory agrees off the reserved bytes: `MemAgree.agree`, with `R`
    being `Mx.accReserved`.
  - Slot bytes are not reserved, so they agree byte for byte.
- **Line rows.** D1b1 carries a position for each `Mx` instruction and
  terminator (`IR.PosTable`). Emission expands it to one position per
  directive (`codePos`) and inserts a `.loc` where the row changes
  (`Lines.locate`). Instruction sizes do not depend on the layout, so
  each instruction's offset from its function's label is known at
  emission time.

## 3. The location forms D2 emits

At `-O0`, and at today's `-O1` and `-O2`, every claimed variable is in
its slot whenever it is in its lifetime.

- **One slot entry per lifetime interval.** For each lifetime interval
  of `v`'s slot `s`, intersected with the body (section 4), the entry is
  `DW_OP_breg7 (size - off s)`, with a `DW_OP_piece` only when the type
  needs it (it does not for any scalar or aggregate in a slot).
- **The parameter entry window** (D2b2's second part). From the
  function's entry to the end of the prologue, a parameter is in its
  argument register. Between `paramMove` and its `paramStores` store, it
  is in its virtual register's home. These are register entries,
  `DW_OP_reg*`, or `DW_OP_breg7` for a spill home whose offset is fixed
  in the body. A parameter wider than one register, such as a two-eightbyte
  structure passed in two registers, is a `DW_OP_piece` composite.
  These are the only register and piece forms before D2g.
- **Nothing in the prologue's growing frame or in the epilogue.** There,
  `%rsp` moves by up to 4096 bytes per step, so a slot entry would need
  one range per step. The first slice claims nothing for locals there.
  For a parameter, its argument register stays valid through the
  `grow` steps (they write only `%rsp`), so the window entry covers
  them.

D2g adds, per optimisation pass, entries in registers and pieces for
promoted slots, and D2h adds inline scopes (section 8).

## 4. Ranges

A range is a set of machine-instruction boundaries of one function. D2
computes it on `Mx`, then maps it to PCs by the same per-directive walk
as `codePos`.

**Lifetime.** Since `alloc` and `free` have no code, lifetime is a static
fact of the Cfg.
- D2b1 annotates each Cfg instruction and terminator with the set of
  slots *definitely allocated* there. That is a forward must-analysis
  over the Cfg's `alloc` and `free`: allocated on every path from the
  entry, and not freed since.
- Selection carries the set to each `Mx` instruction it emits, as D1b1
  carries positions: a `ScopeTable` beside the `PosTable`, which no
  semantics reads.
- A boundary is in `s`'s lifetime when the `Mx` instruction after it has
  `s` in its set. For a terminator, the set before the terminator is
  used.
- A path that leaves a scope by `goto` past a `free`, or enters one by a
  jump that `Enter.block` allocates on, is handled by the must-analysis
  itself. The validator re-checks the annotation (section 5), so a wrong
  annotation is a rejection, not a false claim.

**Boundaries inside a sequence.** `Match` holds only between `Mx`
instructions. Inside one instruction's emitted sequence, a slot's bytes
are unchanged until the sequence's store to that slot, if it has one.
- D2c excludes from `v`'s ranges every interior boundary of a sequence
  that writes `v`'s slot. Such a sequence is a store whose address is
  `Base.slot s`, a call whose outgoing writes reach it, or a copy.
- Interior boundaries of other sequences stay in the range, under a
  lemma D2b2 proves: a sequence that does not write `s` leaves `s`'s
  bytes as they were at its start.
- A store through a pointer register that may alias `v` is handled at
  the source. Such a store is to `v`'s block, and the related source
  state is the one before the store's `Mx` instruction until that
  instruction completes. So the boundaries inside its sequence are
  excluded too: any sequence with a store whose address is not
  provably another slot's.

**Calls.** At the boundary just after a call returns (`ContAt`), `Match`
holds again, with the environment's writes to `v` (when `v`'s address
escaped) reflected in the source memory through the `envStep` events.
While the callee runs, our frame is not the active one, so the claim
does not apply.

**Lexical blocks.**
- Each C block with locals becomes a `DW_TAG_lexical_block` whose
  ranges are the boundaries at which all of its variables are in their
  lifetimes, together with the boundaries of its nested blocks.
- A variable's DIE is the child of its block's DIE, so `gdb` resolves
  shadowed names (C17 6.2.1p4) to the innermost scope.
- The validator checks the block ranges against the same analysis
  (section 5). The claim for a lexical block is only that its ranges
  lie within its variables' lifetimes.

## 5. The validator and its soundness

**The validator (D2c)** is a decidable check over the prepared `Mx`
unit, the emission's frame and sequence layout, and the proposed
entries. It is not trusted: its soundness is proved. It accepts an entry
`(v, [lo, hi), L)` only if every boundary in the range meets the
conditions for its form.

For a slot entry, at every boundary in the range:
1. `v`'s slot is `s` by the variable table (D2b1, section 6), and `L` is
   `DW_OP_breg7 (size - off s)` for the function's frame.
2. The boundary is in the body: after the prologue and before the
   epilogue, so `%rsp = B - size`.
3. `s` is in the definitely-allocated set there, re-derived by the
   validator from the Cfg (not taken from the annotation).
4. The boundary is not an interior boundary of a sequence that may
   write `s` (section 4).

For a register or home entry, the parameter window: the boundary is
between the function's entry and `v`'s `paramStores` store, and `L`
names, at that point, the argument register or `v`'s virtual register's
home under the assignment.

For a lexical block, every boundary in its ranges has all of the block's
variables in their lifetimes.

Rejections are a failure of the build under the zero-rejection rule
(PLAN.md *Testing*, item 7): `lean-cc` reports an internal error.
Emission never drops an entry silently to pass. Shrinking a range to
what the validator accepts is part of the producer (D2e1), before
validation.

**Soundness (D2d)**, `validate_sound`. For every accepted entry and
every machine state reachable on a covered execution at a boundary in
its range, with the active frame the entry's, the composed relation
relates the state to a source state with:
- `v` in its lifetime;
- `v`'s block's determinate bytes equal to the bytes `L` denotes (with
  pointer bytes as the bridge maps them).

This is the claim of section 1.

The proof composes per-pass facts:
- **Lowering:** `SlotR` gives that `v`'s block is the Lc slot's.
- **Linearisation:** `cact` keeps the slot map and the memory.
- **The bridge:** `ActRel.slots` gives the slot's flat address, and
  `MemInv.contents` the byte relation.
- **Selection and emission:** `R`, `Match`, `MemAgree.agree` and
  `FrameOK.sp` give the machine address `rsp + size - off s` and byte
  equality at `Mx` boundaries.
- **The sequence lemma** of section 4 extends that to the interior
  boundaries the validator keeps.

The lifetime part comes from the Cfg's `alloc`/`free` structure and the
slot map's `live` list, through the same relations.

## 6. Variable identity (D2b1, D2b2)

- **D2b1** adds a `VarTable` per function: `List (SlotId × VarInfo)`,
  with `VarInfo` holding the C identifier (`LocalVar.source`), the
  declarator position (`LocalVar.loc`), the type and the enclosing
  scope's id. It is produced by lowering from `funcVars` and `slotOf`,
  and carried through every pass beside the function, as `PosTable` is.
  No semantics reads it.
  - What D2b1 proves: the table is `slotOf`'s graph restricted to
    variables with a nonempty `source`. A compound literal has no
    entry, and two variables never share a slot.
  - It also adds the scope tree, from `Stmt.block`'s `locals`, and the
    Cfg must-analysis of section 4.
- **D2b2** carries the table and the analysis's sets through selection,
  register allocation and destruction (`ScopeTable`). It proves the
  sequence lemma of section 4, and the relation at the parameter window
  that `R.entry` and `EntryAt` leave implicit: at each boundary from the
  entry to the `paramStores` store, the parameter's value is in its
  argument register or its home.

Because slot ids are indices that every pass keeps, D2b1 and D2b2 change
no relation. They add the tables and their invariants.

## 7. Output and read-back

- **D2e1, the DWARF producer** (untrusted). It writes the compilation
  unit's DIEs and location lists:
  - `DW_TAG_subprogram`, `DW_TAG_lexical_block`, `DW_TAG_formal_parameter`
    and `DW_TAG_variable`, with `DW_AT_location` a location-list
    reference;
  - `.debug_loclists` under DWARF 5 (`-gdwarf-5`, the default of `-g`),
    and `.debug_loc` under `-gdwarf-4`;
  - the type DIEs for every type a claimed variable has.

  It needs the companion's debug sections on the printed path
  (HARDENING.md section 8; drafted, waiting for Kim's ledger 227). The
  line program stays the assembler's, from the `.loc` rows of D1b2.
- **D2e2 and D2e3 (TRUSTED)** read the object's `.debug_info`,
  `.debug_abbrev`, `.debug_loclists` or `.debug_loc`, `.debug_addr` and
  `.debug_str_offsets` back. They check that the location entries are
  exactly the validated ones: the same variables, ranges after
  relocation against the object's code labels, and expressions. They
  extend D1b3b-ii's `Driver.DebugRead`, and any other DWARF the object
  carries for a variable is refused.
- **D2e4 (TRUSTED)** does the same on the linked program, in the checked
  link and `--check-image`. The ranges must be the validated ones at the
  linked addresses.
- **D2f** is the `gdb` oracle (Testing item 5) at the observation points:
  calls, volatile accesses, and breakpoints on marked statements.
  - Under `-g` at every accepted level, each variable `gdb` reports as
    available must have the value the same program has at `-O0` under
    `lean-cc`.
  - At `-O0`, the reference is the C program's own observable value at
    that point, from a fixture that prints it.
  - It also measures availability per corpus program. That sets the
    availability targets Q11 (a) leaves to D2f.

## 8. The PR series

Refining HARDENING.md section 5's table. TRUSTED marks a PR under that
document's section 3 rule.

| PR | Goal | Trust | Needs |
|---|---|---|---|
| D2a | the meaning of a variable location: the interpreter of the subset for the active frame, and the claim of section 1 with its per-byte determinacy and existential source state. Exact text to the coordinator | TRUSTED (new VerifiedCCSpec definitions, docs/TRUST.md) | nothing |
| D2b1 | the variable table, the scope tree and the Cfg must-analysis, with their lowering invariants | not trusted | nothing |
| D2b2 | the tables through selection, register allocation and destruction; the sequence lemma; the parameter window's relation | not trusted | D2b1 |
| D2c | the validator of section 5 | not trusted | D2a, D2b2 |
| D2d | `validate_sound` | not trusted | D2c |
| D2e1 | the DWARF producer of section 7 | not trusted | D2d, D1b3b (landed), the companion's debug sections |
| D2e2, D2e3 | the object read-backs, DWARF 5 then DWARF 4 | TRUSTED (Driver, docs/TRUST.md, tests/run.sh's `debug` area) | D2e1 (D2e3 also D2e2) |
| D2e4 | the linked read-back | TRUSTED (Driver, docs/TRUST.md) | D2e2, D2e3 |
| D2f | the `gdb` oracle and the availability measurement | not trusted (tests) | D2e2, D2e3, D2e4 |
| D2g | locations under each optimisation pass, starting with slot promotion (M3), which first makes a variable live in a register | not trusted | D2f, milestone 8's passes |
| D2h | inline scopes, `DW_TAG_inlined_subroutine` | TRUSTED (the read-backs' readers) | D2g, milestone 8's inliner, the companion's inline DIEs |

The extensions outside D2's exit, each proposed in section 9:
- static storage (`DW_OP_addr`, O1);
- VLAs (`DW_OP_breg7` with a run-time offset is not expressible, so a
  saved pointer slot and `DW_OP_deref`, outside Q11's subset, O2);
- the prologue and epilogue (one range per `grow` step, O3).

## 9. Open points (for the coordinator)

- **O1: objects with static storage duration.** Their location is
  `DW_OP_addr` of the symbol, which is outside Q11's ruled subset.
  - (a) Leave them out of D2. `gdb` still finds globals through the
    symbol table, without DWARF types.
  - (b) Add `DW_OP_addr` for them as a later extension. Its validation
    is the symbol's address in the checked image, which
    `--check-image` already establishes.
  - Recommendation: (a) for D2's exit, with (b) tracked.
- **O2: VLAs.** A VLA's address is held in a slot after its allocation
  (docs/design/VLA.md), so its location is that slot's contents,
  `DW_OP_breg7 k; DW_OP_deref`, outside the subset.
  - (a) Claim no location for a VLA.
  - (b) Extend the subset with `DW_OP_deref` of a validated pointer
    slot.
  - Recommendation: (a), with VLAs shown as unavailable.
- **O3: the prologue and the epilogue.**
  - (a) Claim nothing there for locals, and keep the parameter window's
    register entries.
  - (b) Give each `grow` and `shrink` step its own range, with the
    offset adjusted.
  - Recommendation: (a). The prologue's rows are the definition's
    line (`Backend/X64/Lines.lean`), so `gdb`'s `break f` normally
    stops at the first row after them, past the prologue. (b) then
    helps only stepping by instruction, or a body whose first statement
    shares the definition's line.
- **O4: determinacy is per byte, and the source state is existential.**
  Section 1's two readings of HARDENING.md section 3 go into D2a's
  exact text. They match what the simulations give and what a debugger
  shows, but they are readings, and the coordinator should confirm them
  with D2a's text.
  - Recommendation: confirm both.
- **O5: the reference for D2f's values at `-O0`.** PLAN.md compares an
  optimised build's values with `-O0`'s. At `-O0` itself, D2f needs an
  independent reference.
  - (a) Fixtures that print each observed variable at its observation
    point, compared with `gdb`'s report.
  - (b) GCC `-O0 -g` under `gdb` on the same source, compared variable
    by variable.
  - Recommendation: (a), with (b) as a cross-check. GCC's layout of a
    value is its own, but its printed values for defined programs must
    agree.
