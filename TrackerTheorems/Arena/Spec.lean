/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Arena.Program
import TrackerTheorems.Statements

/-!
# arena: the arena's capacity, in C and in machine code

The tracker's `arena` (`scripts/tracker/classics/arena.c`,
docs/TRACKER.md, *Theorems*), on its frozen unit's target, x86-64 Linux,
where `unsigned long` and `uintptr_t` have 64 bits, carves blocks out of
a static arena of 512 `unsigned long`s (4096 bytes) with `alloc`, a bump
allocator that rounds the arena's address plus its fill `top` up to the
requested power-of-two alignment through `uintptr_t` and returns a null
pointer when the block does not fit. `main` attempts to print, with
`putchar`, the offsets from the arena's start of eight blocks of sizes
3, 8, 1, 16, 5, 2, 7 and 32 and alignments 1, 8, 1, 8, 4, 2, 1 and 8,
separated by spaces, and a newline; then the number of further 24-byte,
8-aligned blocks that fit, and a newline, and returns 0. Its sample
theorems state one fact about the characters it passes to `putchar`
(attempts, which a call may fail with `EOF`): **line 1 is `167`**: 167
more 24-byte blocks fit the arena.

* **The C theorem** (`CSpec`): in the open semantics of the unit
  (`program`, `TrackerTheorems/Arena/Program.lean`), in an environment
  with `putchar`'s contract and a hosted program's top-level caller
  (`Common.env`), from every initial state under the C17 profile, no
  execution has undefined behaviour, and every behaviour `Says` that line 1 of the text
  is `167` (`Common.Piece`), as far as the environment lets
  the program get.
* **The machine-code corollary** (`MachineSpec`): for every link of the
  object `Compile.compileObj` makes of the unit under the C17 profile,
  from every loaded state, with an image area covering its footprint,
  every behaviour of the machine is, through the boundary relation, a
  source behaviour with that property, or extends a prefix after which
  the environment broke its contract, or is a stack-exhaustion fault
  after a prefix of one.

Each statement is `Common.CSpecOf` or `Common.MachineSpecOf`
(`TrackerTheorems/Statements.lean`) of `program` and the fact.
`scripts/tracker/theorem-proofs.py` checks that shape (the template,
`program`, a fact `Common.Says P`, the same in both statements) and the
named proofs and their axioms; which `P` it is, here the literal above,
is for the reader to compare with the tracker's summary.
-/

namespace TrackerTheorems.Arena

/-- **The C theorem's statement**: the program has no undefined
behaviour, and line 1 of the characters it passes to `putchar` is
`167` (as far as it gets, where the environment cuts it short:
`Common.Says`). -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece '\n' 1 "167"))

/-- **The machine-code corollary's statement**: every behaviour of every
link of the program compiled under the C17 profile, from a loaded state
and with an image area covering its footprint, is, through the boundary
relation, a source behaviour that `Common.Says` line 1 of the characters
passed to `putchar` is `167`, or extends a prefix of one after which
the environment broke its contract, or is a stack-exhaustion fault after a
prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf program (Common.Says (Common.Piece '\n' 1 "167"))

end TrackerTheorems.Arena
