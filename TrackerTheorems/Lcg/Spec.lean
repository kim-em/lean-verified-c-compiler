/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.Program
import TrackerTheorems.Statements

/-!
# lcg: the C standard's `rand`, in C and in machine code

The tracker's `lcg` (`scripts/tracker/classics/lcg.c`, docs/TRACKER.md,
*Theorems*), on its frozen unit's target, x86-64 Linux, where `unsigned
long` has 64 bits, keeps the C standard's example generator (C17
7.22.2.2p5) in a block-scope static `next`, initially 1: each call of
`rand_seeded` replaces `next` by `next * 1103515245 + 12345` (modulo
2^64) and returns `(next / 65536) % 32768`, a reseeding call first
setting `next` to its seed. `main` attempts to print, with `putchar`,
the first ten values in decimal, separated by spaces, and a newline; the
value after reseeding with 7 and a newline; and the sum of the next
100000 values and a newline, then returns 0. Its sample theorems state
one fact about the characters it passes to `putchar` (attempts, which a
call may fail with `EOF`): **the first space-separated piece is
`16838`**: the generator's first value from seed 1 is 16838.

* **The C theorem** (`CSpec`): in the open semantics of the unit
  (`program`, `TrackerTheorems/Lcg/Program.lean`), in an environment
  with `putchar`'s contract and a hosted program's top-level caller
  (`Common.env`), from every initial state under the C17 profile, no
  execution has undefined behaviour, and every behaviour `Says` that the first space-separated piece of the text
  is `16838` (`Common.Piece`), as far as the environment lets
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

namespace TrackerTheorems.Lcg

/-- **The C theorem's statement**: the program has no undefined
behaviour, and the first space-separated piece of the characters it passes to `putchar` is
`16838` (as far as it gets, where the environment cuts it short:
`Common.Says`). -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece ' ' 0 "16838"))

/-- **The machine-code corollary's statement**: every behaviour of every
link of the program compiled under the C17 profile, from a loaded state
and with an image area covering its footprint, is, through the boundary
relation, a source behaviour that `Common.Says` the first space-separated piece of the characters
passed to `putchar` is `16838`, or extends a prefix of one after which
the environment broke its contract, or is a stack-exhaustion fault after a
prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf program (Common.Says (Common.Piece ' ' 0 "16838"))

end TrackerTheorems.Lcg
