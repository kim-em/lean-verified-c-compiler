/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Revcast.Program
import TrackerTheorems.Statements

/-!
# revcast: reversing words in place, in C and in machine code

The tracker's `revcast` (`scripts/tracker/classics/revcast.c`,
docs/TRACKER.md, *Theorems*), on its frozen unit's target, x86-64 Linux,
reverses each space-separated word of the static string `"stressed
desserts level drawer"` in place, with `reverse`, which swaps the bytes
at two pointers moving towards each other (through casts of `char *` to
`char *`, C17 6.5.4p5); then it attempts to print, with `putchar`, the
resulting string and a newline, and returns 0. Its sample theorems state
one fact about the characters it passes to `putchar` (attempts, which a
call may fail with `EOF`): **the first space-separated piece is
`desserts`**: reversing `stressed` gives `desserts`.

* **The C theorem** (`CSpec`): in the open semantics of the unit
  (`program`, `TrackerTheorems/Revcast/Program.lean`), in an environment
  with `putchar`'s contract and a hosted program's top-level caller
  (`Common.env`), from every initial state under the C17 profile, no
  execution has undefined behaviour, and every behaviour `Says` that the
  first space-separated piece of the text is `desserts`
  (`Common.Piece`), as far as the environment lets the program get.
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

namespace TrackerTheorems.Revcast

/-- **The C theorem's statement**: the program has no undefined
behaviour, and the first space-separated piece of the characters it passes to `putchar` is
`desserts` (as far as it gets, where the environment cuts it short:
`Common.Says`). -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece ' ' 0 "desserts"))

/-- **The machine-code corollary's statement**: every behaviour of every
link of the program compiled under the C17 profile, from a loaded state
and with an image area covering its footprint, is, through the boundary
relation, a source behaviour that `Common.Says` the first space-separated piece of the
characters passed to `putchar` is `desserts`, or extends a prefix of one
after which the environment broke its contract, or is a stack-exhaustion
fault after a prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf program (Common.Says (Common.Piece ' ' 0 "desserts"))

end TrackerTheorems.Revcast
