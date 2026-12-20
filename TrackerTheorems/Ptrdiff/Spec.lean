/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.Program
import TrackerTheorems.Statements

/-!
# ptrdiff: where 9 first occurs, in C and in machine code

The tracker's `ptrdiff` (`scripts/tracker/classics/ptrdiff.c`,
docs/TRACKER.md, *Theorems*) scans the table
`{3, 1, 4, 1, 5, 9, 2, 6, 5, 3, 5, 8}` for each value `v` from 0 to 9
with `find`, a pointer scan that stops at the first element equal to `v`
or at the pointer one past the table's end, and attempts to print, with
`putchar`, a line `v` and the distance of that pointer from the table's
start (pointer subtraction), or `-1` for a value not found. It then
returns 0. Its sample theorems state one fact about the characters it
passes to `putchar` (attempts, which a call may fail with `EOF`): **line
9 is `9 5`**: 9 first occurs at index 5. (The other lines are in the
full description, not the statements.)

* **The C theorem** (`CSpec`): in the open semantics of the unit
  (`program`, `TrackerTheorems/Ptrdiff/Program.lean`), in an environment
  with `putchar`'s contract and a hosted program's top-level caller
  (`Common.env`), from every initial state under the C17 profile, no
  execution has undefined behaviour, and every behaviour `Says` that line
  9 of the text is `9 5` (`Common.Piece`), as far as the environment lets
  the program get.
* **The machine-code corollary** (`MachineSpec`): for every link of the
  object `Compile.compileObj` makes of the unit under the C17 profile,
  from every loaded state, with an image area covering its footprint,
  every behaviour of the machine is, through the boundary relation, a
  source behaviour with that property, or extends a prefix after which
  the environment broke its contract, or is a stack-exhaustion fault
  after a prefix of one.

Each statement is `Common.CSpecOf` or `Common.MachineSpecOf`
(`TrackerTheorems/Statements.lean`) of `program` and the fact, which
`scripts/tracker/theorem-proofs.py` checks.
-/

namespace TrackerTheorems.Ptrdiff

/-- **The C theorem's statement**: the program has no undefined
behaviour, and line 9 of the characters it passes to `putchar` is `9 5`
(as far as it gets, where the environment cuts it short:
`Common.Says`). -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece '\n' 9 "9 5"))

/-- **The machine-code corollary's statement**: every behaviour of every
link of the program compiled under the C17 profile, from a loaded state
and with an image area covering its footprint, is, through the boundary
relation, a source behaviour that `Common.Says` line 9 of the characters
passed to `putchar` is `9 5`, or extends a prefix of one after which the
environment broke its contract, or is a stack-exhaustion fault after a
prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf program (Common.Says (Common.Piece '\n' 9 "9 5"))

end TrackerTheorems.Ptrdiff
