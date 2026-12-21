/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.Program
import TrackerTheorems.Statements

/-!
# cells: the first chain's sum, in C and in machine code

The tracker's `cells` (`scripts/tracker/classics/cells.c`,
docs/TRACKER.md, *Theorems*) links the first 63 cells of a static pool of 64, each a tag and a union of a number and a pointer to another cell, each to the next, and gives the last the number 42. For each `i` from 0 to 63 in steps of 9 it then attempts to print, with `putchar`, the decimal value `sum_chain` gives for the chain from cell `i`, 1000 times its number of links plus the number in its last cell, and a newline. It then returns 0. Its sample theorems state one fact
about the characters it passes to `putchar` (attempts, which a call may
fail with `EOF`): **line 0 is `63042`**: the first chain has 63 links and ends in 42. (The other lines, if any,
are in the full description, not the statements.)

* **The C theorem** (`CSpec`): in the open semantics of the unit
  (`program`, `TrackerTheorems/Cells/Program.lean`), in an environment
  with `putchar`'s contract and a hosted program's top-level caller
  (`Common.env`), from every initial state under the C17 profile, no
  execution has undefined behaviour, and every behaviour `Says` that line
  0 of the text is `63042` (`Common.Piece`), as far as the environment lets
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

namespace TrackerTheorems.Cells

/-- **The C theorem's statement**: the program has no undefined
behaviour, and line 0 of the characters it passes to `putchar` is
`63042` (as far as it gets, where the environment cuts it short:
`Common.Says`). -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece '\n' 0 "63042"))

/-- **The machine-code corollary's statement**: every behaviour of every
link of the program compiled under the C17 profile, from a loaded state
and with an image area covering its footprint, is, through the boundary
relation, a source behaviour that `Common.Says` line 0 of the characters
passed to `putchar` is `63042`, or extends a prefix of one after which
the environment broke its contract, or is a stack-exhaustion fault after a
prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf program (Common.Says (Common.Piece '\n' 0 "63042"))

end TrackerTheorems.Cells
