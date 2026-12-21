/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.Program
import TrackerTheorems.Statements

/-!
# gcdkr: the least common multiple of 1 to 40, in C and in machine code

The tracker's `gcdkr` (`scripts/tracker/classics/gcdkr.c`,
docs/TRACKER.md, *Theorems*), on its frozen unit's target, x86-64 Linux,
where `unsigned long` has 64 bits, computes greatest common divisors by
Euclid's algorithm (`gcd`, its functions defined in the old style of
C17 6.9.1p6) and least common multiples as `a / gcd(a, b) * b` (`lcm`).
It attempts to print, with `putchar`, the 12 by 12 table of `gcd(i, j)`
(lines 0 to 11), then the least common multiple of 1 to 40 and a
newline, and the sum of `gcd(i, j)` for `i` up to 3000 and `j` up to
300 and a newline, and returns 0. Its sample theorems state one fact
about the characters it passes to `putchar` (attempts, which a call may
fail with `EOF`): **line 12 is `5342931457063200`**: the least common
multiple of 1 to 40.

* **The C theorem** (`CSpec`): in the open semantics of the unit
  (`program`, `TrackerTheorems/Gcdkr/Program.lean`), in an environment
  with `putchar`'s contract and a hosted program's top-level caller
  (`Common.env`), from every initial state under the C17 profile, no
  execution has undefined behaviour, and every behaviour `Says` that
  line 12 of the text is `5342931457063200` (`Common.Piece`), as far as
  the environment lets the program get.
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

namespace TrackerTheorems.Gcdkr

/-- **The C theorem's statement**: the program has no undefined
behaviour, and line 12 of the characters it passes to `putchar` is
`5342931457063200` (as far as it gets, where the environment cuts it short:
`Common.Says`). -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece '\n' 12 "5342931457063200"))

/-- **The machine-code corollary's statement**: every behaviour of every
link of the program compiled under the C17 profile, from a loaded state
and with an image area covering its footprint, is, through the boundary
relation, a source behaviour that `Common.Says` line 12 of the
characters passed to `putchar` is `5342931457063200`, or extends a prefix of one
after which the environment broke its contract, or is a stack-exhaustion
fault after a prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop :=
  Common.MachineSpecOf program (Common.Says (Common.Piece '\n' 12 "5342931457063200"))

end TrackerTheorems.Gcdkr
