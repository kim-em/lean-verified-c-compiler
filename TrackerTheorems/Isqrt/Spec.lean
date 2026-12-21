/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Isqrt.Program
import TrackerTheorems.Statements

/-!
# isqrt: integer square roots by Newton's method, in C and in machine code

The tracker's `isqrt` (`scripts/tracker/classics/isqrt.c`,
docs/TRACKER.md, *Theorems*) runs on its frozen unit's target, x86-64
Linux, where `unsigned long` has 64 bits. It computes integer square
roots by Newton's method (`isqrt`, which starts from `(n + 1) / 2` and
stops when the estimate no longer decreases). With `putchar`, it attempts
to print `isqrt(10^k)` for `k` from 0 to 12, separated by spaces, with a
newline after the last (line 0). Then it attempts to print the sum of
`isqrt(n)` for `n` below 1000000 and a newline, and returns 0. Its sample
theorems state one fact about the characters it passes to `putchar`
(attempts, which a call may fail with `EOF`): **the space-separated
piece 7 is `3162`**, so isqrt(10^7) is 3162.

* **The C theorem** (`CSpec`): take the open semantics of the unit
  (`program`, `TrackerTheorems/Isqrt/Program.lean`), in an environment
  with `putchar`'s contract and a hosted program's top-level caller
  (`Common.env`). From every initial state under the C17 profile, no
  execution has undefined behaviour. Every behaviour `Says` that piece 7
  of the text, split at spaces, is `3162` (`Common.Piece`), as far as the
  environment lets the program get.
* **The machine-code corollary** (`MachineSpec`): take every link of the
  object `Compile.compileObj` makes of the unit under the C17 profile,
  from every loaded state, with an image area covering its footprint.
  Through the boundary relation, every behaviour of the machine is a
  source behaviour with that property, extends a prefix after which the
  environment broke its contract, or is a stack-exhaustion fault after a
  prefix of one.

Each statement is `Common.CSpecOf` or `Common.MachineSpecOf`
(`TrackerTheorems/Statements.lean`) of `program` and the fact.
`scripts/tracker/theorem-proofs.py` checks:
- the shape: the template, `program`, a fact `Common.Says P`, and the
  same fact in both statements;
- the named proofs and their axioms.

The script does not check which `P` it is. Here it is the literal above,
for the reader to compare with the tracker's summary.
-/

namespace TrackerTheorems.Isqrt

/-- **The C theorem's statement**: the program has no undefined
behaviour, and piece 7 of the characters it passes to `putchar`, split
at spaces, is `3162`. This holds as far as the program gets, where the
environment cuts it short (`Common.Says`). -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece ' ' 7 "3162"))

/-- **The machine-code corollary's statement**: take every link of the
program compiled under the C17 profile, from a loaded state and with an
image area covering its footprint. Through the boundary relation, each of
its behaviours is one of three things (`Common.MachineSpecOf`):
- a source behaviour that `Common.Says` piece 7 of the characters passed
  to `putchar`, split at spaces, is `3162`;
- an extension of a prefix of one, after which the environment broke its
  contract;
- a stack-exhaustion fault after a prefix of one. -/
def MachineSpec : Prop :=
  Common.MachineSpecOf program (Common.Says (Common.Piece ' ' 7 "3162"))

end TrackerTheorems.Isqrt
