/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.Program
import TrackerTheorems.Statements

/-!
# roman: 3999 in Roman numerals, in C and in machine code

The tracker's `roman` (`scripts/tracker/classics/roman.c`,
docs/TRACKER.md, *Theorems*), on its frozen unit's target, x86-64 Linux,
where `unsigned long` has 64 bits, writes each `n` from 1 to 3999 in
Roman numerals into a local buffer with `roman`, which takes the
thousands, hundreds, tens and units digits in turn, each as one, two or
more letters of `"IVXLCDM"` (subtractive forms for 4 and 9), and folds
the letters into a checksum. For the `n` up to 50, the multiples of 500
and 3999 it attempts to print, with `putchar`, the numeral and a
newline; then the checksum in decimal and a newline, and returns 0. Its
sample theorems state one fact about the characters it passes to
`putchar` (attempts, which a call may fail with `EOF`): **line 57 is
`MMMCMXCIX`**: 3999 is MMMCMXCIX (lines 0 to 49 are 1 to 50, lines 50 to
56 the multiples of 500, line 57 is 3999).

* **The C theorem** (`CSpec`): in the open semantics of the unit
  (`program`, `TrackerTheorems/Roman/Program.lean`), in an environment
  with `putchar`'s contract and a hosted program's top-level caller
  (`Common.env`), from every initial state under the C17 profile, no
  execution has undefined behaviour, and every behaviour `Says` that line 57 of the text
  is `MMMCMXCIX` (`Common.Piece`), as far as the environment lets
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

namespace TrackerTheorems.Roman

/-- **The C theorem's statement**: the program has no undefined
behaviour, and line 57 of the characters it passes to `putchar` is
`MMMCMXCIX` (as far as it gets, where the environment cuts it short:
`Common.Says`). -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece '\n' 57 "MMMCMXCIX"))

/-- **The machine-code corollary's statement**: every behaviour of every
link of the program compiled under the C17 profile, from a loaded state
and with an image area covering its footprint, is, through the boundary
relation, a source behaviour that `Common.Says` line 57 of the characters
passed to `putchar` is `MMMCMXCIX`, or extends a prefix of one after which
the environment broke its contract, or is a stack-exhaustion fault after a
prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf program (Common.Says (Common.Piece '\n' 57 "MMMCMXCIX"))

end TrackerTheorems.Roman
