/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Records.Program
import TrackerTheorems.Statements

/-!
# records: the record checksum, in C and in machine code

The tracker's `records` (`scripts/tracker/classics/records.c`,
docs/TRACKER.md, *Theorems*), on its frozen unit's target, x86-64 Linux,
where `unsigned` has 32 bits (the rotations and the claims below are
for that target), fills a local array of 6 records of two
`unsigned` members, `key = 0x9e3779b9u * (i + 1)` and `val = 0x85ebca6bu
^ i`, and checksums it with `checksum`, which reads each record through
its character view (`const unsigned char *`) converted back to a pointer
to the record, and starting from 0 replaces the sum `s` at each record
by `(s << 7 | s >> 25) ^ (key * 31u + val)` (`s` rotated left by 7 bits,
then exclusive-or with `key * 31u + val`). It then attempts to print,
with `putchar`, the sum's 8 hexadecimal digits, most significant first,
and a newline, and returns 0. Its sample theorems state one fact
about the characters it passes to `putchar` (attempts, which a call may
fail with `EOF`): **line 0 is `a0ac0164`**: the checksum is `0xa0ac0164`. (The other lines, if any,
are in the full description, not the statements.)

* **The C theorem** (`CSpec`): in the open semantics of the unit
  (`program`, `TrackerTheorems/Records/Program.lean`), in an environment
  with `putchar`'s contract and a hosted program's top-level caller
  (`Common.env`), from every initial state under the C17 profile, no
  execution has undefined behaviour, and every behaviour `Says` that line
  0 of the text is `a0ac0164` (`Common.Piece`), as far as the environment lets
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

namespace TrackerTheorems.Records

/-- **The C theorem's statement**: the program has no undefined
behaviour, and line 0 of the characters it passes to `putchar` is
`a0ac0164` (as far as it gets, where the environment cuts it short:
`Common.Says`). -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece '\n' 0 "a0ac0164"))

/-- **The machine-code corollary's statement**: every behaviour of every
link of the program compiled under the C17 profile, from a loaded state
and with an image area covering its footprint, is, through the boundary
relation, a source behaviour that `Common.Says` line 0 of the characters
passed to `putchar` is `a0ac0164`, or extends a prefix of one after which
the environment broke its contract, or is a stack-exhaustion fault after a
prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf program (Common.Says (Common.Piece '\n' 0 "a0ac0164"))

end TrackerTheorems.Records
