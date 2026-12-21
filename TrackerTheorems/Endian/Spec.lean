/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Endian.Program
import TrackerTheorems.Statements

/-!
# endian: the bytes of an integer through a union, in C and in machine code

The tracker's `endian` (`scripts/tracker/classics/endian.c`,
docs/TRACKER.md, *Theorems*), on its frozen unit's target, x86-64 Linux,
where `unsigned long` has 64 bits, stored little-endian (the low byte
first), and `unsigned` 32, stores `0x0102030405060708` in the `n` member
of a local `union word` of an `unsigned long n` and an `unsigned char
b[8]`, and attempts to print, with `putchar`, each byte `b[0]` to `b[7]`
as two hexadecimal digits, and a newline. It then stores `i *
0x9e3779b97f4a7c15` in `n` for each `i` from 0 to 999 and adds to a
total the checksum `sum_bytes` takes of the bytes through `b` (from
`b[7]` down to `b[0]`, `s * 31 + b[k]`, starting from 0); it attempts to
print the total's 8 hexadecimal digits, most significant first, and a
newline, and returns 0. Its sample theorems state one fact about the
characters it passes to `putchar` (attempts, which a call may fail with
`EOF`): **line 0 is `0807060504030201`**: x86-64 stores
`0x0102030405060708` low byte first. (Line 1, the total, is in the full
description, not the statements.)

* **The C theorem** (`CSpec`): in the open semantics of the unit
  (`program`, `TrackerTheorems/Endian/Program.lean`), in an environment
  with `putchar`'s contract and a hosted program's top-level caller
  (`Common.env`), from every initial state under the C17 profile, no
  execution has undefined behaviour, and every behaviour `Says` that line
  0 of the text is `0807060504030201` (`Common.Piece`), as far as the
  environment lets the program get.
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

namespace TrackerTheorems.Endian

/-- **The C theorem's statement**: the program has no undefined
behaviour, and line 0 of the characters it passes to `putchar` is
`0807060504030201` (as far as it gets, where the environment cuts it
short: `Common.Says`). -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece '\n' 0 "0807060504030201"))

/-- **The machine-code corollary's statement**: every behaviour of every
link of the program compiled under the C17 profile, from a loaded state
and with an image area covering its footprint, is, through the boundary
relation, a source behaviour that `Common.Says` line 0 of the characters
passed to `putchar` is `0807060504030201`, or extends a prefix of one after
which the environment broke its contract, or is a stack-exhaustion fault
after a prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf program (Common.Says (Common.Piece '\n' 0 "0807060504030201"))

end TrackerTheorems.Endian
