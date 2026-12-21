/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Crc32.Program
import TrackerTheorems.Statements

/-!
# crc32: the CRC-32 check value, in C and in machine code

The tracker's `crc32` (`scripts/tracker/classics/crc32.c`,
docs/TRACKER.md, *Theorems*) runs on its frozen unit's target, x86-64
Linux, where `unsigned` has 32 bits. It fills a 256-entry table for the
CRC-32 of IEEE 802.3 (reflected polynomial `0xedb88320`, `make_table`)
and computes CRCs a byte at a time through it (`crc32`). With `putchar`,
it attempts to print in hexadecimal, each followed by a newline, the CRC
of the nine bytes of `"123456789"` (line 0) and the CRC of a
65536-byte buffer it fills. It returns 0. Its sample theorems state one
fact about the characters it passes to `putchar` (attempts, which a call
may fail with `EOF`): **line 0 is `cbf43926`**, the standard check value
of CRC-32.

* **The C theorem** (`CSpec`): take the open semantics of the unit
  (`program`, `TrackerTheorems/Crc32/Program.lean`), in an environment
  with `putchar`'s contract and a hosted program's top-level caller
  (`Common.env`). From every initial state under the C17 profile, no
  execution has undefined behaviour. Every behaviour `Says` that line 0
  of the text is `cbf43926` (`Common.Piece`), as far as the environment
  lets the program get.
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

namespace TrackerTheorems.Crc32

/-- **The C theorem's statement**: the program has no undefined
behaviour, and line 0 of the characters it passes to `putchar` is
`cbf43926`. This holds as far as the program gets, where the environment
cuts it short (`Common.Says`). -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece '\n' 0 "cbf43926"))

/-- **The machine-code corollary's statement**: take every link of the
program compiled under the C17 profile, from a loaded state and with an
image area covering its footprint. Through the boundary relation, each of
its behaviours is one of three things (`Common.MachineSpecOf`):
- a source behaviour that `Common.Says` line 0 of the characters passed
  to `putchar` is `cbf43926`;
- an extension of a prefix of one, after which the environment broke its
  contract;
- a stack-exhaustion fault after a prefix of one. -/
def MachineSpec : Prop :=
  Common.MachineSpecOf program (Common.Says (Common.Piece '\n' 0 "cbf43926"))

end TrackerTheorems.Crc32
