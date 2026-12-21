/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Bytes.Program
import TrackerTheorems.Statements

/-!
# bytes: FNV-1a hashes byte by byte, in C and in machine code

The tracker's `bytes` (`scripts/tracker/classics/bytes.c`,
docs/TRACKER.md, *Theorems*), on its frozen unit's target, x86-64 Linux,
where `unsigned long` has 64 bits, stored little-endian (the low byte
first), and `unsigned` 32 (the multiplications wrap modulo 2^32), hashes
integers with `fnv1a`, which reads the 8 bytes of its parameter `key`
through `(const unsigned char *)&key`, from the first, and starting from
2166136261 replaces the hash `h` at each byte `c` by `(h ^ c) *
16777619`. It attempts to print, with `putchar`, the hashes of 0 to 7 as
8 hexadecimal digits each, most significant first, separated by spaces,
and a newline; then the exclusive-or of the hashes of `k * 2654435761`
for `k` from 0 to 199999, in the same form, and a newline, and returns 0.
Its sample theorems state one fact about the characters it passes to
`putchar` (attempts, which a call may fail with `EOF`): **field 0 is
`9be17165`** (cut at spaces): FNV-1a of eight zero bytes, the hash of 0,
is `0x9be17165`. (The other hashes are in the full description, not the
statements.)

* **The C theorem** (`CSpec`): in the open semantics of the unit
  (`program`, `TrackerTheorems/Bytes/Program.lean`), in an environment
  with `putchar`'s contract and a hosted program's top-level caller
  (`Common.env`), from every initial state under the C17 profile, no
  execution has undefined behaviour, and every behaviour `Says` that the
  text up to its first space is `9be17165` (`Common.Piece`), as far as the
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

namespace TrackerTheorems.Bytes

/-- **The C theorem's statement**: the program has no undefined
behaviour, and the characters it passes to `putchar` up to the first
space are `9be17165` (as far as it gets, where the environment cuts it
short: `Common.Says`). -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece ' ' 0 "9be17165"))

/-- **The machine-code corollary's statement**: every behaviour of every
link of the program compiled under the C17 profile, from a loaded state
and with an image area covering its footprint, is, through the boundary
relation, a source behaviour that `Common.Says` the characters passed to
`putchar` up to the first space are `9be17165`, or extends a prefix of one
after which the environment broke its contract, or is a stack-exhaustion
fault after a prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf program (Common.Says (Common.Piece ' ' 0 "9be17165"))

end TrackerTheorems.Bytes
