/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.Program
import TrackerTheorems.Statements

/-!
# rgb: the first colour it passes to `putchar`, in C and in machine code

The tracker's `rgb` (`scripts/tracker/classics/rgb.c`, docs/TRACKER.md,
*Theorems*) blends the colours `(255, 128, 0)` and `(0, 64, 255)`, with
`blend`, at the weights 0, 51, 102, 153, 204 and 255 of the first, and
attempts to print each result with `putchar` as `#` and six lower-case
hexadecimal digits (`print_rgb`), separated by spaces and followed by a
newline; it then prints, the same way, the low 24 bits of a checksum of
256 more blends, a newline, and returns 0. Its sample theorems state one
fact about the characters it passes to `putchar` (attempts, which a call
may fail with `EOF`): **the first colour, the text up to the first space,
is `#0040ff`**: at weight 0 the blend is the second colour exactly.
(The other colours, the checksum and the newlines are in the full
description, not the statements.)

* **The C theorem** (`CSpec`, proved by `c_spec`): in the open semantics of the unit
  (`program`, `TrackerTheorems/Rgb/Program.lean`), in an environment with
  `putchar`'s contract and a hosted program's top-level caller
  (`Common.env`), from every initial state under the C17 profile, no
  execution has undefined behaviour, and every behaviour `Says` that the
  text up to the first space is `#0040ff` (`Common.Piece`), as far as the
  environment lets the program get.
* **The machine-code corollary** (`MachineSpec`, proved by `machine_spec`): for every link of the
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

namespace TrackerTheorems.Rgb

/-- **The C theorem's statement**: the program has no undefined
behaviour, and the first field of the characters it passes to `putchar`,
the text up to the first space, is `#0040ff` (as far as it gets, where
the environment cuts it short: `Common.Says`). -/
def CSpec : Prop := Common.CSpecOf program (Common.Says (Common.Piece ' ' 0 "#0040ff"))

/-- **The machine-code corollary's statement**: every behaviour of every
link of the program compiled under the C17 profile, from a loaded state
and with an image area covering its footprint, is, through the boundary
relation, a source behaviour that `Common.Says` the text up to the first
space of the characters passed to `putchar` is `#0040ff`, or extends a
prefix of one after which the environment broke its contract, or is a
stack-exhaustion fault after a prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf program (Common.Says (Common.Piece ' ' 0 "#0040ff"))

end TrackerTheorems.Rgb
