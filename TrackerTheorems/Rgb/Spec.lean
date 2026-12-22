/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.Program
import TrackerTheorems.Statements

/-!
# rgb: the first colour it writes, in C and in machine code

The tracker's `rgb` (`scripts/tracker/classics/rgb.c`, docs/TRACKER.md,
*Theorems*) blends the colours `(255, 128, 0)` and `(0, 64, 255)`, with
`blend`, at the weights 0, 51, 102, 153, 204 and 255 of the first, and
prints each result with `putchar` as `#` and six lower-case hexadecimal
digits (`print_rgb`), separated by spaces and followed by a newline; it
then prints, the same way, the low 24 bits of a checksum of 256 more
blends, a newline, and returns 0. Its sample theorems state one fact
about the bytes it writes to `stdout` (`Common.written`: the bytes the
responses to its calls of `putchar` write, up to and including the
first call that reports an error, `EOF`): **the first colour, the text
up to the first space, is `#0040ff`**: at weight 0 the blend is the
second colour exactly. (The other colours, the checksum and the
newlines are in the full description, not the statements.) The model,
`blend`, `hexOf` and the output `output`, is in
`TrackerTheorems/Rgb/Model.lean`, and the fact about it, `output_first`,
in `TrackerTheorems/Rgb/Math.lean`.

The world is `{}` (`Common.World`): `putchar` is the only library
function, with its contract, there is no `stdin`, and the environment's
top-level caller is a hosted program's, calling in at `main`'s address
only (`Libc.hostedTopAt`, with `SymsAt` tying the address to `main`'s
block).

* **The C theorem** (`CSpec`, proved by `c_spec`): for every option
  record of the unit (`program`, `TrackerTheorems/Rgb/Program.lean`)
  under the C17 profile (`Common.UnitOpts`), the link is well formed,
  the world fits it (`Common.WorldFits`, decided), and the fact is not
  vacuous (`Common.Realizable`: some execution calls `main` and returns
  with no call of `putchar` failing); and, for every image area, from
  every initial state of the open semantics with `main` at its address,
  no execution has undefined behaviour, every library call it makes is
  `putchar` (`Common.CallsOK`), and every behaviour `Says` that the text
  up to the first space is `#0040ff` (`Common.Piece`): the bytes written
  have that field; or the environment stopped before calling the
  program in (the empty trace); or, where a call of `putchar` failed,
  the environment broke its contract, or it idled for ever in a call of
  `putchar`, the bytes written before are a prefix of a text of bytes
  that has it.
* **The machine-code corollary** (`MachineSpec`, proved by
  `machine_spec`): for every link of the object `Compile.compileObj`
  makes of the unit under the C17 profile, from every loaded state
  (`Open.LinkLoaded`), with an image area covering its footprint, in
  the world's environment with the link's symbol addresses, some initial
  state of the source matches the image, its library calls are
  `putchar`'s, and every behaviour of the machine is, through the
  boundary relation, a source behaviour with that property, or extends a
  prefix after which the environment broke its contract, or is a
  stack-exhaustion fault after a prefix of one.

Each statement is `Common.CSpecOf` or `Common.MachineSpecOf`
(`TrackerTheorems/Statements.lean`) of `[program]`, the world `{}` and
the fact, which `scripts/tracker/theorem-proofs.py` checks. The proofs
derive the fact from the full description of the program's behaviours
(`Common.Outcome {} outputS`: the run calling every character of the
output, in order, each call writing its byte or failing with a prefix of
it, the environment stopping at the top level, or a breach or an idle
call after a prefix of the run, a breach's trace ending with the
breaching event; `c_run`, `TrackerTheorems/Rgb/Theorem.lean`, and
`machine_run`, `TrackerTheorems/Rgb/Machine.lean`).
-/

namespace TrackerTheorems.Rgb

/-- **The C theorem's statement**: the link is well formed, the world
`{}` fits it, some execution returns with no failed call, and from every
initial state the program has no undefined behaviour, calls only
`putchar`, and the first field of the bytes it writes, the text up to
the first space, is `#0040ff` (as far as it gets, where a call fails or
the environment cuts it short: `Common.Says`). -/
def CSpec : Prop := Common.CSpecOf [program] {} (Common.Says {} (Common.Piece ' ' 0 "#0040ff"))

/-- **The machine-code corollary's statement**: for every link of the
program compiled under the C17 profile, from a loaded state
(`Open.LinkLoaded`) and with an image area covering its footprint, some
initial state of the source matches the image and calls only `putchar`,
and every behaviour of the machine is, through the boundary relation, a
source behaviour that `Common.Says` the text up to the first space of
the bytes written is `#0040ff` (that field, or, where a call failed, the
environment stopped before the call in, breached its contract or idled
in a call of `putchar`, a prefix of a text with it), or extends a prefix
of one after which the environment broke its contract, or is a
stack-exhaustion fault after a prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf [program] {} (Common.Says {} (Common.Piece ' ' 0 "#0040ff"))

end TrackerTheorems.Rgb
