/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.Program
import TrackerTheorems.Lcg.Model
import TrackerTheorems.Statements

/-!
# lcg: the C standard's `rand`, in C and in machine code

The tracker's `lcg` (`scripts/tracker/classics/lcg.c`, docs/TRACKER.md,
*Theorems*), on its frozen unit's target, x86-64 Linux, where `unsigned
long` has 64 bits, keeps the C standard's example generator (C17
7.22.2.2p5) in a block-scope static `next`, initially 1: each call of
`rand_seeded` replaces `next` by `next * 1103515245 + 12345` (modulo
2^64) and returns `(next / 65536) % 32768`, a reseeding call first
setting `next` to its seed. `main` prints, with `putchar`, the first ten
values in decimal, separated by spaces, and a newline; the value after
reseeding with 7 and a newline; and the sum of the next 100000 values
and a newline, then returns 0. Its sample theorems state one fact about
the bytes it writes to `stdout` (`Common.written`: the bytes the
responses to its calls of `putchar` write, up to and including the first
call that reports an error, `EOF`): **the first space-separated piece is
`16838`**: the generator's first value from seed 1 is 16838. The model,
the generator and the output `output`, is in
`TrackerTheorems/Lcg/Model.lean`, and the fact about it,
`output_piece0`, in `TrackerTheorems/Lcg/Math.lean`.

The world is `{}` (`Common.World`): `putchar` is the only library
function, with its contract, there is no `stdin`, and the environment's
top-level caller is a hosted program's, calling in at `main`'s address
only (`Libc.hostedTopAt`, with `SymsAt` tying the address to `main`'s
block).

* **The C theorem** (`CSpec`, proved by `c_spec`): for every option
  record of the unit (`program`, `TrackerTheorems/Lcg/Program.lean`)
  under the C17 profile (`Common.UnitOpts`), the link is well formed,
  the world fits it (`Common.WorldFits`, decided), and the fact is not
  vacuous (`Common.Realizable`: some execution calls `main` and returns
  with no call of `putchar` failing); and, for every image area, from
  every initial state of the open semantics with `main` at its address,
  no execution has undefined behaviour, every library call it makes is
  `putchar` (`Common.CallsOK`), and every behaviour `Says` that the
  first space-separated piece is `16838` (`Common.Piece`): the bytes
  written have that piece; or the environment stopped before calling the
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
(`Common.Outcome`: the run calling every character of `output`, in
order, each call writing its byte or failing with a prefix of it, the
environment stopping at the top level, or a breach or an idle call after
a prefix of the run, a breach's trace ending with the breaching event;
`c_run`, `TrackerTheorems/Lcg/Theorem.lean`, and `machine_run`,
`TrackerTheorems/Lcg/Machine.lean`).
-/

namespace TrackerTheorems.Lcg

/-- **The C theorem's statement**: the link is well formed, the world
`{}` fits it, some execution returns with no failed call, and from every
initial state the program has no undefined behaviour, calls only
`putchar`, and the first space-separated piece of the bytes it writes is
`16838` (as far as it gets, where a call fails or the environment cuts
it short: `Common.Says`). -/
def CSpec : Prop := Common.CSpecOf [program] {} (Common.Says {} (Common.Piece ' ' 0 "16838"))

/-- **The machine-code corollary's statement**: for every link of the
program compiled under the C17 profile, from a loaded state
(`Open.LinkLoaded`) and with an image area covering its footprint, some
initial state of the source matches the image and calls only `putchar`,
and every behaviour of the machine is, through the boundary relation, a
source behaviour that `Common.Says` the first space-separated piece of
the bytes written is `16838` (that piece, or, where a call failed, the
environment stopped before the call in, breached its contract or idled
in a call of `putchar`, a prefix of a text with it), or extends a prefix
of one after which the environment broke its contract, or is a
stack-exhaustion fault after a prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf [program] {} (Common.Says {} (Common.Piece ' ' 0 "16838"))

end TrackerTheorems.Lcg
