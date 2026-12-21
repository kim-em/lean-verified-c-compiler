/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Program
import TrackerTheorems.Hanoi.Model
import TrackerTheorems.Statements

/-!
# hanoi: the first number it writes, in C and in machine code

The tracker's `hanoi` (`scripts/tracker/classics/hanoi.c`, built with
`-DDISCS=27` as its bench workload is, docs/TRACKER.md, *Theorems*)
moves `discs` discs from peg 0 to peg 2 by the recursive solution of the
towers of Hanoi, counting the moves and folding each move `(from, to)`
into a checksum, `check * 31 + (from * 3 + to)` modulo `2 ^ 64`; it then
prints, with `putchar`, the number of moves and the checksum in decimal,
separated by a space and followed by a newline, and returns 0. Its
sample theorems state one fact about the bytes it writes to `stdout`
(`Common.written`: the bytes the responses to its calls of `putchar`
write, up to and including the first call that reports an error, `EOF`):
**the first number, the text up to the first space (or the end), is
`134217727`**, which is `2 ^ 27 - 1`, the number of moves for 27 discs.
(The checksum after it, and the newline, are in the full description
below, not the statements.) Getting it means running every call of the
recursive `hanoi`, and of `print_ull` up to the number's last digit, as
the C semantics says; the full description (`c_run`) covers the whole
run. The model, `moves`, `step`, `run` and the output `output`, is in
`TrackerTheorems/Hanoi/Model.lean`, and the fact about it,
`output_first`, in `TrackerTheorems/Hanoi/Math.lean`.

The world is `{}` (`Common.World`): `putchar` is the only library
function, with its contract, there is no `stdin`, and the environment's
top-level caller is a hosted program's, calling in at `main`'s address
only (`Libc.hostedTopAt`, with `SymsAt` tying the address to `main`'s
block).

* **The C theorem** (`CSpec`, proved by `c_spec`): for every option
  record of the unit (`program`, `TrackerTheorems/Hanoi/Program.lean`)
  under the C17 profile (`Common.UnitOpts`), the link is well formed,
  the world fits it (`Common.WorldFits`, decided), and the fact is not
  vacuous (`Common.Realizable`: some execution calls `main` and returns
  with no call of `putchar` failing); and, for every image area, from
  every initial state of the open semantics with `main` at its address,
  no execution has undefined behaviour, every library call it makes is
  `putchar` (`Common.CallsOK`), and every behaviour `Says` that the text
  up to the first space (or the end) is `134217727` (`Common.Piece`):
  the bytes written have that field; or the environment stopped before
  calling the program in (the empty trace); or, where a call of
  `putchar` failed, the environment broke its contract, or it idled for
  ever in a call of `putchar`, the bytes written before are a prefix of
  a text of bytes that has it.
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
(`Common.Outcome {} output`: the run calling every character of
`output`, in order, each call writing its byte or failing with a prefix
of it, the environment stopping at the top level, or a breach or an idle
call after a prefix of the run, a breach's trace ending with the
breaching event; `c_run`, `TrackerTheorems/Hanoi/Theorem.lean`, and
`machine_run`, `TrackerTheorems/Hanoi/Machine.lean`).
-/

namespace TrackerTheorems.Hanoi

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Target LeanCFrontend

/-- The source-level linked unit, under the options `o` (their profile). -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- **The C theorem's statement**: the link is well formed, the world
`{}` fits it, some execution returns with no failed call, and from every
initial state the program has no undefined behaviour, calls only
`putchar`, and the first number of the bytes it writes, the text up to
the first space (or the end), is `134217727` (as far as it gets, where a
call fails or the environment cuts it short: `Common.Says`). -/
def CSpec : Prop := Common.CSpecOf [program] {} (Common.Says {} (Common.Piece ' ' 0 "134217727"))

/-- **The machine-code corollary's statement**: for every link of the
program compiled under the C17 profile, from a loaded state
(`Open.LinkLoaded`) and with an image area covering its footprint, some
initial state of the source matches the image and calls only `putchar`,
and every behaviour of the machine is, through the boundary relation, a
source behaviour that `Common.Says` the text up to the first space (or
the end) of the bytes written is `134217727` (that field, or, where a
call failed, the environment stopped before the call in, breached its
contract or idled in a call of `putchar`, a prefix of a text with it),
or extends a prefix of one after which the environment broke its
contract, or is a stack-exhaustion fault after a prefix of one
(`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf [program] {} (Common.Says {} (Common.Piece ' ' 0 "134217727"))

end TrackerTheorems.Hanoi
