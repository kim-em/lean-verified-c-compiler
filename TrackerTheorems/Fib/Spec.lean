/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.Program
import TrackerTheorems.Fib.Model
import TrackerTheorems.Statements

/-!
# fib: line 38 of what it writes, in C and in machine code

The tracker's `fib` (`scripts/tracker/classics/fib.c`, built with
`-DFIB_MAX=38` as its bench workload is, docs/TRACKER.md, *Theorems*)
prints `fib 0`, …, `fib 38` in decimal, one per line, with `putchar`.
Its sample theorems state one fact about the bytes it writes to
`stdout` (`Common.written`: the bytes the responses to its calls of
`putchar` write, up to and including the first call that reports an
error, `EOF`): **line 38 (counting from 0) is `39088169`**, which is
`fib 38`. (That it is the last line, and ends with a newline, is in the
full description below, not the statements.) Getting it means running
the loop up to the last digit of that line, and every call of the
recursive `fib` and of `print_ulong` on the way, as the C semantics
says; the full description (`c_run`) covers the whole loop. The model,
`fib` and the output `output`, is in `TrackerTheorems/Fib/Model.lean`,
and the fact about it, `output_line38`, in `TrackerTheorems/Fib/Math.lean`.

The world is `{}` (`Common.World`): `putchar` is the only library
function, with its contract, there is no `stdin`, and the environment's
top-level caller is a hosted program's, calling in at `main`'s address
only (`Libc.hostedTopAt`, with `SymsAt` tying the address to `main`'s
block).

* **The C theorem** (`CSpec`, proved by `c_spec`): for every option
  record of the unit (`program`, `TrackerTheorems/Fib/Program.lean`)
  under the C17 profile (`Common.UnitOpts`), the link is well formed,
  the world fits it (`Common.WorldFits`, decided), and the fact is not
  vacuous (`Common.Realizable`: some execution calls `main` and returns
  with no call of `putchar` failing); and, for every image area, from
  every initial state of the open semantics with `main` at its address,
  no execution has undefined behaviour, every library call it makes is
  `putchar` (`Common.CallsOK`), and every behaviour `Says` that line 38
  is `39088169` (`Common.Piece`): the bytes written have that line; or
  the environment stopped before calling the program in (the empty
  trace); or, where a call of `putchar` failed, the environment broke
  its contract, or it idled for ever in a call of `putchar`, the bytes
  written before are a prefix of a text of bytes that has it.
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
`c_run`, `TrackerTheorems/Fib/Theorem.lean`, and `machine_run`,
`TrackerTheorems/Fib/Machine.lean`).
-/

namespace TrackerTheorems.Fib

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Main VerifiedCC.Target LeanCFrontend

/-- The linked program of the unit, compiled with options `o`. -/
abbrev linked (o : Compile.Opts) : C.Linked := srcOf Target.x86_64_linux [(o, program)]

/-- **The C theorem's statement**: the link is well formed, the world
`{}` fits it, some execution returns with no failed call, and from every
initial state the program has no undefined behaviour, calls only
`putchar`, and line 38 of the bytes it writes is `39088169` (as far as
it gets, where a call fails or the environment cuts it short:
`Common.Says`). -/
def CSpec : Prop := Common.CSpecOf [program] {} (Common.Says {} (Common.Piece '\n' 38 "39088169"))

/-- **The machine-code corollary's statement**: for every link of the
program compiled under the C17 profile, from a loaded state
(`Open.LinkLoaded`) and with an image area covering its footprint, some
initial state of the source matches the image and calls only `putchar`,
and every behaviour of the machine is, through the boundary relation, a
source behaviour that `Common.Says` line 38 of the bytes written is
`39088169` (that line, or, where a call failed, the environment stopped
before the call in, breached its contract or idled in a call of
`putchar`, a prefix of a text with it), or extends a prefix of one after
which the environment broke its contract, or is a stack-exhaustion fault
after a prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf [program] {} (Common.Says {} (Common.Piece '\n' 38 "39088169"))

end TrackerTheorems.Fib
