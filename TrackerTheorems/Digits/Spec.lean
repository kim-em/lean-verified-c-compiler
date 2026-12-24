/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.Program
import TrackerTheorems.Statements

/-!
# digits: the sum of the squares below 100000, in C and in machine code

The tracker's `digits` (`scripts/tracker/classics/digits.c`,
docs/TRACKER.md, *Theorems*), on its frozen unit's target, x86-64 Linux,
where `unsigned long` has 64 bits (the sums below do not wrap there),
prints each number in decimal with `print_ulong`, which writes its
digits into the global buffer `buf`, least significant first, each from
the digit source `next_digit` (which takes the last digit of the global
`pending` and divides it by 10), and then passes them back to `putchar`
in reverse. It prints, with `putchar`, the first 20 values of `v`, from
1 with `v = v * 7 + 1`, separated by spaces, and a newline; then the sum
of `i * i` for `i` from 0 to 99999 and a newline, and returns 0. Its
sample theorems state one fact about the bytes it writes to `stdout`
(`Common.written`: the bytes the responses to its calls of `putchar`
write, up to and including the first call that reports an error,
`EOF`): **line 1 is `333328333350000`**: the squares below 100000 sum to
333328333350000. (Line 0, the values of `v`, is in the full
description, not the statements.) The model, the values, the sum and
the output `output`, is in `TrackerTheorems/Digits/Model.lean`, and the
fact about it, `output_line1`, in `TrackerTheorems/Digits/Math.lean`.

The world is `{}` (`Common.World`): `putchar` is the only library
function, with its contract, there is no `stdin`, and the environment's
top-level caller is a hosted program's, calling in at `main`'s address
only (`Libc.hostedTopAt`, with `SymsAt` tying the address to `main`'s
block).

* **The C theorem** (`CSpec`, proved by `c_spec`): for every option
  record of the unit (`program`, `TrackerTheorems/Digits/Program.lean`)
  under the C17 profile (`Common.UnitOpts`), the link is well formed,
  the world fits it (`Common.WorldFits`, decided), and the fact is not
  vacuous (`Common.Realizable`: some execution calls `main` and returns
  with no call of `putchar` failing); and, for every image area, from
  every initial state of the open semantics with `main` at its address,
  no execution has undefined behaviour, every library call it makes is
  `putchar` (`Common.CallsOK`), and every behaviour `Says` that line 1
  is `333328333350000` (`Common.Piece`): the bytes written have that
  line; or the environment stopped before calling the program in (the
  empty trace); or, where a call of `putchar` failed, the environment
  broke its contract, or it idled for ever in a call of `putchar`, the
  bytes written before are a prefix of a text of bytes that has it.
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
`c_run`, `TrackerTheorems/Digits/Theorem.lean`, and `machine_run`,
`TrackerTheorems/Digits/Machine.lean`).
-/

namespace TrackerTheorems.Digits

/-- **The C theorem's statement**: the link is well formed, the world
`{}` fits it, some execution returns with no failed call, and from every
initial state the program has no undefined behaviour, calls only
`putchar`, and line 1 of the bytes it writes is `333328333350000` (as
far as it gets, where a call fails or the environment cuts it short:
`Common.Says`). -/
def CSpec : Prop := Common.CSpecOf [program] {} (Common.Says {} (Common.Piece '\n' 1 "333328333350000"))

/-- **The machine-code corollary's statement**: for every link of the
program compiled under the C17 profile, from a loaded state
(`Open.LinkLoaded`) and with an image area covering its footprint, some
initial state of the source matches the image and calls only `putchar`,
and every behaviour of the machine is, through the boundary relation, a
source behaviour that `Common.Says` line 1 of the bytes written is
`333328333350000` (that line, or, where a call failed, the environment
stopped before the call in, breached its contract or idled in a call of
`putchar`, a prefix of a text with it), or extends a prefix of one after
which the environment broke its contract, or is a stack-exhaustion fault
after a prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf [program] {} (Common.Says {} (Common.Piece '\n' 1 "333328333350000"))

end TrackerTheorems.Digits
