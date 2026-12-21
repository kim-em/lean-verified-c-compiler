/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.Program
import TrackerTheorems.Heapsort.Model
import TrackerTheorems.Statements
import TrackerTheorems.Math.Word

/-!
# heapsort: a heap sort keeps every record, in C and in machine code

The tracker's `heapsort` (`scripts/tracker/classics/heapsort.c`,
docs/TRACKER.md, *Theorems*) runs on its frozen unit's target, x86-64
Linux. It fills a static array of 5000 `(key, serial)` records:
- the keys are below 1000, from a linear congruential generator;
- the serials are the records' first indices, 0 to 4999.

It heap-sorts the array by key, building the heap with `sift` and copying
records by structure assignment (C17 6.5.16.1). It then checks that the
keys are in order, returning 1 if they are not. With `putchar`, it
prints:
- every 500th key, separated by spaces, then a newline (line 0);
- the sum of the serials, a space, a 32-bit fingerprint of the keys, and
  a newline (line 1).

It returns 0. Its sample theorems state one fact about the bytes it
writes to `stdout` (`Common.written`: the bytes the responses to its
calls of `putchar` write, up to and including the first call that
reports an error, `EOF`): **word 0 of line 1 is `12497500`**. The sort
only moves records, so every serial survives, and 0 + 1 + ... + 4999 is
12497500. The model, the records, the heap sort and the output `output`,
is in `TrackerTheorems/Heapsort/Model.lean`, and the fact about it,
`output_word`, in `TrackerTheorems/Heapsort/Math.lean`.

The world is `{}` (`Common.World`): `putchar` is the only library
function, with its contract, there is no `stdin`, and the environment's
top-level caller is a hosted program's, calling in at `main`'s address
only (`Libc.hostedTopAt`, with `SymsAt` tying the address to `main`'s
block).

* **The C theorem** (`CSpec`, proved by `c_spec`): for every option
  record of the unit (`program`, `TrackerTheorems/Heapsort/Program.lean`)
  under the C17 profile (`Common.UnitOpts`), the link is well formed,
  the world fits it (`Common.WorldFits`, decided), and the fact is not
  vacuous (`Common.Realizable`: some execution calls `main` and returns
  with no call of `putchar` failing); and, for every image area, from
  every initial state of the open semantics with `main` at its address,
  no execution has undefined behaviour, every library call it makes is
  `putchar` (`Common.CallsOK`), and every behaviour `Says` that word 0
  of line 1, cutting lines at newlines and words at spaces, is
  `12497500` (`Common.Word`): the bytes written have that word; or the
  environment stopped before calling the program in (the empty trace);
  or, where a call of `putchar` failed, the environment broke its
  contract, or it idled for ever in a call of `putchar`, the bytes
  written before are a prefix of a text of bytes that has it.
* **The machine-code corollary** (`MachineSpec`, proved by
  `machine_spec`): take every link of the object `Compile.compileObj`
  makes of the unit under the C17 profile, from every loaded state
  (`Open.LinkLoaded`), with an image area covering its footprint, in the
  world's environment with the link's symbol addresses. Some initial
  state of the source matches the image, its library calls are
  `putchar`'s, and, through the boundary relation, every behaviour of
  the machine is one of three things:
  - a source behaviour with that property;
  - an extension of a prefix after which the environment broke its
    contract;
  - a stack-exhaustion fault after a prefix of one.

Each statement is `Common.CSpecOf` or `Common.MachineSpecOf`
(`TrackerTheorems/Statements.lean`) of `[program]`, the world `{}` and
the fact, which `scripts/tracker/theorem-proofs.py` checks. The proofs
derive the fact from the full description of the program's behaviours
(`Common.Outcome`: the run calling every character of `outputS`, in
order, each call writing its byte or failing with a prefix of it, the
environment stopping at the top level, or a breach or an idle call after
a prefix of the run, a breach's trace ending with the breaching event;
`c_run`, `TrackerTheorems/Heapsort/Theorem.lean`, and `machine_run`,
`TrackerTheorems/Heapsort/Machine.lean`).
-/

namespace TrackerTheorems.Heapsort

/-- **The C theorem's statement**: the link is well formed, the world
`{}` fits it, some execution returns with no failed call, and from every
initial state the program has no undefined behaviour, calls only
`putchar`, and word 0 of line 1 of the bytes it writes is `12497500`.
This holds as far as the program gets, where a call fails or the
environment cuts it short (`Common.Says`). -/
def CSpec : Prop :=
  Common.CSpecOf [program] {} (Common.Says {} (Common.Word '\n' 1 ' ' 0 "12497500"))

/-- **The machine-code corollary's statement**: take every link of the
program compiled under the C17 profile, from a loaded state
(`Open.LinkLoaded`) and with an image area covering its footprint. Some
initial state of the source matches the image and calls only `putchar`,
and, through the boundary relation, each behaviour of the machine is one
of three things (`Common.MachineSpecOf`):
- a source behaviour that `Common.Says` word 0 of line 1 of the bytes
  written is `12497500` (that word, or, where a call failed, the
  environment stopped before the call in, breached its contract or
  idled in a call of `putchar`, a prefix of a text with it);
- an extension of a prefix of one, after which the environment broke its
  contract;
- a stack-exhaustion fault after a prefix of one. -/
def MachineSpec : Prop :=
  Common.MachineSpecOf [program] {} (Common.Says {} (Common.Word '\n' 1 ' ' 0 "12497500"))

end TrackerTheorems.Heapsort
