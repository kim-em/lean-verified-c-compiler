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
b[8]`, and prints, with `putchar`, each byte `b[0]` to `b[7]` as two
hexadecimal digits, and a newline. It then stores `i *
0x9e3779b97f4a7c15` in `n` for each `i` from 0 to 999 and adds to a
total the checksum `sum_bytes` takes of the bytes through `b` (from
`b[7]` down to `b[0]`, `s * 31 + b[k]`, starting from 0); it prints the
total's 8 hexadecimal digits, most significant first, and a newline, and
returns 0. Its sample theorems state one fact about the bytes it writes
to `stdout` (`Common.written`: the bytes the responses to its calls of
`putchar` write, up to and including the first call that reports an
error, `EOF`): **line 0 is `0807060504030201`**: x86-64 stores
`0x0102030405060708` low byte first. (Line 1, the total, is in the full
description, not the statements.) The model, the bytes, the checksums
and the output `output`, is in `TrackerTheorems/Endian/Model.lean`, and
the fact about it, `output_line0`, in
`TrackerTheorems/Endian/Math.lean`.

The world is `{}` (`Common.World`): `putchar` is the only library
function, with its contract, there is no `stdin`, and the environment's
top-level caller is a hosted program's, calling in at `main`'s address
only (`Libc.hostedTopAt`, with `SymsAt` tying the address to `main`'s
block).

* **The C theorem** (`CSpec`, proved by `c_spec`): for every option
  record of the unit (`program`, `TrackerTheorems/Endian/Program.lean`)
  under the C17 profile (`Common.UnitOpts`), the link is well formed,
  the world fits it (`Common.WorldFits`, decided), and the fact is not
  vacuous (`Common.Realizable`: some execution calls `main` and returns
  with no call of `putchar` failing); and, for every image area, from
  every initial state of the open semantics with `main` at its address,
  no execution has undefined behaviour, every library call it makes is
  `putchar` (`Common.CallsOK`), and every behaviour `Says` that line 0
  is `0807060504030201` (`Common.Piece`): the bytes written have that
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
`c_run`, `TrackerTheorems/Endian/Theorem.lean`, and `machine_run`,
`TrackerTheorems/Endian/Machine.lean`).
-/

namespace TrackerTheorems.Endian

/-- **The C theorem's statement**: the link is well formed, the world
`{}` fits it, some execution returns with no failed call, and from every
initial state the program has no undefined behaviour, calls only
`putchar`, and line 0 of the bytes it writes is `0807060504030201` (as
far as it gets, where a call fails or the environment cuts it short:
`Common.Says`). -/
def CSpec : Prop := Common.CSpecOf [program] {} (Common.Says {} (Common.Piece '\n' 0 "0807060504030201"))

/-- **The machine-code corollary's statement**: for every link of the
program compiled under the C17 profile, from a loaded state
(`Open.LinkLoaded`) and with an image area covering its footprint, some
initial state of the source matches the image and calls only `putchar`,
and every behaviour of the machine is, through the boundary relation, a
source behaviour that `Common.Says` line 0 of the bytes written is
`0807060504030201` (that line, or, where a call failed, the environment
stopped before the call in, breached its contract or idled in a call of
`putchar`, a prefix of a text with it), or extends a prefix of one after
which the environment broke its contract, or is a stack-exhaustion fault
after a prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf [program] {} (Common.Says {} (Common.Piece '\n' 0 "0807060504030201"))

end TrackerTheorems.Endian
