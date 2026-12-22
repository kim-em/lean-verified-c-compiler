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
16777619`. It prints, with `putchar`, the hashes of 0 to 7 as 8
hexadecimal digits each, most significant first, separated by spaces,
and a newline; then the exclusive-or of the hashes of `k * 2654435761`
for `k` from 0 to 199999, in the same form, and a newline, and returns 0.
Its sample theorems state one fact about the bytes it writes to `stdout`
(`Common.written`: the bytes the responses to its calls of `putchar`
write, up to and including the first call that reports an error, `EOF`):
**field 0 is `9be17165`** (cut at spaces): FNV-1a of eight zero bytes,
the hash of 0, is `0x9be17165`. (The other hashes are in the full
description, not the statements.) The model, the hash and the output
`output`, is in `TrackerTheorems/Bytes/Model.lean`, and the fact about
it, `output_piece0`, in `TrackerTheorems/Bytes/Math.lean`.

The world is `{}` (`Common.World`): `putchar` is the only library
function, with its contract, there is no `stdin`, and the environment's
top-level caller is a hosted program's, calling in at `main`'s address
only (`Libc.hostedTopAt`, with `SymsAt` tying the address to `main`'s
block).

* **The C theorem** (`CSpec`, proved by `c_spec`): for every option
  record of the unit (`program`, `TrackerTheorems/Bytes/Program.lean`)
  under the C17 profile (`Common.UnitOpts`), the link is well formed,
  the world fits it (`Common.WorldFits`, decided), and the fact is not
  vacuous (`Common.Realizable`: some execution calls `main` and returns
  with no call of `putchar` failing); and, for every image area, from
  every initial state of the open semantics with `main` at its address,
  no execution has undefined behaviour, every library call it makes is
  `putchar` (`Common.CallsOK`), and every behaviour `Says` that the
  text up to its first space is `9be17165` (`Common.Piece`): the bytes
  written have that field; or the environment stopped before calling the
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
`c_run`, `TrackerTheorems/Bytes/Theorem.lean`, and `machine_run`,
`TrackerTheorems/Bytes/Machine.lean`).
-/

namespace TrackerTheorems.Bytes

/-- **The C theorem's statement**: the link is well formed, the world
`{}` fits it, some execution returns with no failed call, and from every
initial state the program has no undefined behaviour, calls only
`putchar`, and the bytes it writes up to the first space are `9be17165`
(as far as it gets, where a call fails or the environment cuts it short:
`Common.Says`). -/
def CSpec : Prop := Common.CSpecOf [program] {} (Common.Says {} (Common.Piece ' ' 0 "9be17165"))

/-- **The machine-code corollary's statement**: for every link of the
program compiled under the C17 profile, from a loaded state
(`Open.LinkLoaded`) and with an image area covering its footprint, some
initial state of the source matches the image and calls only `putchar`,
and every behaviour of the machine is, through the boundary relation, a
source behaviour that `Common.Says` the bytes written up to the first
space are `9be17165` (that field, or, where a call failed, the
environment stopped before the call in, breached its contract or idled
in a call of `putchar`, a prefix of a text with it), or extends a prefix
of one after which the environment broke its contract, or is a
stack-exhaustion fault after a prefix of one (`Common.MachineSpecOf`). -/
def MachineSpec : Prop := Common.MachineSpecOf [program] {} (Common.Says {} (Common.Piece ' ' 0 "9be17165"))

end TrackerTheorems.Bytes
