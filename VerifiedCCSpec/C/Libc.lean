/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Env

/-!
# Contracts of the C library and of a hosted program's caller

Contracts in the format of `C.Contract` and `C.EnvSpec.topLevel`
(`VerifiedCCSpec/C/Env.lean`), for the environment of a whole program
(docs/C-SEMANTICS.md, *External contracts*). The main theorems mention
none of them: they quantify over every environment `E`. The tracker's
sample theorems (docs/TRACKER.md, *Theorems*) are stated in an
environment with these, so a reader of those theorems trusts these
definitions as part of their statements.

* `putchar`, C17 7.21.7.8 (with `putc`, 7.21.7.7, and `fputc`, 7.21.7.3;
  C99 7.19.7.10, 7.19.7.9, 7.19.7.3, the same for both editions).
* `hostedTop`, the top-level caller of a hosted program: the startup that
  calls `main` once (C17 5.1.2.2.1) and the `exit` that returning from it
  is (5.1.2.2.3, 7.22.4.4).
-/

namespace VerifiedCC.C.Libc

/-- No operation of `ops` reads the units' memory (`EnvOp.read`). -/
def NoReads (ops : List EnvOp) : Prop := ∀ op ∈ ops, ∀ a v, op ≠ .read a v

/-- `EOF` (C17 7.21.1p3: a negative `int`), `-1` with glibc. -/
def eof : BitVec 32 := -1

/-- **`putchar`'s contract** (C17 7.21.7.8p2, 7.21.7.3p2, p3:
`putchar(c)` writes `c` converted to `unsigned char` to `stdout` and
returns it; on a write error it returns `EOF`): for an `int` argument `c`
(`AbiVal.mk 32 c`, `int` on x86-64 Linux), the call returns, and either
it wrote the byte (`EnvOp.output 1`, file descriptor 1 standing for
`stdout`) and returns it as an `unsigned char` converted to `int`, or it
returns `EOF` after writing that byte or nothing (whether the byte went
out before the error is not said, 7.21.7.3p3). No other response is
allowed: no operation on the units' memory, no callback, no
termination, no operation before the return (`envStep`), and it does
not compute for ever (`diverge`, which the semantics does not check).
The precondition is `True`: every `int` argument is valid. No type is
given (`Contract.type`), so a call is not checked against one. -/
def putchar : Contract where
  allowed _ _ args _ ev := ∃ c : BitVec 32, args = [.mk 32 c] ∧ ∃ r ops, ev = .extRet (some (.mk 32 r)) ops ∧
    ((r = (c.truncate 8).zeroExtend 32 ∧ ops = [.output 1 (c.truncate 8)]) ∨
      (r = eof ∧ (ops = [] ∨ ops = [.output 1 (c.truncate 8)])))
  diverge _ _ _ _ := False

/-- **The top-level caller of a hosted program** (`EnvSpec.topLevel`):
its first response, with the empty trace, calls a function of the units
with no arguments (`main`, C17 5.1.2.2.1: the units share no other
function with the environment unless they export one or let its
address escape, and a call in to any other address is the
environment's violation, `EnvViolation`); with a trace whose last event
is the return of that call with an `int` (`retOut`), it ends the
process with that value as its status (5.1.2.2.3: returning from the
initial call of `main` is equivalent to calling `exit` with its value;
7.22.4.4p5). Neither response reads the units' memory
(`NoReads`: a whole program shares none of it with the startup code).
No other response is allowed: no second call in, no `abort`, no
`exit` before `main` returns. -/
def hostedTop (log : List Event) : Event → Prop
  | .callIn _ args ops => log = [] ∧ args = [] ∧ NoReads ops
  | .exit s ops => (∃ pre sn, log = pre ++ [.retOut (some (.mk 32 s)) sn]) ∧ NoReads ops
  | _ => False

end VerifiedCC.C.Libc
