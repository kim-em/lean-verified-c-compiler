/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Libc
import VerifiedCCSpec.C.Step
import VerifiedCCSpec.Sem.Behaviour

/-!
# The environment and the outcomes of the sample theorems

The tracker's whole programs write with `putchar` and are called by a
hosted program's startup (docs/TRACKER.md, *Theorems*). Their theorems
are stated in the environment `env A` (`putchar`'s contract,
`Libc.putchar`, and the top-level caller `Libc.hostedTop`; the image
area `A` is a parameter, which the machine-code corollaries instantiate
with any area that covers the loaded image's footprint), and state one fact about what the
program writes: every behaviour `Says P`, for a property `P` of the
characters the program passes to `putchar`, in order (`text`), such as
the value of one line (`Piece`). The proofs show more, the full
description `Outcome out`, where `out` is the whole output the program is
meant to write, and derive the fact from it (`TrackerTheorems/Says.lean`).
A run says that the program makes exactly the calls for `out`, each
answered as `putchar`'s contract allows: the character written to
`stdout`, or `EOF` (a write error, after which the program goes on). So
neither says that every character was written, and what the startup and
`exit` write is not constrained. `Says` and `Outcome` are meant with
`Behaves`: alone, a list of events that no execution has can satisfy
them.

In the open semantics the environment has control at the top level and
during each external call, and it may stop there (`.wait []` is final),
idle for ever during a call (`Step.envIdle`; a contract's `diverge` is
not checked by the semantics), or break its contract (`Beh.envBad`). So
the outcome is the run itself, or one of these after a prefix of it.
-/

namespace TrackerTheorems.Common

open VerifiedCC VerifiedCC.C VerifiedCC.Sem

/-- The environment of a whole program that writes with `putchar`:
`putchar`'s contract, every other function unconstrained (the programs
call no other), the hosted top-level caller, and the image area `A`. -/
def env (A : Nat → Prop) : EnvSpec where
  contract f := if f = "putchar" then Libc.putchar else Contract.any
  topLevel := Libc.hostedTop
  imageArea := A

/-- The `int` argument of `putchar` for the character `ch` (an ASCII
character: the programs pass digits, spaces and newlines). -/
def charArg (ch : Char) : BitVec 32 := BitVec.ofNat 32 ch.toNat

/-- **The events of the calls `putchar(c)` for each character of `s`**,
in order, each answered as `putchar`'s contract allows (it wrote the
byte and returned it, or returned `EOF`, having written it or not): the
calls attempt `s`, and write the characters whose calls succeed. The
byte a call writes is its argument converted to `unsigned char` (C17
7.21.7.3p2), so the character itself for one below 256 (the programs
pass ASCII), its low byte for another. -/
inductive Writes : List Char → List Event → Prop
  | nil : Writes [] []
  | cons {ch s r ops evs sp} :
      (∀ sv₀ sv, Libc.putchar.allowed .c17 [] [.mk 32 (charArg ch)] [] sv₀ sv (.extRet (some (.mk 32 r)) ops)) → Writes s evs →
      Writes (ch :: s) (.extCall "putchar" [.mk 32 (charArg ch)] sp :: .extRet (some (.mk 32 r)) ops :: evs)

/-- **The run of a program meant to write `out`**: the startup calls it
in (a function it can call with no arguments, which `Run` does not
name: that it is `main` is each program's own fact, for fib
`Fib.callIn_main`), it makes exactly the calls of `putchar`
for the characters of `out`, in order, each answered as the contract
allows (`Writes`), `main` returns 0, and the environment responds with
`.exit 0` (the modeled response carrying `exit`'s argument 0, not a
promise that the process then ended: `Libc.hostedTop`). The
environment's operations at the call in and at the end, and the
snapshot of the return, are any it makes. -/
def Run (out : String) (tr : List Event) : Prop :=
  ∃ fa ops lo top evs sn ops', Writes out.toList evs ∧
    tr = .callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 0)) sn, .exit 0 ops']

/-- **The run up to `main`'s return**: as `Run`, without the `.exit`
response. -/
def Returned (out : String) (tr : List Event) : Prop :=
  ∃ fa ops lo top evs sn, Writes out.toList evs ∧ tr = .callIn fa [] ops lo top :: evs ++ [.retOut (some (.mk 32 0)) sn]

/-- A prefix of the run. -/
def RunPrefix (out : String) (tr : List Event) : Prop := ∃ full, Run out full ∧ tr <+: full

/-- **The outcome of a behaviour of a program meant to write `out`**
(read with `Behaves`, module documentation):
* the run, ending with the `.exit 0` response (`Beh.term`);
* the environment stopping while it has control (`Beh.term` at
  `.wait []`): before it calls the program in, or once `main` has
  returned 0;
* after a prefix of the run, the environment breaking its contract with
  its next event (`Beh.envBad`, whose trace ends with that event);
* after a prefix of the run that ends with a call of `putchar`, the
  environment idling for ever in that call (`Beh.diverge`).

Nothing else: no undefined behaviour, no stuck state, no trap, no
infinite trace, and no divergence of the program's own. -/
def Outcome (out : String) : Beh Event → Prop
  | .term tr => Run out tr ∨ tr = [] ∨ Returned out tr
  | .envBad tr => ∃ p e, tr = p ++ [e] ∧ RunPrefix out p
  | .diverge tr => (∃ p c sp, tr = p ++ [.extCall "putchar" [.mk 32 c] sp]) ∧ RunPrefix out tr
  | _ => False

/-! ### The facts the sample theorems state

A sample theorem states one fact about what the program writes (a line,
a field), not the whole output: `Says P` for a property `P` of the
characters the program passes to `putchar` (`text`), such as `Piece`'s.
Each proof derives it from the program's full description, `Outcome`
(`says_of_outcome`, `TrackerTheorems/Says.lean`).
-/

/-- The character an event passes to `putchar`: the byte a call
`putchar(c)` attempts, its argument converted to `unsigned char` (C17
7.21.7.3p2), as a character (`charArg`'s inverse for a character below
256); other events pass none. -/
def evText : Event → List Char
  | .extCall "putchar" [.mk 32 c] _ => [Char.ofNat (c.truncate 8).toNat]
  | _ => []

/-- **The characters a trace passes to `putchar`**, in order. -/
def text (tr : List Event) : List Char := tr.flatMap evText

/-- **Piece `k` of the characters `T`, cut at `sep`, is `s`**, counting
from 0: the characters after the first `k` occurrences of `sep` (from the
start, for `k = 0`) up to the next one or the end. Pieces are fields, not
lines: an empty text has one empty piece, and a text that ends with
`sep` has an empty last piece. For `sep = '\n'` and a non-empty `s`, it
is line `k` (the facts the programs state are of non-empty pieces). -/
def Piece (sep : Char) (k : Nat) (s : String) (T : List Char) : Prop :=
  (T.splitOn sep)[k]? = some s.toList

/-- **Word `w` of piece `l` of the characters `T` is `s`**: some `L` is
piece `l` of `T`, cut at `lsep`, and piece `w` of `L`, cut at `wsep`, is
`s`. Both cuts are `Piece`'s, so they count from 0 and treat an empty
text, a trailing separator and an empty field as `Piece` does. For
`lsep = '\n'` and `wsep = ' '`, it is word `w` of line `l`. -/
def Word (lsep : Char) (l : Nat) (wsep : Char) (w : Nat) (s : String) (T : List Char) : Prop :=
  ∃ L : String, Piece lsep l L T ∧ Piece wsep w s L.toList

/-- Every character of `s` is a byte (below 256), as those `text`
records are. -/
def Bytes (s : List Char) : Prop := ∀ ch ∈ s, ch.toNat < 256

/-- **A behaviour whose writing has the property `P`** (read with
`Behaves`): the characters the program passes to `putchar` are some
`T` with `P T`, or a prefix of one such `T` of bytes (`Bytes`: characters
a run of `putchar` calls could pass), as far as it got:
* `Beh.term`: the environment stopped while in control (at the top
  level: before calling the program in, with an empty trace, or after it
  returned), or the modeled behaviour reached the final state `.halted`
  (for fib, after the `.exit 0` response: its `Outcome`; `Says` itself
  does not ask how); unless the trace is empty, what the
  program passed has the property;
* `Beh.envBad`: the environment's last event broke its contract, and
  what the program passed before it is a prefix of `T`;
* `Beh.diverge`: the trace ends with a call of `putchar` (the
  environment idles for ever in it), and what the program passed, that
  call's character included, is a prefix of `T`.

Nothing else: no undefined behaviour, no stuck state, no trap, no
infinite trace, and no divergence of the program's own. -/
def Says (P : List Char → Prop) : Beh Event → Prop
  | .term tr => tr = [] ∨ P (text tr)
  | .envBad tr => ∃ p e T, tr = p ++ [e] ∧ P T ∧ Bytes T ∧ text p <+: T
  | .diverge tr => (∃ p c sp, tr = p ++ [.extCall "putchar" [.mk 32 c] sp]) ∧ ∃ T, P T ∧ Bytes T ∧ text tr <+: T
  | _ => False

end TrackerTheorems.Common
