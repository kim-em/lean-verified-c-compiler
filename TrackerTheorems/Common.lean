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
with the loaded image's footprint), and say that every behaviour has the
outcome `Outcome out`, where `out` is what the program writes.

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

/-- The `int` argument of `putchar` that writes the character `ch`
(an ASCII character: the programs write digits, spaces and newlines). -/
def charArg (ch : Char) : BitVec 32 := BitVec.ofNat 32 ch.toNat

/-- **The events of the calls `putchar(c)` for each character of `s`**,
in order, each answered as `putchar`'s contract allows (it wrote the
byte and returned it, or returned `EOF`). -/
inductive Writes : List Char → List Event → Prop
  | nil : Writes [] []
  | cons {ch s r ops evs} :
      Libc.putchar.allowed .c17 [] [.mk 32 (charArg ch)] [] (.extRet (some (.mk 32 r)) ops) → Writes s evs →
      Writes (ch :: s) (.extCall "putchar" [.mk 32 (charArg ch)] :: .extRet (some (.mk 32 r)) ops :: evs)

/-- **The run of a program that writes `out`**: the startup calls it in
(`main`, with no arguments), it makes exactly the calls of `putchar`
that write `out`, `main` returns 0, and the startup ends the process
with status 0. The environment's operations at the call in and at the
end, and the snapshot of the return, are any it makes. -/
def Run (out : String) (tr : List Event) : Prop :=
  ∃ fa ops evs sn ops', Writes out.toList evs ∧
    tr = .callIn fa [] ops :: evs ++ [.retOut (some (.mk 32 0)) sn, .exit 0 ops']

/-- **The run up to `main`'s return**: as `Run`, without the end of the
process. -/
def Returned (out : String) (tr : List Event) : Prop :=
  ∃ fa ops evs sn, Writes out.toList evs ∧ tr = .callIn fa [] ops :: evs ++ [.retOut (some (.mk 32 0)) sn]

/-- A prefix of the run. -/
def RunPrefix (out : String) (tr : List Event) : Prop := ∃ full, Run out full ∧ tr <+: full

/-- **The outcome of a behaviour of a program that writes `out`**:
* the run, ending with `exit` status 0 (`Beh.term`);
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
  | .diverge tr => (∃ p c, tr = p ++ [.extCall "putchar" [.mk 32 c]]) ∧ RunPrefix out tr
  | _ => False

end TrackerTheorems.Common
