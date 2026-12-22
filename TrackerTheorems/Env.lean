/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Libc
import VerifiedCCSpec.C.Step

/-!
# The environment the programs' derivations are proved in

A proof device, not part of any statement: the statements are in the
environment of their world (`Common.envOf`, `TrackerTheorems/Common.lean`).
The derivations of the programs' functions are proved in `env A`:
`putchar`'s contract, every other function unconstrained, the hosted
top-level caller `Libc.hostedTop` and the image area `A`. Its contracts
and image area are those of `Common.envOf {} S syms A`, and only its
top-level caller differs (`Top.envOf_eq`), so a derivation that never
waits at the top level is one in either (`Top.Reach.tl`).
-/

namespace TrackerTheorems.Common

open VerifiedCC VerifiedCC.C

/-- The environment of the programs' derivations (module documentation). -/
def env (A : Nat → Prop) : EnvSpec where
  contract f := if f = "putchar" then Libc.putchar else Contract.any
  topLevel := Libc.hostedTop
  imageArea := A

/-- The `int` argument of `putchar` for the character `ch` (an ASCII
character: the programs pass digits, spaces and newlines). -/
def charArg (ch : Char) : BitVec 32 := BitVec.ofNat 32 ch.toNat

end TrackerTheorems.Common
