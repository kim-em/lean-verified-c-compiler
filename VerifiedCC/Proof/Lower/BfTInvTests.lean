/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.TInvStep

/-!
# The typing invariant at `bf := true`

Bit-fields, PR BF-4b-iv-b: `TInvAt.cstep` and `TInvAt.cstep₀` hold at
`bf := true` for units with `Typed.checkAt` at `bf := true`, where
`Typed` types the bit-field accesses; a redex step keeps `TRAt` there
(`RStepA.tr`, `red_TR`). A regression that pins any of them back to
`bf := false` fails here. The progress invariant (`Progress.SInvAt`)
stays at the flags without `bf`.
-/

namespace VerifiedCC.Proof.Lower.BfTInvTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.CStep VerifiedCC.Proof.Lower

example {ps : List Program} [Profiles ps] {F : Progress.Flags}
    (hT : ∀ P ∈ ps, Typed.checkAt F.fl P F.va F.vo F.am true = true) {E : C.EnvSpec}
    {log : List C.Event} {s s' : C.State} {l}
    (h : C.Step (srcL ps) E log s l s') (hsi : Progress.SInvAt F (srcL ps) s true) (hs : TInvAt ps F s true)
    (hvv : F.va = true → F.vo = false ∧ F.am = false) :
    TInvAt ps F s' true :=
  TInvAt.cstep hT h hsi hs hvv

example {L : C.Linked} {a : C.Act} {fl vl vo am mem : Bool} {Y : Typed.Ctx} {k k' : C.RExpr} {m m' : C.Mem}
    (h : RStepA L a k m k' m') (hk : TRAt Y ⟨fl, vo, vl, am, mem⟩ k true) : TRAt Y ⟨fl, vo, vl, am, mem⟩ k' true :=
  RStepA.tr h hk

end VerifiedCC.Proof.Lower.BfTInvTests
