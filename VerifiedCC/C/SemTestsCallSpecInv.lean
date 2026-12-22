/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsCallSpec
import VerifiedCC.C.SemTestsTls
import VerifiedCC.Proof.CallSpec.EnvClosed
import VerifiedCC.Proof.CallSpec.TopLevel

/-!
# Tests of the proofs about `CImplementsFrom` (#239, #913)

The uses of `VerifiedCC/Proof/CallSpec/EnvClosed.lean` (the semantics
keeps `Mem.EnvClosed`) and `VerifiedCC/Proof/CallSpec/TopLevel.lean` on
fixtures. They
are kept apart from `SemTestsCallSpec`, which does not import the proofs,
so that a mutation of `C/CallSpec.lean` that breaks a proof still reaches
the tests there (docs/design/MUTATIONS.md, *Milestone 14: function
specifications*).

* `h_seven_of_total`: `CImplements` for `int h() { return 7; }` from its
  `CallInTotal` alone (`cImplements_of_total`), with no proof of
  `KeepsInv`;
* `lv_envClosed`: a startup of real units (`SemTestsTls.LV`, booting to
  the waiting memory `mV`) satisfies the baseline invariant
  (`envClosed_of_init`);
* `startup_envClosed`: the `StartupEstablishes` result, that the
  startups of any units `L` do;
* `h_seven_noAbort`: `h`'s binding in `EnvSpec.any` carried to a
  top-level caller that never aborts, whatever the abort's operations,
  and still calls in (`noAbortEnv_abort`, `noAbortEnv_callIn`;
  `CImplementsFrom.topLevel_mono`).
-/

namespace VerifiedCC.C.SemTestsCallSpecInv

open VerifiedCC.C.SemTestsR2 VerifiedCC.C.SemTestsCallSpec

/-- **`h` implements its specification** given only that it is totally
correct: `KeepsInv` for `Mem.EnvClosed` is the semantics' own. -/
theorem h_seven_of_total : CImplements LH EnvSpec.any hSym (retSpec seven) :=
  Proof.CallSpec.cImplements_of_total fun _ _ _ _ _ _ _ _ hs hw hinv _ _ _ _ => h_total hs hw hinv

/-- **Startup establishes the baseline invariant** on `LV`'s startup
(`SemTestsTls.LV_boots`): its waiting memory is `EnvClosed`. -/
theorem lv_envClosed : SemTestsTls.mV.EnvClosed :=
  Proof.CallSpec.envClosed_of_init (E := EnvSpec.any) SemTestsTls.LV_boots (.refl _) rfl trivial

/-- ... and for any units. -/
theorem startup_envClosed (L : Linked) : StartupEstablishes L Mem.EnvClosed :=
  Proof.CallSpec.startupEstablishes_envClosed L

/-- The environment of `EnvSpec.any`, but with a top-level caller that
never aborts. -/
def noAbortEnv : EnvSpec := { topLevel := fun _ _ _ ev => ∀ ops, ev ≠ .abort ops }

/-- `noAbortEnv`'s top-level caller permits no abort, with any
operations. -/
theorem noAbortEnv_abort (log : List Event) (V₀ V : SharedView) (ops : List EnvOp) :
    ¬ noAbortEnv.topLevel log V₀ V (.abort ops) := fun h => h ops rfl

/-- ... and still permits a call in. -/
theorem noAbortEnv_callIn (log : List Event) (V₀ V : SharedView) (fa : Nat) (args : List AbiVal) (ops : List EnvOp)
    (lo top : Nat) : noAbortEnv.topLevel log V₀ V (.callIn fa args ops lo top) := fun _ h => by cases h

/-- **`h` implements its specification under a top-level caller that
permits less** (`CImplementsFrom.topLevel_mono`, #913): `noAbortEnv`'s
contracts and image area are `EnvSpec.any`'s. -/
theorem h_seven_noAbort : CImplements LH noAbortEnv hSym (retSpec seven) :=
  CImplementsFrom.topLevel_mono h_seven rfl rfl rfl fun _ _ _ _ _ => trivial

end VerifiedCC.C.SemTestsCallSpecInv
