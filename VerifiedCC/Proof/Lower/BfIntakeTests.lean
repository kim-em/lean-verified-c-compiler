/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.RetainedTests

/-!
# The intake's seams and facts at `bf := true`

Bit-fields, PR BF-4b-iv-c-1: the intake's decision (`sourceCheckAt`),
the lowering (`lowerKAt`, `LowersAt`) and the intake facts the setting
reads off a lowering (`SF.lowerAt_units`, `SF.memResAt`,
`sliceFacts_setting`, `objPos_init`, `autoVolOK_of_lower`,
`VolFree.inSlice_of_lowers`) take the flag
`bf` of `Typed`'s bit-field typing, and hold at `bf := true`. The
abstract examples state each fact's interface at `bf := true`, from a
premise at `true`; a regression that pins one of those statements back
to `bf := false` fails here. The concrete check is the intake's decision
only: `ClosedAtTests.cUnit`, which has no bit-field designator, passes
`sourceCheckAt` at `bf := true`, as at `false`.
-/

namespace VerifiedCC.Proof.Lower.BfIntakeTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Frontend VerifiedCC.Proof.Lower
open VerifiedCC.Proof.Lower.ClosedAtTests (cUnit)

/-- The intake at `bf := true` reads `Typed.checkAt` at `bf := true`. -/
example {F : Progress.Flags} {p : Program} (h : sourceCheckAt F p true = .ok ()) :
    Frontend.Typed.checkAt F.fl p F.va F.vo F.am true = true :=
  (sourceCheckAt_ok h).2.1

/-- A unit with `Typed.checkAt` at `bf := true` (and the source
predicates and `Scoped`) passes the intake there. -/
example {F : Progress.Flags} {p : Program} (hr : (sourceRejectionsAt F.fl p).isEmpty = true)
    (ht : Frontend.Typed.checkAt F.fl p F.va F.vo F.am true = true) (hs : Proof.Progress.Scoped p) :
    sourceCheckAt F p true = .ok () :=
  sourceCheckAt_of hr ht hs

/-- `cUnit` passes the intake at `bf := true`. -/
theorem cUnit_src_bf (vo : Bool) : sourceCheckAt ⟨true, vo, false, false, false⟩ cUnit true = .ok () := by
  have h : (sourceCheckAt ⟨true, vo, false, false, false⟩ cUnit true).isOk = true := by cases vo <;> decide +kernel
  cases hc : sourceCheckAt ⟨true, vo, false, false, false⟩ cUnit true with
  | ok u => rfl
  | error e => rw [hc] at h; cases h

section
variable {am mem fl vo : Bool} {ps : List Program} [Profiles ps] {us : List Lc.Unit}
  (hl : LowersAt ⟨fl, vo, false, am, mem⟩ (Profiles.retained ps) ps us true)
include hl

/-- The units' typing at `bf := true`, off their lowering. -/
example : ∀ p ∈ ps, Frontend.Typed.checkAt fl p false vo am true = true ∧ Proof.Progress.Scoped p :=
  SF.lowerAt_units hl

example {P : Program} (hP : P ∈ ps) : Progress.MemResOK Target.x86_64_linux P := SF.memResAt hl hP

example : DefsOKAt fl ps ∧ RetsOKAt fl ps ∧ ObjsPos ps := sliceFacts_setting hl

example : ∀ P ∈ ps, AutoVolOK Target.x86_64_linux P := autoVolOK_of_lower hl

example {u : Nat} {P : Program} (hP : ps[u]? = some P) : Frontend.Slice.InSliceAt fl P := VolFree.inSlice_of_lowers hl hP

example {m₀ : C.Mem} (hm : C.InitMem (srcL ps) m₀) : CStep.ObjPos m₀ := objPos_init hl (SF.lowerAt_units hl) hm

end

end VerifiedCC.Proof.Lower.BfIntakeTests
