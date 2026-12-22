/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Common
import VerifiedCC.C.SemTestsLinkAttrs

/-!
# `MainFits` on links of two units

A unit's internal function whose assembler name is `main` (the
`static inline` helper of `VerifiedCC/C/SemTestsLinkAttrs.lean`) beside
another unit's external `main` is not a second start: the link fits
(`mainHelper_fits`). Two units each defining the external `main` do not
(`two_mains_refused`).
-/

namespace TrackerTheorems.Top.MainFitsTest

open VerifiedCC VerifiedCC.C LeanCFrontend LeanCFrontend.Ast VerifiedCC.C.SemTestsLinkAttrs
  VerifiedCC.C.SemTestsR1 TrackerTheorems.Common

/-- The helper's unit, then `main`'s. -/
def LHelper : Linked := LOf [unitOf #[] #[mainHelper], unitOf #[] #[mainFd mainRet0]]

theorem mainHelper_fits : MainFits LHelper :=
  ⟨1, mainFd mainRet0, mainRet0, by decide, rfl, rfl, by decide, rfl, by decide, rfl, rfl, by decide⟩

/-- Two units, each with the external `main`. -/
def LTwo : Linked := LOf [unitOf #[] #[mainFd mainRet0], unitOf #[] #[mainFd mainRet0]]

theorem two_mains_refused : ¬ MainFits LTwo := by
  rintro ⟨u, -, -, h, -⟩
  have : (List.range LTwo.units.length).filter
      (fun u => (LTwo.funDefIn u "main").any (·.1.linkage == .external)) = [0, 1] := by decide
  rw [this] at h
  cases h

end TrackerTheorems.Top.MainFitsTest
