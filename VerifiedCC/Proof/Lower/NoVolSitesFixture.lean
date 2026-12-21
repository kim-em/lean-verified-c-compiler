/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Rel

/-!
# A use of the no-volatile-byte invariant outside the lowering's proof

A fixture of `NoVolSitesTests.lean`: `reintroduced` projects `InvAt.novol`,
which `NoVolSitesTests`' sweep refuses in the import closure of the main
theorems' modules. Nothing in that closure imports this module (only
`NoVolSitesTests` does), so the sweep, rooted at the main theorems'
modules, does not reach it, and finds it once this module is a root too.
-/

namespace VerifiedCC.Proof.Lower.NoVolSitesFixture

open LeanCFrontend VerifiedCC.IR VerifiedCC.Proof.Lower

/-- Projects `InvAt.novol`. -/
theorem reintroduced {fl : Bool} {ps : List Ast.Program} [Profiles ps] {s : C.State} (h : InvAt fl ps s) :
    ∀ m, memOf s = some m → NoVolMem m := h.novol

end VerifiedCC.Proof.Lower.NoVolSitesFixture
