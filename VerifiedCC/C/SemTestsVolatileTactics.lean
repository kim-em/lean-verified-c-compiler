/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

import VerifiedCCSpec.C.Step
import VerifiedCC.C.SemTests

/-!
# Tactic macros of `VerifiedCC.C.SemTestsVolatile`

They live here, not in the test module, so that a named test's own module declares no
syntax (scripts/mutation_check.py, `env_errors`; docs/design/MUTATIONS.md, *How it
runs*): its parse could not be checked in a mutant whose test fails. A module between
a mutated one and the test, as this one is, is checked in the mutant too.
-/

namespace VerifiedCC.C.SemTestsVolatile

open LeanCFrontend LeanCFrontend.Ast

/-- A linking of no units has an empty enum table at every unit, whatever
the activation (`vdecide`). -/
theorem enums_of_units_nil {L : Linked} (h : L.units = []) (u : Nat) : L.enums u = #[] := by
  simp [Linked.enums, h]

/-- `decide` by evaluation, for a goal whose free variables (an
activation's, say) its value does not depend on. -/
macro "vdecide" : tactic => `(tactic| ((try dsimp only [Act.start, Act.bind]) <;>
  (try rw [enums_of_units_nil rfl]) <;> decide))

/-- A redex the semantics covers (`RedInSlice`), as `RedUB.volVa` asks:
its operands are values and its node is of the slice (`NodeInSlice`). -/
macro "vinslice" : tactic => `(tactic| first
  | exact ⟨by vdecide, rfl, rfl, ⟨_, rfl⟩, .inl rfl, _, rfl, fun _ h => by cases h⟩
  | (refine ⟨?_, ?_⟩; vdecide; simp only [NodeInSlice]; first
    | vdecide
    | exact ⟨rfl, rfl, .inl ⟨rfl, ⟨_, rfl⟩, _, rfl⟩⟩
    | exact ⟨_, _, rfl, rfl, rfl⟩))

/-- A redex the semantics covers or a `nullptr_t` access
(`NullptrRedex`), as `RedUB.volObj` asks. -/
macro "vslice" : tactic => `(tactic| first
  | exact Or.inr ⟨rfl, rfl⟩
  | (refine Or.inl ?_; vinslice)
  | vinslice
  | trivial)

/-- Closes each premise of `Step.initZeroVol` for the tests in
`SemTestsVolatile.lean` (`vol_zero_event` and its neighbours),
independently of its position (whichever alternative proves it). A
mutant that changes the rule is rejected by the positive or negative
theorem that distinguishes the changed premise, not by this macro: one
adding a premise it can prove (`True`) passes here. -/
macro "zeroVol_tac" : tactic =>
  `(tactic| first | rfl | exact id | decide | exact .known rfl rfl rfl | exact .inl rfl | exact fun h => by cases h)

end VerifiedCC.C.SemTestsVolatile
