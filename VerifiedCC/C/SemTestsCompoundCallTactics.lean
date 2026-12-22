/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

import VerifiedCC.C.SemTests
import VerifiedCC.C.WritableTactics

/-!
# Tactic macros of `VerifiedCC.C.SemTestsCompoundCall`

They live here, not in the test module, so that a named test's own module declares no
syntax (scripts/mutation_check.py, `env_errors`; docs/design/MUTATIONS.md, *How it
runs*): its parse could not be checked in a mutant whose test fails. A module between
a mutated one and the test, as this one is, is checked in the mutant too.
-/

namespace VerifiedCC.C.SemTestsCompoundCall

open LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.C.SemTests

set_option hygiene false in
/-- The step of `x += y` with `x` at `v`, its right operand's footprint
`fp`, when the operands do not conflict and the sum is representable
(C17 6.5p5): it stores and yields the sum (for a concrete footprint `fp`,
and numerals `v`, `y` and their sum `r` that each fit in the low byte:
the load witness spells the stored `int` as `[r, 0, 0, 0]`). -/
macro "compoundStep" v:term:max r:term:max : tactic => `(tactic| (
  refine ⟨_, _, .compound (c := .int 4 true) (al := 4) (b := 0) (off := 0) (s := true) (w := 32)
    (m₁ := (memI $v).commit (.blk 0 0 .whole) true) (m₂ := (memI $v).commit (.blk 0 0 .whole) true)
    (m₃ := (memI $v).commit (.blk 0 0 .whole) true) rfl rfl
    ⟨noConflict_nil_left _, by unfold Conflict Touch.Same; decide⟩
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
      (.int (ints := [$v, 0, 0, 0]) (exposeInts _ [$v, 0, 0, 0]) rfl)) (by simp))
    (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .int) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4)))
      rfl (by writable_bytes) rfl) (by unfold WriteClash Touch.Same; decide), ?_⟩
  exact ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
    (.int (ints := [$r, 0, 0, 0]) (exposeInts _ [$r, 0, 0, 0]) rfl)⟩))

set_option hygiene false in
/-- `compoundStep` in a memory other than `memI v`, whose `int` at
block 0 is still `v` (the memory left by a builtin's store; `v` and `r`
fit in the low byte, as there). -/
macro "compoundStepAt" v:term:max r:term:max : tactic => `(tactic| (
  refine ⟨_, _, .compound (c := .int 4 true) (al := 4) (b := 0) (off := 0) (s := true) (w := 32) rfl rfl
    ⟨noConflict_nil_left _, by unfold Conflict Touch.Same; decide⟩
    (.ofLoad (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
      (.int (ints := [$v, 0, 0, 0]) (exposeInts _ [$v, 0, 0, 0]) rfl)) (by simp))
    (.int (k₂ := .int) (.inr (.inl rfl)) rfl rfl) rfl rfl (.int (k₂ := .int) (.inr (.inr (.inr (.inl rfl)))) rfl rfl)
    (.mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4)))
      rfl (by writable_bytes) rfl) (by unfold WriteClash Touch.Same; decide), ?_⟩
  exact ⟨_, .mk (.blk rfl rfl rfl (by decide) (aligned_of _ _ _ 0 4 rfl (Nat.dvd_refl 4) (Nat.dvd_zero 4))) rfl
    (.int (ints := [$r, 0, 0, 0]) (exposeInts _ [$r, 0, 0, 0]) rfl)⟩))

end VerifiedCC.C.SemTestsCompoundCall
