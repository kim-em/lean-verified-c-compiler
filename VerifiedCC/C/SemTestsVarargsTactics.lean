/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

import VerifiedCCSpec.C.Step

/-!
# The tactic and term macros of `VerifiedCC.C.SemTestsVarargs`

They live here, not in the test module, so that a named test's own module declares no
syntax (scripts/mutation_check.py, `env_errors`; docs/design/MUTATIONS.md, *How it
runs*): its parse could not be checked in a mutant whose test fails. A module between
a mutated one and the test, as this one is, is checked in the mutant too.
-/

namespace VerifiedCC.C.SemTestsVarargs

open LeanCFrontend LeanCFrontend.Ast

set_option hygiene false in
macro "ap_get" gp:term:max o:term:max : tactic =>
  `(tactic| exact get_ap $gp $o rfl ⟨rfl, rfl⟩ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

set_option hygiene false in
/-- The `VaShape` premise of `Red.vaArgReg` and `Red.vaArgOvf` for the
scalar and simple pointer `va_arg` types these tests request: it holds
whatever the recorded type. (Not for every type with no variable length:
`int (*)[2]` against `int (*)[3]` compares the fixed lengths.) -/
macro "va_shape" : tactic =>
  `(tactic| (intro _ t _ _ _ _ _; cases t <;> (try (rename_i q; cases q)) <;> trivial))

set_option hygiene false in
macro "not_env" : term => `(⟨notEnv_of (by decide), notEnv_of (by decide)⟩)

set_option hygiene false in
/-- The overflow area (2) of these memories is at 512, aligned to 16. -/
macro "ovf_al" : term =>
  `(fun _ hb _ ha => by injection hb with hb; subst hb; injection ha with ha; subst ha; decide)

set_option hygiene false in
macro "ap_inv" : term =>
  `(fun h => apAt_inv (by decide) (by decide) (by decide) (by decide) h)

set_option hygiene false in
/-- `ap` in `apF gp fp o m`, read, for `va_arg_sse_reads_slot`. -/
macro "apF_get" : term =>
  `(fun h => apF_inv (by decide) (by decide) (by decide) (by decide) h)

set_option hygiene false in
/-- The bound as `VaShape` reads it. -/
macro "actN_bound" : term => `(by decide)

end VerifiedCC.C.SemTestsVarargs
