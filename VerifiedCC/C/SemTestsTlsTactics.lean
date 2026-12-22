/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

import VerifiedCCSpec.C.Step
import VerifiedCCSpec.C.Tls
import VerifiedCCSpec.C.Closed
import VerifiedCCSpec.Frontend.Slice
import LeanCFrontend.Frontend
import Lean.Elab.Tactic

/-!
# Tactic macros of `VerifiedCC.C.SemTestsTls`

They live here, not in the test module, so that a named test's own module declares no
syntax (scripts/mutation_check.py, `env_errors`; docs/design/MUTATIONS.md, *How it
runs*): its parse could not be checked in a mutant whose test fails. A module between
a mutated one and the test, as this one is, is checked in the mutant too.
-/

namespace VerifiedCC.C.SemTestsTls

open Lean Elab Tactic
open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

set_option hygiene false in
/-- Every condition of `Linked.WF` but `tlsNoRef` (the hypothesis `h`),
for a program of the symbols `t` (a thread-local declaration, a symbol
since the typed initialiser refers to it) and `b`, with `hs`, `ho`,
`hod`, `hf`, `hfd` of `b` and `hot`, `hodt`, `hft`, `hfdt` of `t`. -/
macro "agg_wf_tac" : tactic => `(tactic| (
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, by decide⟩
  · intro P hP; simp only [LAgg, LArr, LStr, LUni, List.mem_singleton] at hP; subst hP; rfl
  all_goals intro s hs'; rw [hs] at hs'
  all_goals simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'
  all_goals rcases hs' with rfl | rfl
  all_goals simp only [ho, hod, hf, hfd, hot, hodt, hft, hfdt, List.mem_singleton, List.not_mem_nil, forall_eq,
    false_implies, implies_true, List.length_nil, List.length_singleton]
  all_goals first
    | decide | trivial | rfl
    | exact Linked.compatTy_none (by decide)
    | exact ⟨rfl, Linked.compatTy_none (by decide)⟩
    | exact fun n n' h h' => by injection h.symm.trans h'
    | (intro h; exact absurd h (by decide))
    | (intro i hi sym off hm; simp only [bAgg, gv, Option.some.injEq] at hi; subst hi; simp at hm)
    | exact ⟨trivial, Linked.compatTy_none (by decide)⟩
    | exact fun _ => rfl
    | exact ⟨trivial, ⟨fun a b => a == 0 && b == 0, fun a b h => by
        simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, by show _ ∧ _; decide⟩⟩,
        fun _ a b h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; omega, by decide⟩⟩
    | exact ⟨trivial, ⟨fun a b => a == 1 && b == 1, fun a b h => by
        simp only [Bool.and_eq_true, beq_iff_eq] at h; obtain ⟨rfl, rfl⟩ := h
        exact ⟨_, _, rfl, rfl, rfl, rfl, fun _ => ⟨rfl, rfl, ⟨_, List.Perm.refl _, rfl, by decide⟩⟩⟩,
        fun _ a b h => by simp only [Bool.and_eq_true, beq_iff_eq] at h; omega, by decide⟩⟩
    | ((repeat' (first | apply And.intro | intro _)) <;> first | exact .inl (by decide) | exact absurd ‹VerifiedCC.C.incElemSize _ _ _ = some _› (VerifiedCC.C.incElemSize_ne_some (by decide)) | exact absurd ‹(VerifiedCC.C.incElemSize _ _ _).isSome = true› (VerifiedCC.C.not_incElem (by decide)) | decide)))

end VerifiedCC.C.SemTestsTls
