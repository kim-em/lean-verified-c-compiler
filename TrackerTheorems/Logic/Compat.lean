/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program

/-!
# Compatibility of a unit's types with themselves

`Linked.compatTy_none` shows `L.CompatTy u₁ u₂ t₁ t₂` for types naming
no structure or union. For a type of one unit that names some
(`struct cell *`), `Linked.compatTy_self` shows it with the relation
that relates each of a list `S` of the unit's composite table's entries
to itself, given that each matches itself member by member under that
relation (`CompMatch`, C17 6.2.7p1), the members' own structure and
union types among `S`: within one unit, an entry is compatible only
with itself (C17 6.7.2.3p5), which the relation respects.
-/

namespace VerifiedCC.C

open LeanCFrontend.Ast

/-- The relation that relates each entry of `S` to itself. -/
def selfRel (S : List Nat) (a b : Nat) : Bool := a == b && S.contains a

theorem selfRel_eq {S : List Nat} {a b : Nat} (h : selfRel S a b = true) : a = b ∧ a ∈ S := by
  simp only [selfRel, Bool.and_eq_true, beq_iff_eq, List.contains_iff_mem] at h
  exact h

/-- **A unit's types are compatible with themselves** when the structure
and union types they name, `S`, each match themselves under `selfRel S`
(C17 6.2.7p1; the check `h` is computed). -/
theorem Linked.compatTy_self {L : Linked} {u : Nat} {t₁ t₂ : CType} (S : List Nat)
    (hS : ∀ a ∈ S, ∃ c, (L.comps u)[a]? = some c ∧ CompMatch (selfRel S) (L.enumRel u u) c c)
    (h : tyCompatIn (selfRel S) (L.enumRel u u) t₁ t₂ = true) : L.CompatTy u u t₁ t₂ := by
  refine ⟨selfRel S, fun a b hr => ?_, fun _ a b hr => (selfRel_eq hr).1, h⟩
  obtain ⟨rfl, ha⟩ := selfRel_eq hr
  obtain ⟨c, hc, hm⟩ := hS a ha
  exact ⟨c, c, hc, hc, hm⟩

end VerifiedCC.C
