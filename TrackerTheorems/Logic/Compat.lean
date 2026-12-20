/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Program

/-!
# Compatibility of a unit's types with themselves

(Sketch; the definition is normative.) `Linked.compatTy_none` shows `L.CompatTy u₁ u₂ t₁ t₂` for types naming
no structure or union, given that `tyCompatIn` succeeds on them with the
empty composite relation (so not `int *` and `long *`: C17 6.7.6.1p2
asks compatible pointed-to types). For a type of one unit that names
some (`struct cell *`), `Linked.compatTy_self` shows it with the
relation that relates each of a list `S` of the unit's composite table's
entries to itself, given that each matches itself under that relation
(`CompMatch`: the same tag and kind, and, only when both are complete,
the same layout and members matching member by member), the members'
own structure and union types among `S`; an entry left incomplete, such
as `struct opaque` with only a forward declaration, needs no memberwise
match. In C, within one unit a tag in one scope names one type
(C17 6.7.2.3p4, p5) and needs no memberwise check (6.2.7p1's concerns
separate translation units); the `CompMatch` witness is what the
model's `Linked.CompatTy` asks, including its layout checks of complete
composites.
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
(the model's `CompMatch` witness, which `Linked.CompatTy` asks; the
check `h` is computed). -/
theorem Linked.compatTy_self {L : Linked} {u : Nat} {t₁ t₂ : CType} (S : List Nat)
    (hS : ∀ a ∈ S, ∃ c, (L.comps u)[a]? = some c ∧ CompMatch (selfRel S) (L.enumRel u u) c c)
    (h : tyCompatIn (selfRel S) (L.enumRel u u) t₁ t₂ = true) : L.CompatTy u u t₁ t₂ := by
  refine ⟨selfRel S, fun a b hr => ?_, fun _ a b hr => (selfRel_eq hr).1, h⟩
  obtain ⟨rfl, ha⟩ := selfRel_eq hr
  obtain ⟨c, hc, hm⟩ := hS a ha
  exact ⟨c, c, hc, hc, hm⟩

end VerifiedCC.C
