/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.UnionAdmit

/-!
# B2: the enumeration covers every pair the semantics compares

For a full expression that the check covers (`Expr.covered`), consider
every state its evaluation passes through (`ExprReach`), and every pair
of accesses compared there: the touched footprints of two unsequenced
operands (`C.KidsConflict`, `C.NoConflict`), and an operand's writes
against the node's own access (`C.WriteClash`, `C.CompoundNoConflict`).
Each such pair is one the enumeration lists (`pairs`), at positions
where the two touches may have been made (`Covers`).
-/

namespace VerifiedCC.Frontend.Slice

open LeanCFrontend LeanCFrontend.Ast

/-! ## Occurrences and pairs, structurally -/

theorem mem_zipIdx_attach {α : Type} {l : List α} {x : α} {i : Nat} :
    (∃ h, ((⟨x, h⟩ : {y // y ∈ l}), i) ∈ l.attach.zipIdx) ↔ l[i]? = some x := by
  constructor
  · rintro ⟨h, hm⟩
    rw [List.mem_zipIdx_iff_getElem?] at hm
    simp only [List.getElem?_attach, Option.pmap_eq_some_iff] at hm
    obtain ⟨a, _, hl, he⟩ := hm
    simp only [Subtype.mk.injEq] at he
    rw [he]; exact hl
  · intro hx
    refine ⟨List.mem_of_getElem? hx, ?_⟩
    rw [List.mem_zipIdx_iff_getElem?]
    simp only [List.getElem?_attach, Option.pmap_eq_some_iff]
    exact ⟨x, List.mem_of_getElem? hx, hx, rfl⟩

theorem mem_occs {n : ExprNode} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {o : Occ} :
    o ∈ occs (.mk n ty cat loc) ↔
      (ownTouch n = some o.write ∧ o = ⟨[], o.write, false, false⟩) ∨
      ∃ i k o', (kids n)[i]? = some k ∧ o' ∈ occs k ∧ o = o'.up n i := by
  rw [occs]
  simp only [List.mem_append, List.mem_flatMap, List.mem_map]
  constructor
  · rintro (h | ⟨⟨⟨k, hk⟩, i⟩, hm, o', ho', rfl⟩)
    · left
      split at h
      · rename_i w hw
        simp only [List.mem_singleton] at h
        subst h
        exact ⟨hw, rfl⟩
      · cases h
    · right
      exact ⟨i, k, o', (mem_zipIdx_attach.mp ⟨hk, hm⟩), ho', rfl⟩
  · rintro (⟨hw, he⟩ | ⟨i, k, o', hk, ho', rfl⟩)
    · left
      rw [hw, he]
      simp
    · right
      obtain ⟨h, hm⟩ := mem_zipIdx_attach.mpr hk
      exact ⟨(⟨k, h⟩, i), hm, o', ho', rfl⟩

end VerifiedCC.Frontend.Slice
