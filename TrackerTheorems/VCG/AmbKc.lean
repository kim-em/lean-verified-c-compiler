/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbEntry
import TrackerTheorems.Logic.InitStatic

/-!
# The committed classes at entry hold an ambiguity (`entry_simR`'s `hKc`)

A class the view commits at entry is that of a pointer some memory cell
holds whole (`ptrCellAt`: its eight fragments, as a store of the pointer
leaves them, of a live object): a parameter's slot holding an ambiguous
pointer argument, say. Its first fragment is a byte of the object that
holds the ambiguity (`EAmbAt`'s first clause): `eAmbAt_of_ptrCell`, and
`hKc_of_cells` for a list of classes.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.Sem VerifiedCC.Logic

theorem eAmbAt_of_ptrCell {M : Mem} {b : BlockId} {off al : Nat} {b₁ b₂ : BlockId} {j : Nat} {s : PtrSub}
    (h : ptrCellAt M b off al = some (.amb b₁ b₂ j s)) : EAmbAt M b₁ b₂ j := by
  unfold ptrCellAt at h
  split at h
  · rename_i blk hb
    split at h
    · rename_i hok
      exact .inl ⟨b, blk, off, s, 0, hb, hok.2.1, hok.2.2.1, by have := hok.2.2.2.1; omega,
        wholePtr_head h⟩
    · cases h
  · cases h

/-- **`entry_simR`'s `hKc`** from cells holding a pointer of each class whole. -/
theorem hKc_of_cells {m : Mem} {Kc : List Nat}
    (h : ∀ i ∈ Kc, ∃ b off al b₁ b₂ j s, ptrCellAt m b off al = some (.amb b₁ b₂ j s) ∧ m.ambRep j = m.ambRep i) :
    ∀ i ∈ Kc, ∃ b₁ b₂ j, m.ambRep j = m.ambRep i ∧ EAmbAt m b₁ b₂ j := by
  intro i hi
  obtain ⟨b, off, al, b₁, b₂, j, s, hc, hr⟩ := h i hi
  exact ⟨b₁, b₂, j, hr, eAmbAt_of_ptrCell hc⟩

end VerifiedCC.Logic.VCG
