/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem

/-!
# Placing an allocation at a reused address

`alloc_consistent_at`: an allocation keeps a consistent placement when the
new block goes at an address `X` clear of every block whose lifetime may
overlap the new one's: the live blocks, and dead ones that died after the
current clock. A block that died earlier may share `X`, so a recursion of
any length reuses the same addresses, one slot per depth.
-/

namespace TrackerTheorems.Place

open VerifiedCC.C VerifiedCC.C.Mem

/-- The blocks of `m` whose lifetime may overlap that of a block born now. -/
def Overlaps (m : Mem) (blk : Block) : Prop :=
  blk.died = none ∨ ∃ d, blk.died = some d ∧ m.clock < d

theorem alloc_consistent_at {m : Mem} {pl : BlockId → Nat} (hc : Consistent m pl)
    (hb : ∀ b, m.next ≤ b → m.blocks b = none) {size align : Nat} {vr : List (Nat × Nat)} {k : BlockKind}
    {o : Owner} {rl : Bool} {X : Nat} (hX : X % align = 0) (hX0 : 0 < X) (hfit : X + size ≤ addrBound)
    (hclear : ∀ b blk, m.blocks b = some blk → Overlaps m blk → X + size ≤ pl b ∨ pl b + blk.size ≤ X)
    (hcon : ∀ c ∈ m.constraints, ∀ x, locOf (fun b => if b = m.next then x else pl b) c.p = locOf pl c.p ∧
      locOf (fun b => if b = m.next then x else pl b) c.q = locOf pl c.q) :
    Consistent (m.alloc size align vr k o rl).1 (fun b => if b = m.next then X else pl b) := by
  have hlt : ∀ b blk, m.blocks b = some blk → b < m.next := fun b blk h =>
    Nat.lt_of_not_le fun h' => by rw [hb b h'] at h; cases h
  refine ⟨fun b blk h => ?_, fun b b' blk blk' hne h h' ho ho' => ?_, fun c hcm => ?_⟩
  · simp only [Mem.alloc, Mem.update] at h
    by_cases e : b = m.next
    · subst e; simp only [↓reduceIte, Option.some.injEq] at h; subst h
      simp only [↓reduceIte]
      have hal : 0 < align := Nat.pos_of_ne_zero fun h => by rw [h, Nat.mod_zero] at hX; omega
      have hle : align ≤ X := Nat.le_of_dvd hX0 (Nat.dvd_of_mod_eq_zero hX)
      refine ⟨hX, hX0, ⟨hal, show align + size ≤ addrBound by omega, fun a ha => nomatch ha⟩, fun a ha => nomatch ha⟩
    · simp only [e, ↓reduceIte] at h ⊢; exact hc.1 b blk h
  · simp only [Mem.alloc, Mem.update] at h h'
    by_cases e : b = m.next
    · subst e
      have e' : b' ≠ m.next := fun h => hne h.symm
      simp only [e', ↓reduceIte, Option.some.injEq] at h' h ⊢
      subst h
      have : Overlaps m blk' := by
        unfold lifetimesOverlap at ho
        cases hd : blk'.died with
        | none => exact .inl hd
        | some d => rw [hd] at ho; exact .inr ⟨d, hd, ho⟩
      exact hclear b' blk' h' this
    · by_cases e' : b' = m.next
      · subst e'
        simp only [e, ↓reduceIte, Option.some.injEq] at h h' ⊢
        subst h'
        have : Overlaps m blk := by
          unfold lifetimesOverlap at ho'
          cases hd : blk.died with
          | none => exact .inl hd
          | some d => rw [hd] at ho'; exact .inr ⟨d, hd, ho'⟩
        exact (hclear b blk h this).symm
      · simp only [e, e', ↓reduceIte] at h h' ⊢
        exact hc.2.1 b b' blk blk' hne h h' ho ho'
  · have hcm' : c ∈ m.constraints := by simpa [Mem.alloc, Mem.update] using hcm
    rw [(hcon c hcm' X).1, (hcon c hcm' X).2]
    exact hc.2.2 c hcm'

end TrackerTheorems.Place
