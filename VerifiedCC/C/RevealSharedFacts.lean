import VerifiedCCSpec.C.Mem

/-!
# Facts about resolving shared dead fragments

`Mem.RevealShared` (part C2b of the indeterminate-read fix,
docs/design/CHOICE-ORACLE.md, section 10) at a memory that is already
resolved (`Mem.SharedResolved`) leaves it unchanged, and a memory with no
shared fragment, or no shared block, is resolved. The semantics tests
use these to give the handovers' resolutions. Not trusted.
-/

namespace VerifiedCC.C.Mem

/-- A resolved memory resolves only to itself: no step of
`RevealShared` can place a block. -/
theorem RevealShared.eq_of_resolved {m m' : Mem} (hr : m.RevealShared m') (h : m.SharedResolved) : m' = m := by
  induction hr with
  | done => rfl
  | @step m m₁ m₂ p hf hd _ ih =>
    have e : m₁ = m := by
      generalize hq : m.norm p = q at hd
      cases hd with
      | known => rfl
      | none => rfl
      | other => rfl
      | @fresh b off sb blk a hb hal hna _ =>
        have := h p hf b off sb blk hq hb hal
        rw [hna] at this; cases this
    subst e; exact ih h

/-- A memory whose shared bytes hold no fragment is resolved. -/
theorem sharedResolved_of_noFrag {m : Mem} (h : ∀ p, ¬ m.SharedFrag p) : m.SharedResolved :=
  fun p hp => absurd hp (h p)

/-- A memory with no shared block is resolved. -/
theorem sharedResolved_of_noShared {m : Mem} (h : ∀ b blk, m.blocks b = some blk → blk.shared = false) :
    m.SharedResolved :=
  sharedResolved_of_noFrag fun _ ⟨_, b, blk, _, _, ⟨hb, _, _, hs, _⟩, _⟩ => by
    rw [h b blk hb] at hs; cases hs

/-- Revealing a dead block's address keeps every live block. -/
theorem RevealDead.blocks_live {m m' : Mem} {q : Ptr} (h : RevealDead m q m') {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) : m'.blocks b = some blk := by
  cases h with
  | @fresh b₀ _ _ blk₀ _ hb₀ hal₀ =>
    have hne : b ≠ b₀ := by rintro rfl; rw [hb] at hb₀; cases hb₀; rw [hal] at hal₀; cases hal₀
    simp only [update, if_neg hne]; exact hb
  | _ => exact hb

/-- Resolving the shared dead fragments keeps every live block. -/
theorem RevealShared.blocks_live {m m' : Mem} (h : m.RevealShared m') {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) : m'.blocks b = some blk := by
  induction h with
  | done => exact hb
  | step _ hd _ ih => exact ih (hd.blocks_live hb hal)

/-- The resolution of a resolved memory: itself. -/
theorem revealShared_self {m : Mem} (h : m.SharedResolved) : m.RevealShared m := .done h

end VerifiedCC.C.Mem
