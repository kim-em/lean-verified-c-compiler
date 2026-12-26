/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.ReachVCG

/-!
# Stores outside the frame's slots

A write into a block below the frame's entry memory's `next` (a static,
a caller's object, an object a pointer parameter designates) is not into
a slot (`Fr.slot_ge`). The frame holds after it with the entry memory
written too (`Chain.setMem_lt`): what the caller later sees includes the
store (`Fr.ret` gives `Keeps (setMem m₀ ..) ..`). The block must not be
shared with the environment (`MemOK.setMem`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend

section
variable {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **A write into a block below the entry memory's `next`**: the frame
holds, its entry memory written too. -/
theorem Fr.setMem_lt (hF : Fr L m₀ A S M) {b : BlockId} (hb : b < m₀.next)
    (hsh : ∀ blk, M.blocks b = some blk → blk.shared = false) (off : Nat) (bs : List AByte)
    (hbs : AmbJoin M (BytesAmb bs) := by amb_none) :
    Fr L (VerifiedCC.Logic.setMem m₀ b off bs) A S (VerifiedCC.Logic.setMem M b off bs) := by
  refine ⟨⟨hF.base.ok.setMem hsh off bs hbs, ?_, ?_, ?_, hF.base.nodup⟩, hF.within⟩
  · have h := hF.base.chain.setMem_lt hb off bs
    simpa using h
  · intro s hs
    have hOK := hF.base.slots s hs
    have hne : s.b ≠ b := by have := hF.slot_ge hs; bomega
    exact ⟨hOK.loc, hOK.vol, hOK.val.of_blocks (setMem_blocks_ne hne)⟩
  · intro s hs
    obtain ⟨c, k, hck, h1, h2⟩ := hF.base.live s hs
    exact ⟨c, k, hck, h1, h2⟩

end

end VerifiedCC.Logic.VCG
