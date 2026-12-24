/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Observed

/-!
# A scope of one block, kept

A block statement that declares one object (C17 6.8.2p2: the object's
lifetime is the block's, 6.2.4p6) allocates it at `T.next` and frees it
at the block's end. If the memory `X` within the block, after the
allocation and any writes to the new block, differs from a memory `T`
only by that block (and the clock the allocation advanced), then any
memory `m₂` that keeps `X`, with the block then freed, keeps `T`
(`Keeps.scope`, with `OneMore`, `OneMore.alloc` and `OneMore.setNew`, in
`Keeps.lean`, where `Keeps.call` is the case of a parameter's cell). Here:
the same for `KeepsP` (`KeepsP.scope`), and a write of an old block made
on both sides (`OneMore.setOld`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C

/-- **A scope of one block, kept but for placement constraints.** -/
theorem KeepsP.scope {T X m₂ : Mem} (hX : OneMore T X) (h : KeepsP X m₂) : KeepsP T (m₂.freeAll [T.next]) := by
  unfold KeepsP at h ⊢
  rw [← freeAll_setCons, ← hX.constraints]
  exact Keeps.scope hX h

/-! ### Memories one block on -/

namespace OneMore

/-- The same write of an old block on both sides keeps one more. -/
theorem setOld {T X : Mem} (h : OneMore T X) {b : BlockId} (hb : b < T.next) (off : Nat) (bs : List AByte) :
    OneMore (setMem T b off bs) (setMem X b off bs) where
  next := by simp only [setMem_next]; exact h.next
  clock := by simp only [setMem_clock]; exact h.clock
  old b' hb' := by
    rw [setMem_next] at hb'
    by_cases e : b' = b
    · subst e
      have hx := h.old b' hb
      unfold setMem
      cases hT : T.blocks b' with
      | none => simp only [hx, hT]
      | some blk => simp [hx, hT, Mem.update]
    · rw [setMem_blocks_ne e, setMem_blocks_ne e]; exact h.old b' hb'
  new := by
    obtain ⟨blk, hbk, hs, he, ha⟩ := h.new
    exact ⟨blk, by rw [setMem_next, setMem_blocks_ne (by bomega)]; exact hbk, hs, he, ha⟩
  rest := by
    have e := h.rest
    rw [setMem_eq (m := T), setMem_eq (m := X)]
    cases X; cases T
    simp only [Mem.mk.injEq] at e ⊢
    simp_all
  ext := by simp only [setMem_extCalls]; exact h.ext

end OneMore

end VerifiedCC.Logic
