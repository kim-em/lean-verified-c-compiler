/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Keeps

/-!
# A scope of one block, kept

A block statement that declares one object (C17 6.8.2p2: the object's
lifetime is the block's, 6.2.4p6) allocates it at `T.next` and frees it
at the block's end. If the memory `X` within the block, after the
allocation and any writes to the new block, differs from a memory `T`
only by that block (and the clock the allocation advanced), then any
memory `m₂` that keeps `X`, with the block then freed, keeps `T`
(`Keeps.scope`; for `KeepsP`, `KeepsP.scope`). `Keeps.call` is the case
of a parameter's cell.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C

/-- **`X` is `T` with one more block, at `T.next`**, private (neither
shared with the environment nor its address exposed), the clock one
further on. -/
structure OneMore (T X : Mem) : Prop where
  next : X.next = T.next + 1
  clock : X.clock = T.clock + 1
  old : ∀ b, b < T.next → X.blocks b = T.blocks b
  new : ∃ blk, X.blocks T.next = some blk ∧ blk.shared = false ∧ blk.exposed = false
  rest : { X with blocks := T.blocks, next := T.next, clock := T.clock, extDefs := T.extDefs } = T
  ext : X.extDefs = T.extDefs

theorem OneMore.constraints {T X : Mem} (h : OneMore T X) : X.constraints = T.constraints := by
  have e := h.rest; rw [← e]

/-- **A scope of one block** (module documentation). -/
theorem Keeps.scope {T X m₂ : Mem} (hX : OneMore T X) (h : Keeps X m₂) : Keeps T (m₂.freeAll [T.next]) := by
  have hnl := h.next_le; rw [hX.next] at hnl
  have hcl := h.clock_le; rw [hX.clock] at hcl
  obtain ⟨blk₀, hb₀, hsh₀, hex₀⟩ := hX.new
  obtain ⟨blk, hblk⟩ : ∃ blk, m₂.blocks T.next = some blk := ⟨blk₀, by rw [h.old _ (by rw [hX.next]; bomega), hb₀]⟩
  have hfa : m₂.freeAll [T.next] = m₂.free T.next blk := by simp [Mem.freeAll, hblk]
  have hsh : blk.shared = false ∧ blk.exposed = false := by
    rw [h.old _ (by rw [hX.next]; bomega), hb₀] at hblk
    cases hblk; exact ⟨hsh₀, hex₀⟩
  rw [hfa]
  refine ⟨?_, fun b hb => ?_, fun b blk' hb h' => ?_, fun b blk' hb h' => ?_, fun b hb => ?_, ?_, ?_, ?_⟩
  · simp [Mem.free, Mem.update]; bomega
  · have hne : b ≠ T.next := by bomega
    simp only [Mem.free, Mem.update, hne, ↓reduceIte]
    rw [h.old b (by rw [hX.next]; bomega), hX.old b hb]
  · simp only [Mem.free, Mem.update] at h'
    by_cases e : b = T.next
    · subst e; simp at h'; subst h'; exact ⟨rfl, _, rfl, Nat.lt_succ_self _⟩
    · simp only [e, ↓reduceIte] at h'
      obtain ⟨ha, d, hd, hlt⟩ := h.dead b blk' (by rw [hX.next]; bomega) h'
      exact ⟨ha, d, hd, by simp [Mem.free, Mem.update]; bomega⟩
  · simp only [Mem.free, Mem.update] at h'
    by_cases e : b = T.next
    · subst e; simp at h'; subst h'; exact hsh
    · simp only [e, ↓reduceIte] at h'
      exact h.priv b blk' (by rw [hX.next]; bomega) h'
  · have hne : b ≠ T.next := by simp [Mem.free, Mem.update] at hb; bomega
    simp only [Mem.free, Mem.update, hne, ↓reduceIte]
    exact h.fresh b (by simpa [Mem.free, Mem.update] using hb)
  · simp [Mem.free, Mem.update]; bomega
  · have e := h.rest
    have e' := hX.rest
    have hext := h.ext
    have hext' := hX.ext
    cases m₂; cases X; cases T
    simp only [Mem.free, Mem.update, Mem.mk.injEq] at e e' hext hext' ⊢
    simp_all
  · have := h.ext
    simpa [Mem.free, Mem.update, hX.ext] using this

theorem freeAll_setCons (cs : List PlaceCon) :
    ∀ (m : Mem) (bs : List BlockId), ({ m with constraints := cs } : Mem).freeAll bs = { m.freeAll bs with constraints := cs }
  | _, [] => rfl
  | m, b :: bs => by
    simp only [Mem.freeAll]
    split
    · next blk hb =>
      have := freeAll_setCons cs (m.free b blk) bs
      simp only [Mem.free, Mem.update] at this ⊢
      exact this
    · exact freeAll_setCons cs m bs

/-- **A scope of one block, kept but for placement constraints.** -/
theorem KeepsP.scope {T X m₂ : Mem} (hX : OneMore T X) (h : KeepsP X m₂) : KeepsP T (m₂.freeAll [T.next]) := by
  unfold KeepsP at h ⊢
  rw [← freeAll_setCons, ← hX.constraints]
  exact Keeps.scope hX h

/-! ### Memories one block on -/

namespace OneMore

/-- An allocation is one more block. -/
theorem alloc (T : Mem) (size align : Nat) (ty : DeclTy) (vr : List (Nat × Nat)) (kd : BlockKind) (o : Owner)
    (rl : Bool) : OneMore T (T.alloc size align ty vr kd o rl).1 where
  next := by simp [Mem.alloc]
  clock := by simp [Mem.alloc]
  old b hb := by simp [Mem.alloc, Mem.update, show b ≠ T.next by bomega]
  new := by simp [Mem.alloc, Mem.update]
  rest := by cases T; simp [Mem.alloc, Mem.update]
  ext := by simp [Mem.alloc, Mem.update]

/-- A write of the new block keeps it one more. -/
theorem setNew {T X : Mem} (h : OneMore T X) (off : Nat) (bs : List AByte) :
    OneMore T (setMem X T.next off bs) where
  next := by rw [setMem_next]; exact h.next
  clock := by rw [setMem_clock]; exact h.clock
  old b hb := by rw [setMem_blocks_ne (by bomega)]; exact h.old b hb
  new := by
    obtain ⟨blk, hb, hs, he⟩ := h.new
    exact ⟨_, setMem_blocks_self hb, by simpa [Mem.setBytes] using hs, by simpa [Mem.setBytes] using he⟩
  rest := by rw [setMem_eq]; exact h.rest
  ext := by rw [setMem_extDefs]; exact h.ext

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
    obtain ⟨blk, hbk, hs, he⟩ := h.new
    exact ⟨blk, by rw [setMem_next, setMem_blocks_ne (by bomega)]; exact hbk, hs, he⟩
  rest := by
    have e := h.rest
    rw [setMem_eq (m := T), setMem_eq (m := X)]
    cases X; cases T
    simp only [Mem.mk.injEq] at e ⊢
    simp_all
  ext := by simp only [setMem_extDefs]; exact h.ext

end OneMore

end VerifiedCC.Logic
