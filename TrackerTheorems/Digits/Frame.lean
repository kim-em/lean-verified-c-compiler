/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.Facts
import TrackerTheorems.Logic.Keeps
import TrackerTheorems.Logic.Statics

/-!
# The globals' frame

`GF bB bL bP m M`: `M` is `m` with the blocks below `m.next` kept, but
for the globals' blocks `bB`, `bL` and `bP` (`buf`, `len`, `pending`),
whose bytes alone may have changed. A call of `print_ulong` keeps its
caller's memory so (`print_ulong` and `next_digit` store into the
globals; `putchar` binds an external definition), and so keeps the
globals' cells (`GCells.gf`) and the caller's other blocks.
-/

namespace TrackerTheorems.Digits

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic

/-- **The globals' frame** (module documentation). -/
structure GF (bB bL bP : BlockId) (m M : Mem) : Prop where
  next_le : m.next ≤ M.next
  old : ∀ b, b < m.next → b ≠ bB → b ≠ bL → b ≠ bP → M.blocks b = m.blocks b
  flags : ∀ b ∈ [bB, bL, bP], ∀ blk, m.blocks b = some blk →
    ∃ blk', M.blocks b = some blk' ∧ { blk' with contents := blk.contents } = blk

namespace GF
variable {bB bL bP : BlockId} {m M M' : Mem}

theorem refl (m : Mem) : GF bB bL bP m m :=
  ⟨Nat.le_refl _, fun _ _ _ _ _ => rfl, fun _ _ blk hb => ⟨blk, hb, rfl⟩⟩

theorem trans (h₁ : GF bB bL bP m M) (h₂ : GF bB bL bP M M') : GF bB bL bP m M' where
  next_le := Nat.le_trans h₁.next_le h₂.next_le
  old b hb h1 h2 h3 := by
    rw [h₂.old b (Nat.lt_of_lt_of_le hb h₁.next_le) h1 h2 h3, h₁.old b hb h1 h2 h3]
  flags b hb blk hm := by
    obtain ⟨blk', hb', he⟩ := h₁.flags b hb blk hm
    obtain ⟨blk'', hb'', he'⟩ := h₂.flags b hb blk' hb'
    refine ⟨blk'', hb'', ?_⟩
    rw [← he, ← he']

/-- Blocks below `m.next` kept. -/
theorem of_old (hn : m.next ≤ M.next) (ho : ∀ b, b < m.next → M.blocks b = m.blocks b)
    (hG : ∀ b ∈ [bB, bL, bP], b < m.next) : GF bB bL bP m M where
  next_le := hn
  old b hb _ _ _ := ho b hb
  flags b hb blk hm := ⟨blk, by rw [ho b (hG b hb), hm], rfl⟩

theorem of_keeps (h : Keeps m M) (hG : ∀ b ∈ [bB, bL, bP], b < m.next) : GF bB bL bP m M :=
  of_old h.next_le h.old hG

theorem of_keepsE (h : KeepsE m M) (hG : ∀ b ∈ [bB, bL, bP], b < m.next) : GF bB bL bP m M :=
  of_old h.next_le (fun b hb => Keeps.old h b hb) hG

theorem setMem (h : GF bB bL bP m M) {b : BlockId} (hb : b ∈ [bB, bL, bP]) (off : Nat) (bs : List AByte) :
    GF bB bL bP m (VerifiedCC.Logic.setMem M b off bs) where
  next_le := by rw [setMem_next]; exact h.next_le
  old b' hb' h1 h2 h3 := by
    have hne : b' ≠ b := by
      intro e; subst e; simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      rcases hb with rfl | rfl | rfl <;> contradiction
    rw [setMem_blocks_ne hne, h.old b' hb' h1 h2 h3]
  flags b' hb' blk hm := by
    obtain ⟨blk', hb'', he⟩ := h.flags b' hb' blk hm
    by_cases e : b' = b
    · subst e
      exact ⟨_, setMem_blocks_self hb'', by rw [← he]; rfl⟩
    · exact ⟨blk', by rw [setMem_blocks_ne e, hb''], he⟩

theorem storeMem (h : GF bB bL bP m M) {b : BlockId} (hb : b ∈ [bB, bL, bP]) (n : Nat) (v : Int) :
    GF bB bL bP m (VerifiedCC.Logic.storeMem M b n v) := by
  rw [storeMem_eq_setMem]; exact h.setMem hb _ _

theorem bindExt (h : GF bB bL bP m M) (sym : String) (hh : Nat) (t : LeanCFrontend.Ast.FunType) (knr : Bool) :
    GF bB bL bP m (M.bindExt sym hh t knr) :=
  ⟨h.next_le, h.old, h.flags⟩

/-- The frame survives the death of a block of the callee's. -/
theorem freeAll (h : GF bB bL bP m M) (hG : ∀ b ∈ [bB, bL, bP], b < m.next) {c : BlockId} (hc : m.next ≤ c) :
    GF bB bL bP m (M.freeAll [c]) where
  next_le := by
    have : (M.freeAll [c]).next = M.next := by
      simp only [Mem.freeAll]; split <;> rfl
    rw [this]; exact h.next_le
  old b hb h1 h2 h3 := by
    rw [freeAll_blocks_notMem _ _ (by simp; bomega), h.old b hb h1 h2 h3]
  flags b hb blk hm := by
    rw [freeAll_blocks_notMem _ _ (by have := hG b hb; simp; bomega)]
    exact h.flags b hb blk hm
end GF

/-- **The globals' cells survive the frame.** -/
theorem GCells.gf {bB bL bP : BlockId} {m M : Mem} (h : GCells bB bL bP m) (hf : GF bB bL bP m M) :
    GCells bB bL bP M := by
  have hT : ∀ b ∈ [bB, bL, bP], ∀ blk, m.blocks b = some blk → ∃ blk', M.blocks b = some blk' ∧
      blk'.alive = blk.alive ∧ blk'.kind = blk.kind ∧ blk'.size = blk.size ∧ blk'.align = blk.align ∧
      blk'.volatile = blk.volatile ∧ blk'.shared = blk.shared ∧ blk'.isWritable = blk.isWritable := by
    intro b hb blk hm
    obtain ⟨blk', hb', he⟩ := hf.flags b hb blk hm
    rw [← he]
    exact ⟨blk', hb', rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨⟨bl, hbl, hl⟩, ⟨bp, hbp, hp⟩, ⟨bb, hbb, hb, hw⟩, hpr, hne⟩ := h
  obtain ⟨bl', hbl', e1, e2, e3, e4, e5, -, -⟩ := hT bL (by simp) bl hbl
  obtain ⟨bp', hbp', f1, f2, f3, f4, f5, -, -⟩ := hT bP (by simp) bp hbp
  obtain ⟨bb', hbb', g1, g2, g3, g4, g5, -, g7⟩ := hT bB (by simp) bb hbb
  refine ⟨⟨bl', hbl', ?_⟩, ⟨bp', hbp', ?_⟩, ⟨bb', hbb', ?_, by rw [g7]; exact hw⟩, ?_, hne⟩
  · unfold CellOK at hl ⊢; rw [e1, e2, e3, e4, e5]; exact hl
  · unfold CellOK at hp ⊢; rw [f1, f2, f3, f4, f5]; exact hp
  · unfold CellOK at hb ⊢; rw [g1, g2, g3, g4, g5]; exact hb
  · intro b hb'
    obtain ⟨blk, h1, h2⟩ := hpr b hb'
    obtain ⟨blk', h1', -, -, -, -, -, h6, -⟩ := hT b hb' blk h1
    exact ⟨blk', h1', h6.trans h2⟩

end TrackerTheorems.Digits
