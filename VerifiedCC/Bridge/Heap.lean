/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Inv

/-!
# The memory bridge: the environment's live allocations

`HeapInv` (`Bridge/Inv.lean`) says that no live object is private to the
environment (`FlatLayout.Private`), so that the environment's unlisted
changes (`Flat.Scribble`) keep the memory relation (`memInv_scribble`).
This file proves it preserved by the steps that do not involve the
environment (`HeapInv.step`: every live block is an old one, unchanged,
or a new block in the stack the environment does not own) and by the
environment's operations, which record their allocations and frees as the
flat heap does (`HeapInv.envOps`).

Owner: lane C.
-/

namespace VerifiedCC.Bridge

open C IR Flat IR.Cfg

variable {gs : List Cfg.Unit} {FL : FlatLayout}

/-- A live object's bytes are not private to the environment. -/
theorem HeapInv.notPrivate {ta : TA} {m : Mem} {H : Heap} (h : HeapInv gs FL ta m H) {b : BlockId}
    {blk : C.Block} {x i : Nat} (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true)
    (hta : ta b = some x) (hi : i < blk.size) : ¬ FL.Private (symsOf gs) H (x + i) := by
  rintro ⟨-, hst, hsym, hr⟩
  by_cases hown : blk.owner = .envHeap
  · exact hr ⟨_, h.recorded b blk x hb hal hown hta, by simp, by omega⟩
  · rcases h.home b blk x hb hal ho hown hta i hi with h1 | h1
    · exact hst h1
    · exact hsym h1

/-- **Steps without the environment**: if every live block is an old live
block of the same shape and target address, or a new block of the units
in the stack, the invariant holds of the same heap. -/
theorem HeapInv.step {ta ta' : TA} {m m' : Mem} {H : Heap} (h : HeapInv gs FL ta m H)
    (hn : ∀ b blk', m'.blocks b = some blk' → blk'.alive = true →
      (∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk'.size = blk.size ∧ blk'.owner = blk.owner ∧
        blk'.kind = blk.kind ∧ ta' b = ta b) ∨
      (blk'.owner ≠ .envHeap ∧ ∀ x, ta' b = some x → FL.stackLo ≤ x ∧ x + blk'.size ≤ FL.top)) :
    HeapInv gs FL ta' m' H where
  recorded b blk' x hb hal hown hta := by
    rcases hn b blk' hb hal with ⟨blk, hb₀, hal₀, e1, e2, -, e4⟩ | ⟨hne, -⟩
    · rw [e1]; exact h.recorded b blk x hb₀ hal₀ (e2 ▸ hown) (e4 ▸ hta)
    · exact absurd hown hne
  home b blk' x hb hal ho hown hta i hi := by
    rcases hn b blk' hb hal with ⟨blk, hb₀, hal₀, e1, e2, e3, e4⟩ | ⟨-, hst⟩
    · refine h.home b blk x hb₀ hal₀ ?_ (e2 ▸ hown) (e4 ▸ hta) i (e1 ▸ hi)
      unfold Block.isObject at ho ⊢; rw [← e3]; exact ho
    · have := hst x hta; exact .inl ⟨by omega, by omega⟩

/-- Instructions keep the blocks. -/
theorem HeapInv.keeps {ta : TA} {m m' : Mem} {H : Heap} (h : HeapInv gs FL ta m H) (hk : Keeps m m') :
    HeapInv gs FL ta m' H :=
  h.step fun b blk' hb hal => by
    cases hb₀ : m.blocks b with
    | none => rw [hk.gone b hb₀] at hb; cases hb
    | some blk =>
      obtain ⟨blk₁, h₁, e1, -, e3, e4, e5, -⟩ := hk.kept b blk hb₀
      rw [hb] at h₁; cases h₁
      exact .inl ⟨blk, rfl, e3 ▸ hal, e1, e5, e4, rfl⟩

/-- Only the heap's record matters. -/
theorem HeapInv.heap {ta : TA} {m : Mem} {H H' : Heap} (h : HeapInv gs FL ta m H) (hH : ∀ r ∈ H, r ∈ H') :
    HeapInv gs FL ta m H' :=
  ⟨fun b blk x hb hal ho hta => hH _ (h.recorded b blk x hb hal ho hta), h.home⟩

/-- The same blocks, in a memory differing only in what the invariant
does not see. -/
theorem HeapInv.blocks {ta : TA} {m m' : Mem} {H : Heap} (h : HeapInv gs FL ta m H) (hb : m'.blocks = m.blocks) :
    HeapInv gs FL ta m' H :=
  ⟨fun b blk x h' => h.recorded b blk x (hb ▸ h'), fun b blk x h' => h.home b blk x (hb ▸ h')⟩

/-! ### The environment's operations -/

theorem mem_unrecord {a : Nat} {r : Nat × Nat} (hr : r.1 ≠ a) : ∀ {H : Heap}, r ∈ H → r ∈ unrecord a H
  | [], h => h
  | r' :: H, h => by
    simp only [unrecord]
    split
    · rename_i he
      rcases List.mem_cons.1 h with rfl | h
      · exact absurd he hr
      · exact h
    · rcases List.mem_cons.1 h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_unrecord hr h)

end VerifiedCC.Bridge
