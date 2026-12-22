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

theorem writableB_stack {H : Heap} {x : Nat} (h1 : FL.stackLo ≤ x) (h2 : x < FL.top) :
    writableB gs FL H x = true := by
  simp [writableB, h1, h2]

theorem writableB_mono {H : Heap} {x : Nat} (h : writableB gs FL [] x = true) : writableB gs FL H x = true := by
  unfold writableB at h ⊢
  simp only [inHeap, List.any_nil, Bool.false_and, Bool.or_false] at h
  rw [h, Bool.true_or]

theorem inSym_of_any {x : Nat} (h : ((FL.syms gs).any fun (s, n) => covers (FL.symAddr s) n x) = true) :
    InSym gs FL x := by
  obtain ⟨⟨s, n⟩, hm, hc⟩ := List.any_eq_true.1 h
  cases hb : FL.symAddr s with
  | none => simp [hb, covers] at hc
  | some b =>
    simp only [hb, covers, Bool.and_eq_true, decide_eq_true_eq] at hc
    exact ⟨s, n, b, hm, hb, hc.1, hc.2⟩

theorem inHeap_of_mem {H : Heap} {x y n : Nat} (h : (x, x + n) ∈ H) (hy : x ≤ y) (hy' : y < x + n) :
    inHeap H y = true :=
  List.any_eq_true.2 ⟨_, h, by simp [hy, hy']⟩

/-- **Program stores**: every byte of a live writable object is writable
in the flat machine (`writableB`). -/
theorem HeapInv.writable {ta : TA} {m : Mem} {H : Heap} (h : HeapInv gs FL ta m H) :
    Avoids ta m (fun x => !writableB gs FL H x) wSel := by
  intro b blk x i hb hal ho hw hta hi
  simp only [Bool.not_eq_false']
  by_cases hown : blk.owner = .envHeap
  · have hr := h.recorded b blk x hb hal hown hta
    have hs := h.apart b blk x hb hal hown hta i hi
    simp only [writableB, Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true']
    refine .inr ⟨inHeap_of_mem hr (by omega) (by omega), ?_⟩
    cases hc : ((FL.syms gs).any fun (s, n) => covers (FL.symAddr s) n (x + i))
    · rfl
    · exact absurd (inSym_of_any hc) hs
  · exact writableB_mono (h.homeW b blk x hb hal ho hw hown hta i hi)

/-- A live object's bytes are not private to the environment. -/
theorem HeapInv.notPrivate {ta : TA} {m : Mem} {H : Heap} (h : HeapInv gs FL ta m H) {b : BlockId}
    {blk : C.Block} {x i : Nat} (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true)
    (hta : ta b = some x) (hi : i < blk.size) : ¬ FL.Private (FL.syms gs) H (x + i) := by
  rintro ⟨-, hst, hsym, hr⟩
  by_cases hown : blk.owner = .envHeap
  · exact hr ⟨_, h.recorded b blk x hb hal hown hta, by simp, by omega⟩
  · rcases h.home b blk x hb hal ho hown hta i hi with h1 | h1
    · exact hst h1
    · exact hsym h1

/-- **Steps without the environment**: if every live block is an old live
block of the same shape and target address whose source address stays
revealed if it was, or a new block of the units in the stack, the
invariant holds of the same heap. -/
theorem HeapInv.step {ta ta' : TA} {m m' : Mem} {H : Heap} (h : HeapInv gs FL ta m H)
    (hn : ∀ b blk', m'.blocks b = some blk' → blk'.alive = true →
      (∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk'.size = blk.size ∧ blk'.owner = blk.owner ∧
        blk'.kind = blk.kind ∧ blk'.ty = blk.ty ∧ ta' b = ta b ∧ (blk'.addr = none → blk.addr = none)) ∨
      (blk'.owner ≠ .envHeap ∧ ∀ x, ta' b = some x → FL.stackLo ≤ x ∧ x + blk'.size ≤ FL.top)) :
    HeapInv gs FL ta' m' H where
  recorded b blk' x hb hal hown hta := by
    rcases hn b blk' hb hal with ⟨blk, hb₀, hal₀, e1, e2, -, -, e4, -⟩ | ⟨hne, -⟩
    · rw [e1]; exact h.recorded b blk x hb₀ hal₀ (e2 ▸ hown) (e4 ▸ hta)
    · exact absurd hown hne
  home b blk' x hb hal ho hown hta i hi := by
    rcases hn b blk' hb hal with ⟨blk, hb₀, hal₀, e1, e2, e3, -, e4, -⟩ | ⟨-, hst⟩
    · refine h.home b blk x hb₀ hal₀ ?_ (e2 ▸ hown) (e4 ▸ hta) i (e1 ▸ hi)
      unfold Block.isObject at ho ⊢; rw [← e3]; exact ho
    · have := hst x hta; exact .inl ⟨by omega, by omega⟩
  homeW b blk' x hb hal ho hw hown hta i hi := by
    rcases hn b blk' hb hal with ⟨blk, hb₀, hal₀, e1, e2, e3, et, e4, -⟩ | ⟨-, hst⟩
    · refine h.homeW b blk x hb₀ hal₀ ?_ (by rw [← selOK_wSel blk blk' e3 et e1]; exact hw) (e2 ▸ hown) (e4 ▸ hta) i (e1 ▸ hi)
      unfold Block.isObject at ho ⊢; rw [← e3]; exact ho
    · have := hst x hta
      exact writableB_stack (by omega) (by omega)
  apart b blk' x hb hal hown hta i hi := by
    rcases hn b blk' hb hal with ⟨blk, hb₀, hal₀, e1, e2, -, -, e4, -⟩ | ⟨hne, -⟩
    · exact h.apart b blk x hb₀ hal₀ (e2 ▸ hown) (e4 ▸ hta) i (e1 ▸ hi)
    · exact absurd hown hne
  revealed b blk' hb hal hown := by
    rcases hn b blk' hb hal with ⟨blk, hb₀, hal₀, -, e2, -, -, -, e5⟩ | ⟨hne, -⟩
    · cases h' : blk'.addr with
      | some _ => rfl
      | none => have := h.revealed b blk hb₀ hal₀ (e2 ▸ hown); rw [e5 h'] at this; cases this
    · exact absurd hown hne

/-- Instructions keep the blocks. -/
theorem HeapInv.keeps {ta : TA} {m m' : Mem} {H : Heap} (h : HeapInv gs FL ta m H) (hk : Keeps m m') :
    HeapInv gs FL ta m' H :=
  h.step fun b blk' hb hal => by
    cases hb₀ : m.blocks b with
    | none => rw [hk.gone b hb₀] at hb; cases hb
    | some blk =>
      obtain ⟨blk₁, h₁, e1, -, e3, e4, e5, e6⟩ := hk.kept b blk hb₀
      rw [hb] at h₁; cases h₁
      exact .inl ⟨blk, rfl, e3 ▸ hal, e1, e5, e4, hk.ty b blk blk' hb₀ hb, rfl, e6⟩

/-- Only the heap's record matters. -/
theorem HeapInv.heap {ta : TA} {m : Mem} {H H' : Heap} (h : HeapInv gs FL ta m H) (hH : ∀ r ∈ H, r ∈ H') :
    HeapInv gs FL ta m H' :=
  ⟨fun b blk x hb hal ho hta => hH _ (h.recorded b blk x hb hal ho hta), h.home, h.homeW, h.apart, h.revealed⟩

/-- The same blocks, in a memory differing only in what the invariant
does not see. -/
theorem HeapInv.blocks {ta : TA} {m m' : Mem} {H : Heap} (h : HeapInv gs FL ta m H) (hb : m'.blocks = m.blocks) :
    HeapInv gs FL ta m' H :=
  ⟨fun b blk x h' => h.recorded b blk x (hb ▸ h'), fun b blk x h' => h.home b blk x (hb ▸ h'),
    fun b blk x h' => h.homeW b blk x (hb ▸ h'), fun b blk x h' => h.apart b blk x (hb ▸ h'),
    fun b blk h' => h.revealed b blk (hb ▸ h')⟩

/-- Forgetting the recorded allocations that meet `[lo, hi)` keeps the
heap invariant when every live allocation of the environment of
positive size lies outside `[lo, hi)` (wholly below `lo` or at or above
`hi`; for an empty range this asks more than missing it). -/
theorem HeapInv.drop {ta : TA} {m : Mem} {H : Heap} (h : HeapInv gs FL ta m H) {lo hi : Nat}
    (hno : ∀ b blk x, m.blocks b = some blk → blk.alive = true → blk.owner = .envHeap → ta b = some x →
      0 < blk.size → x + blk.size ≤ lo ∨ hi ≤ x) :
    HeapInv gs FL ta m (heapDrop lo hi H) :=
  { h with
    recorded := fun b blk x hb hal how hta => by
      refine List.mem_filter.2 ⟨h.recorded b blk x hb hal how hta, ?_⟩
      simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not]
      by_cases hz : blk.size = 0
      · exact .inr (by omega)
      · rcases hno b blk x hb hal how hta (by omega) with h1 | h1
        · exact .inl (.inl (by omega))
        · exact .inl (.inr (by omega)) }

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
