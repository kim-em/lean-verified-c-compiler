/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.SiftFacts
import TrackerTheorems.Logic.KeepsPFrame
import TrackerTheorems.Heapsort.Swap

/-!
# The memory of `sift`'s loop

From the caller's memory `m` (`SBase`: sound, `heap`'s block `bh` an
old block of `heap`'s shape), the memory at the head of `sift`'s loop,
the heap holding `a'` and `i` holding `i'` (`SFrame`): the two
parameter blocks pushed onto `heapSet m bh a'` (`F`), then kept but for
placement constraints (`KeepsP F M`: the blocks allocated after `F` are
dead, the loop body's `c` and `t` of earlier passes), the memory sound.

Within a pass of the loop body (`PFrame`), the body's two blocks `c` and
`t` are pushed onto that `M` (`P`) and kept but for constraints (`Q`).
A write into `c` or `t` is made in `P` and `Q` (`PFrame.setNew`); a
write of a record of the heap is made all the way down, from
`heapSet m bh a'`, which it turns into `heapSet m bh (updA a' c r)`
(`PFrame.heapW`); so is a store into `i` (`PFrame.storeI`). At the end
of the block, `c` and `t` die (`PFrame.close`, C17 6.2.4p2, p6), and at
a `return` the parameters die too (`SFrame.ret`).
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic

/-- **The caller's memory**: sound, `heap`'s block `bh` one of its
blocks, holding some records. -/
structure SBase (m : Mem) (bh : BlockId) : Prop where
  ok : MemOK m
  heap : ∃ a₀, HeapHolds bh m a₀
  lt : bh < m.next

section
variable {m : Mem} {bh : BlockId} (hB : SBase m bh)
include hB

theorem SBase.heapHolds (a : Arr) : HeapHolds bh (heapSet m bh a) a := by
  obtain ⟨a₀, blk, hb, hok, -⟩ := hB.heap; exact heapHolds_heapSet hb hok

theorem SBase.heapSet_ok (a : Arr) : MemOK (heapSet m bh a) := by
  obtain ⟨a₀, blk, hb, hok, -⟩ := hB.heap
  exact hB.ok.setMem (fun blk' h => by rw [hb] at h; cases h; exact hok.shared) _ _ (AmbJoin.noFrag heapBytes_noFrag)

theorem SBase.heapSet_heapSet (x y : Arr) : heapSet (heapSet m bh x) bh y = heapSet m bh y := by
  obtain ⟨a₀, h⟩ := hB.heap; exact HeapHolds.heapSet_heapSet h x y
end

/-- **The memory at the head of `sift`'s loop** (module documentation). -/
structure SFrame (m : Mem) (bh : BlockId) (a' : Arr) (i n : Nat) (F M : Mem) : Prop where
  pushed : Pushed (heapSet m bh a') F 2
  keeps : KeepsP F M
  ok : MemOK M
  ci : cellVal F m.next 4 true 4 = some (i : Int)
  cn : cellVal F (m.next + 1) 4 true 4 = some (n : Int)

section
variable {m : Mem} {bh : BlockId} {a' : Arr} {i n : Nat} {F M : Mem} (hB : SBase m bh)
  (h : SFrame m bh a' i n F M)
include hB h

omit hB in
theorem SFrame.fnext : F.next = m.next + 2 := by rw [h.pushed.next, heapSet, setMem_next]

omit hB in
theorem SFrame.next_le : m.next + 2 ≤ M.next := by rw [← h.fnext]; exact h.keeps.next_le

omit hB in
theorem SFrame.blocks_lt {c : BlockId} (hc : c < m.next + 2) : M.blocks c = F.blocks c :=
  h.keeps.old (by rw [h.fnext]; exact hc)

omit hB in
theorem SFrame.ci' : cellVal M m.next 4 true 4 = some (i : Int) := by
  rw [cellVal_eqB (h.blocks_lt (c := m.next) (by bomega)), h.ci]

omit hB in
theorem SFrame.cn' : cellVal M (m.next + 1) 4 true 4 = some (n : Int) := by
  rw [cellVal_eqB (h.blocks_lt (c := m.next + 1) (by bomega)), h.cn]

theorem SFrame.heapF : HeapHolds bh F a' :=
  (hB.heapHolds a').of_blocks (h.pushed.old bh (by rw [heapSet, setMem_next]; exact hB.lt))

theorem SFrame.heap : HeapHolds bh M a' :=
  (h.heapF hB).of_blocks (h.blocks_lt (c := bh) (by have := hB.lt; bomega))

omit hB in
/-- A parameter's block is not shared with the environment. -/
theorem SFrame.priv {c : BlockId} (h1 : m.next ≤ c) (h2 : c < m.next + 2) :
    ∀ blk, M.blocks c = some blk → blk.shared = false := by
  intro blk hb
  obtain ⟨blk', hb', hs, -⟩ := h.pushed.new c (by rw [heapSet, setMem_next]; exact h1)
    (by rw [heapSet, setMem_next]; exact h2)
  rw [h.blocks_lt h2, hb'] at hb; cases hb; exact hs

/-- **At a `return`**: the parameters die, and the memory left keeps
the caller's with the heap holding `a'`, but for constraints. -/
theorem SFrame.ret : KeepsP (heapSet m bh a') (M.freeAll (List.range' m.next 2)) ∧
    MemOK (M.freeAll (List.range' m.next 2)) := by
  have hk := KeepsP.callN (hB.heapSet_ok a').fresh h.pushed h.keeps
  rw [heapSet, setMem_next] at hk
  refine ⟨hk, ?_⟩
  obtain ⟨b₁, hb₁, hok₁⟩ := cellAt_of_cellVal (h.ci')
  obtain ⟨b₂, hb₂, hok₂⟩ := cellAt_of_cellVal (h.cn')
  exact h.ok.freeAll_two hb₁ hok₁.2.1 hb₂ hok₂.2.1 (by bomega)
end

/-- **The memory within a pass of `sift`'s loop body** (module
documentation): `c` and `t` in `M.next` and `M.next + 1`. -/
structure PFrame (m : Mem) (bh : BlockId) (a' : Arr) (i n : Nat) (F M P Q : Mem) : Prop where
  sf : SFrame m bh a' i n F M
  pushed : Pushed M P 2
  keeps : KeepsP P Q
  ok : MemOK Q
  cc : CellAt Q M.next 4 4
  ct : CellAt Q (M.next + 1) 8 4

section
variable {m : Mem} {bh : BlockId} {a' : Arr} {i n : Nat} {F M P Q : Mem} (hB : SBase m bh)

/-- The pass starts: `c` and `t` allocated. -/
theorem PFrame.start {P : Mem} (h : SFrame m bh a' i n F M) (hp : Pushed M P 2) (hok : MemOK P)
    (hc : CellAt P M.next 4 4) (ht : CellAt P (M.next + 1) 8 4) : PFrame m bh a' i n F M P P :=
  ⟨h, hp, KeepsP.refl hok.fresh, hok, hc, ht⟩

variable (h : PFrame m bh a' i n F M P Q)
include hB h

omit hB in
theorem PFrame.pnext : P.next = M.next + 2 := h.pushed.next

omit hB in
theorem PFrame.blocks_lt {c : BlockId} (hc : c < M.next) : Q.blocks c = M.blocks c := by
  rw [h.keeps.old (b := c) (by rw [h.pnext]; bomega), h.pushed.old c hc]

omit hB in
theorem PFrame.mnext : m.next + 2 ≤ M.next := h.sf.next_le

omit hB in
theorem PFrame.ci : cellVal Q m.next 4 true 4 = some (i : Int) := by
  rw [cellVal_eqB (h.blocks_lt (c := m.next) (by have := h.mnext; bomega)), h.sf.ci']

omit hB in
theorem PFrame.cn : cellVal Q (m.next + 1) 4 true 4 = some (n : Int) := by
  rw [cellVal_eqB (h.blocks_lt (c := m.next + 1) (by have := h.mnext; bomega)), h.sf.cn']

theorem PFrame.heap : HeapHolds bh Q a' :=
  (h.sf.heap hB).of_blocks (h.blocks_lt (c := bh) (by have := h.mnext; have := hB.lt; bomega))

omit hB in
theorem PFrame.priv {c : BlockId} (h1 : M.next ≤ c) (h2 : c < M.next + 2) :
    ∀ blk, Q.blocks c = some blk → blk.shared = false := by
  intro blk hb
  obtain ⟨blk', hb', hs, -⟩ := h.pushed.new c h1 h2
  rw [h.keeps.old (by rw [h.pnext]; exact h2), hb'] at hb; cases hb; exact hs

omit hB in
/-- **A write into `c` or `t`.** -/
theorem PFrame.setNew {b : BlockId} (hb : b = M.next ∨ b = M.next + 1) (off : Nat) (bs : List AByte)
    (hbs : AmbJoin Q (BytesAmb bs) := by amb_none) :
    PFrame m bh a' i n F M (setMem P b off bs) (setMem Q b off bs) where
  sf := h.sf
  pushed := h.pushed.setNew (by bomega) off bs
  keeps := h.keeps.setMem (by rw [h.pnext]; bomega) off bs
  ok := h.ok.setMem (h.priv (by bomega) (by bomega)) off bs hbs
  cc := cellAt_setMem h.cc
  ct := cellAt_setMem h.ct

omit hB in
/-- **A store into `c`.** -/
theorem PFrame.storeC (v : Int) :
    PFrame m bh a' i n F M (storeMem P M.next 4 v) (storeMem Q M.next 4 v) :=
  h.setNew (.inl rfl) _ _

omit hB in
/-- **Constraints recorded** by a condition. -/
theorem PFrame.observed {Q' : Mem} (ho : Observed Q Q') : PFrame m bh a' i n F M P Q' where
  sf := h.sf
  pushed := h.pushed
  keeps := h.keeps.of_observed ho
  ok := h.ok.observed ho
  cc := cellAt_eqB (by rw [ho.blocks]) h.cc
  ct := cellAt_eqB (by rw [ho.blocks]) h.ct

/-- **The heap's records replaced by `a''`**, all the way down. -/
theorem PFrame.heapSetW (a'' : Arr) :
    PFrame m bh a'' i n (heapSet F bh a'') (heapSet M bh a'') (heapSet P bh a'') (heapSet Q bh a'') := by
  have hbm := hB.lt
  have hmn := h.mnext
  have hfn := h.sf.fnext
  have hpn := h.pnext
  have hshM : ∀ {X : Mem} {a : Arr}, HeapHolds bh X a → ∀ blk, X.blocks bh = some blk → blk.shared = false := by
    intro X a hX blk hb
    obtain ⟨blk', hb', hok, -⟩ := hX; rw [hb'] at hb; cases hb; exact hok.shared
  have hn0 : m.next ≠ bh := by bomega
  have hn1 : m.next + 1 ≠ bh := by bomega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, by rw [heapSet, heapSet, setMem_next]; exact cellAt_setMem h.cc,
    by rw [heapSet, heapSet, setMem_next]; exact cellAt_setMem h.ct⟩
  · have := h.sf.pushed.setMem (by rw [heapSet, setMem_next]; exact hbm) 0 (heapBytes a'')
    rwa [← heapSet, ← heapSet, hB.heapSet_heapSet] at this
  · exact h.sf.keeps.setMem (by bomega) _ _
  · exact h.sf.ok.setMem (hshM (h.sf.heap hB)) _ _ (AmbJoin.noFrag heapBytes_noFrag)
  · rw [heapSet, cellVal_eqB (setMem_blocks_ne hn0), h.sf.ci]
  · rw [heapSet, cellVal_eqB (setMem_blocks_ne hn1), h.sf.cn]
  · exact h.pushed.setMem (by bomega) _ _
  · exact h.keeps.setMem (by bomega) _ _
  · exact h.ok.setMem (hshM (h.heap hB)) _ _ (AmbJoin.noFrag heapBytes_noFrag)

omit hB in
/-- **A store of `v` into `i`**, made all the way down. -/
theorem PFrame.storeI (v : Nat) (hv : v < 2 ^ 31) :
    PFrame m bh a' v n (storeMem F m.next 4 v) (storeMem M m.next 4 v) (storeMem P m.next 4 v)
      (storeMem Q m.next 4 v) := by
  have hmn := h.mnext
  have hfn := h.sf.fnext
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.sf.pushed.store (by rw [heapSet, setMem_next]; exact Nat.le_refl _) 4 _
  · exact h.sf.keeps.storeMem (by bomega) 4 _
  · exact h.sf.ok.storeMem (h.sf.priv (Nat.le_refl _) (by bomega)) 4 _
  · rw [cellVal_storeMem' (cellAt_of_cellVal h.sf.ci)]
    have e : (2 : Int) ^ (8 * 4 - 1) = 2147483648 := by decide
    rw [wrapInt_signed (by rw [e]; omega) (by rw [e]; omega) (by decide)]
  · rw [cellVal_storeMem_ne (by bomega), h.sf.cn]
  · exact h.pushed.storeMem (by bomega) 4 _
  · exact h.keeps.storeMem (by rw [h.pnext]; bomega) 4 _
  · refine h.ok.storeMem (fun blk hb => ?_) 4 _
    rw [h.blocks_lt (by bomega)] at hb
    exact h.sf.priv (Nat.le_refl _) (by bomega) blk hb
  · rw [storeMem_next]; exact cellAt_setMem h.cc
  · rw [storeMem_next]; exact cellAt_setMem h.ct

omit hB in
/-- **The end of the block**: `c` and `t` die. -/
theorem PFrame.close : SFrame m bh a' i n F (Q.freeAll (List.range' M.next 2)) where
  pushed := h.sf.pushed
  keeps := h.sf.keeps.trans (KeepsP.callN h.sf.ok.fresh h.pushed h.keeps)
  ok := by
    obtain ⟨b₁, hb₁, hok₁⟩ := h.cc
    obtain ⟨b₂, hb₂, hok₂⟩ := h.ct
    exact h.ok.freeAll_two hb₁ hok₁.2.1 hb₂ hok₂.2.1 (by bomega)
  ci := h.sf.ci
  cn := h.sf.cn

/-- **At a `return` in the body**: `c`, `t` and the parameters die. -/
theorem PFrame.ret :
    KeepsP (heapSet m bh a') ((Q.freeAll (List.range' M.next 2 ++ List.range' m.next 2))) ∧
      MemOK (Q.freeAll (List.range' M.next 2 ++ List.range' m.next 2)) := by
  rw [freeAll_append]; exact h.close.ret hB
end

end TrackerTheorems.Heapsort
