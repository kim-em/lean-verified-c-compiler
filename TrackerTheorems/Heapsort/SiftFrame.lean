/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.SiftFacts
import TrackerTheorems.Logic.KeepsPFrame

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
blocks, of `heap`'s shape. -/
structure SBase (m : Mem) (bh : BlockId) : Prop where
  ok : MemOK m
  blk : ∃ blk, m.blocks bh = some blk ∧ HeapOK blk
  lt : bh < m.next

section
variable {m : Mem} {bh : BlockId} (hB : SBase m bh)
include hB

theorem SBase.heapHolds (a : Arr) : HeapHolds bh (heapSet m bh a) a := by
  obtain ⟨blk, hb, hok⟩ := hB.blk; exact heapHolds_heapSet hb hok

theorem SBase.heapSet_ok (a : Arr) : MemOK (heapSet m bh a) := by
  obtain ⟨blk, hb, hok⟩ := hB.blk
  exact hB.ok.setMem (fun blk' h => by rw [hb] at h; cases h; exact hok.shared) _ _

theorem SBase.heapSet_upd (a : Arr) {c : Nat} (hc : c < 5000) (r : Rec) :
    setMem (heapSet m bh a) bh (8 * c) (recBytes r) = heapSet m bh (updA a c r) := by
  rw [heapSet_setMem (hB.heapHolds a) hc r, heapSet, heapSet, heapSet]
  obtain ⟨blk, hb, -⟩ := hB.blk
  unfold setMem
  simp only [hb, setMem_blocks_self hb]
  simp only [Mem.update, setBytes_setBytes_same _ _ (Nat.le_refl _)]
  congr 1
  funext b'
  by_cases e : b' = bh <;> simp [e, setBytes_setBytes_same _ _ (Nat.le_refl _)]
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

theorem SFrame.fnext : F.next = m.next + 2 := by rw [h.pushed.next, heapSet, setMem_next]

theorem SFrame.next_le : m.next + 2 ≤ M.next := by rw [← h.fnext hB]; exact h.keeps.next_le

theorem SFrame.blocks_lt {c : BlockId} (hc : c < m.next + 2) : M.blocks c = F.blocks c :=
  h.keeps.old (by rw [h.fnext hB]; exact hc)

theorem SFrame.ci' : cellVal M m.next 4 true 4 = some (i : Int) := by
  rw [cellVal_eqB (h.blocks_lt hB (by omega)), h.ci]

theorem SFrame.cn' : cellVal M (m.next + 1) 4 true 4 = some (n : Int) := by
  rw [cellVal_eqB (h.blocks_lt hB (by omega)), h.cn]

theorem SFrame.heapF : HeapHolds bh F a' :=
  (hB.heapHolds a').of_blocks (h.pushed.old bh (by rw [heapSet, setMem_next]; exact hB.lt))

theorem SFrame.heap : HeapHolds bh M a' :=
  (h.heapF hB).of_blocks (h.blocks_lt hB (by have := hB.lt; omega))

/-- A parameter's block is not shared with the environment. -/
theorem SFrame.priv {c : BlockId} (h1 : m.next ≤ c) (h2 : c < m.next + 2) :
    ∀ blk, M.blocks c = some blk → blk.shared = false := by
  intro blk hb
  obtain ⟨blk', hb', hs, -⟩ := h.pushed.new c (by rw [heapSet, setMem_next]; exact h1)
    (by rw [heapSet, setMem_next]; exact h2)
  rw [h.blocks_lt hB h2, hb'] at hb; cases hb; exact hs

/-- **At a `return`**: the parameters die, and the memory left keeps
the caller's with the heap holding `a'`, but for constraints. -/
theorem SFrame.ret : KeepsP (heapSet m bh a') (M.freeAll (List.range' m.next 2)) ∧
    MemOK (M.freeAll (List.range' m.next 2)) := by
  have hk := KeepsP.callN (hB.heapSet_ok a').fresh h.pushed h.keeps
  rw [heapSet, setMem_next] at hk
  refine ⟨hk, ?_⟩
  obtain ⟨b₁, hb₁, hok₁⟩ := cellAt_of_cellVal (h.ci' hB)
  obtain ⟨b₂, hb₂, hok₂⟩ := cellAt_of_cellVal (h.cn' hB)
  exact h.ok.freeAll_two hb₁ hok₁.2.1 hb₂ hok₂.2.1 (by omega)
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

include hB in
/-- The pass starts: `c` and `t` allocated. -/
theorem PFrame.start {P : Mem} (h : SFrame m bh a' i n F M) (hp : Pushed M P 2) (hok : MemOK P)
    (hc : CellAt P M.next 4 4) (ht : CellAt P (M.next + 1) 8 4) : PFrame m bh a' i n F M P P :=
  ⟨h, hp, KeepsP.refl hok.fresh, hok, hc, ht⟩

variable (h : PFrame m bh a' i n F M P Q)
include hB h

theorem PFrame.pnext : P.next = M.next + 2 := h.pushed.next

theorem PFrame.blocks_lt {c : BlockId} (hc : c < M.next) : Q.blocks c = M.blocks c := by
  rw [h.keeps.old (by rw [h.pnext hB]; omega), h.pushed.old c hc]

theorem PFrame.mnext : m.next + 2 ≤ M.next := h.sf.next_le hB

theorem PFrame.ci : cellVal Q m.next 4 true 4 = some (i : Int) := by
  rw [cellVal_eqB (h.blocks_lt hB (by have := h.mnext hB; omega)), h.sf.ci' hB]

theorem PFrame.cn : cellVal Q (m.next + 1) 4 true 4 = some (n : Int) := by
  rw [cellVal_eqB (h.blocks_lt hB (by have := h.mnext hB; omega)), h.sf.cn' hB]

theorem PFrame.heap : HeapHolds bh Q a' :=
  (h.sf.heap hB).of_blocks (h.blocks_lt hB (by have := h.mnext hB; have := hB.lt; omega))

theorem PFrame.priv {c : BlockId} (h1 : M.next ≤ c) (h2 : c < M.next + 2) :
    ∀ blk, Q.blocks c = some blk → blk.shared = false := by
  intro blk hb
  obtain ⟨blk', hb', hs, -⟩ := h.pushed.new c h1 h2
  rw [h.keeps.old (by rw [h.pnext hB]; exact h2), hb'] at hb; cases hb; exact hs

/-- **A write into `c` or `t`.** -/
theorem PFrame.setNew {b : BlockId} (hb : b = M.next ∨ b = M.next + 1) (off : Nat) (bs : List AByte) :
    PFrame m bh a' i n F M (setMem P b off bs) (setMem Q b off bs) where
  sf := h.sf
  pushed := h.pushed.setNew (by omega) off bs
  keeps := h.keeps.setMem (by rw [h.pnext hB]; omega) off bs
  ok := h.ok.setMem (h.priv hB (by omega) (by omega)) off bs
  cc := cellAt_setMem h.cc
  ct := cellAt_setMem h.ct

/-- **A store into `c`.** -/
theorem PFrame.storeC (v : Int) :
    PFrame m bh a' i n F M (storeMem P M.next 4 v) (storeMem Q M.next 4 v) :=
  h.setNew hB (.inl rfl) _ _

omit hB in
/-- **Constraints recorded** by a condition. -/
theorem PFrame.observed {Q' : Mem} (ho : Observed Q Q') : PFrame m bh a' i n F M P Q' where
  sf := h.sf
  pushed := h.pushed
  keeps := h.keeps.of_observed ho
  ok := h.ok.observed ho
  cc := cellAt_eqB (by rw [ho.blocks]) h.cc
  ct := cellAt_eqB (by rw [ho.blocks]) h.ct

/-- **A write of record `c` of the heap**, made all the way down. -/
theorem PFrame.heapW {c : Nat} (hc : c < 5000) (r : Rec) :
    PFrame m bh (updA a' c r) i n (setMem F bh (8 * c) (recBytes r)) (setMem M bh (8 * c) (recBytes r))
      (setMem P bh (8 * c) (recBytes r)) (setMem Q bh (8 * c) (recBytes r)) := by
  have hbm := hB.lt
  have hmn := h.mnext hB
  have hshM : ∀ {X : Mem} {a : Arr}, HeapHolds bh X a → ∀ blk, X.blocks bh = some blk → blk.shared = false := by
    intro X a hX blk hb
    obtain ⟨blk', hb', hok, -⟩ := hX; rw [hb'] at hb; cases hb; exact hok.shared
  have hne : ∀ x, m.next ≤ x → x ≠ bh := fun x hx => by omega
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, cellAt_setMem h.cc, cellAt_setMem h.ct⟩
  · have := h.sf.pushed.setMem (by rw [heapSet, setMem_next]; exact hbm) (8 * c) (recBytes r)
    rwa [hB.heapSet_upd a' hc r] at this
  · exact h.sf.keeps.setMem (by rw [h.sf.fnext hB]; omega) _ _
  · exact h.sf.ok.setMem (hshM (h.sf.heap hB)) _ _
  · rw [cellVal_eqB (setMem_blocks_ne (hne _ (Nat.le_refl _))), h.sf.ci]
  · rw [cellVal_eqB (setMem_blocks_ne (hne _ (by omega))), h.sf.cn]
  · exact h.pushed.setMem (by omega) _ _
  · exact h.keeps.setMem (by rw [h.pnext hB]; omega) _ _
  · exact h.ok.setMem (hshM (h.heap hB)) _ _

/-- **A store of `v` into `i`**, made all the way down. -/
theorem PFrame.storeI (v : Nat) (hv : v < 2 ^ 31) :
    PFrame m bh a' v n (storeMem F m.next 4 v) (storeMem M m.next 4 v) (storeMem P m.next 4 v)
      (storeMem Q m.next 4 v) := by
  have hmn := h.mnext hB
  have hfn := h.sf.fnext hB
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · exact h.sf.pushed.store (by rw [heapSet, setMem_next]) 4 _
  · exact h.sf.keeps.storeMem (by omega) 4 _
  · exact h.sf.ok.storeMem (h.sf.priv hB (Nat.le_refl _) (by omega)) 4 _
  · rw [cellVal_storeMem' (cellAt_of_cellVal h.sf.ci)]
    simp only [wrapInt, ↓reduceIte]
    congr 1; omega
  · rw [cellVal_storeMem_ne (by omega), h.sf.cn]
  · exact h.pushed.storeMem (by omega) 4 _
  · exact h.keeps.storeMem (by rw [h.pnext hB]; omega) 4 _
  · refine h.ok.storeMem (fun blk hb => ?_) 4 _
    rw [h.blocks_lt hB (by omega)] at hb
    exact h.sf.priv hB (Nat.le_refl _) (by omega) blk hb
  · exact cellAt_setMem h.cc
  · exact cellAt_setMem h.ct

/-- **The end of the block**: `c` and `t` die. -/
theorem PFrame.close : SFrame m bh a' i n F (Q.freeAll (List.range' M.next 2)) where
  pushed := h.sf.pushed
  keeps := h.sf.keeps.trans (KeepsP.callN h.sf.ok.fresh h.pushed h.keeps)
  ok := by
    obtain ⟨b₁, hb₁, hok₁⟩ := h.cc
    obtain ⟨b₂, hb₂, hok₂⟩ := h.ct
    exact h.ok.freeAll_two hb₁ hok₁.2.1 hb₂ hok₂.2.1 (by omega)
  ci := h.sf.ci
  cn := h.sf.cn

/-- **At a `return` in the body**: `c`, `t` and the parameters die. -/
theorem PFrame.ret :
    KeepsP (heapSet m bh a') ((Q.freeAll (List.range' M.next 2 ++ List.range' m.next 2))) ∧
      MemOK (Q.freeAll (List.range' M.next 2 ++ List.range' m.next 2)) := by
  rw [freeAll_append]; exact (h.close hB).ret hB
end

end TrackerTheorems.Heapsort
