/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.Output
import VerifiedCCLogic.AssignLv
import TrackerTheorems.Logic.Keeps

/-!
# `heap` in memory

`static struct rec heap[5000]` is a block of 40000 bytes, aligned to 16
(`HeapOK`: live, writable, with no volatile bytes, not shared). Record
`j` is at byte `8 j`: its `key` (an `unsigned`, 4 bytes, little-endian)
at `8 j`, its `serial` at `8 j + 4` (`struct rec`, entry 10 of the
unit's composites: 8 bytes, no padding; C17 6.7.2.1p15). `recBytes r`
are the 8 bytes of the record `r`, `heapBytes a` the 40000 bytes of the
records `a 0, ..., a 4999`.

* `HeapHolds bh m a`: block `bh` of `m` is such a block, holding the
  records of `a` (its first 40000 bytes are `heapBytes a`).
* `heapSet m bh a`: `m` with the first 40000 bytes of `bh` replaced by
  `heapBytes a`, the memory a function that writes the heap leaves
  (`Keeps (heapSet m bh a) M`).

The facts the proofs use: what a read of a member and a whole read of
a record see (`HeapHolds.key`, `HeapHolds.serial`, `HeapHolds.recAt`); a
write of a record's 8 bytes (`heapSet_setMem`, `HeapHolds.setMem`), or of
its two members in turn (`setBytes_append`), replaces that record
(`updA`); and that a memory kept from `heapSet m bh a` holds `a`
(`HeapHolds.of_keeps`; but for constraints, `HeapHolds.of_keepsP`).
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic

/-! ### Bytes -/

/-- **The 8 bytes of the record `r`**: its key's 4 bytes, then its
serial's (little-endian, `bytesOfInt`). -/
def recBytes (r : Rec) : List AByte := ((bytesOfInt 4 r.1) ++ (bytesOfInt 4 r.2)).map .int

theorem recBytes_length (r : Rec) : (recBytes r).length = 8 := by simp [recBytes, bytesOfInt]

/-- **The 40000 bytes of the records `a 0, ..., a 4999`.** -/
def heapBytes (a : Arr) : List AByte := (List.range 40000).map fun k => (recBytes (a (k / 8))).getD (k % 8) .undef

theorem heapBytes_length (a : Arr) : (heapBytes a).length = 40000 := by simp [heapBytes]

/-- `a` with the record at `c` replaced by `r`. -/
def updA (a : Arr) (c : Nat) (r : Rec) : Arr := fun j => if j = c then r else a j

/-- **An exchange is two replacements.** -/
theorem swapA_eq_updA (a : Arr) {i c : Nat} (h : i ≠ c) : swapA a i c = updA (updA a i (a c)) c (a i) := by
  funext k
  simp only [swapA, updA]
  by_cases h1 : k = i
  · subst h1; simp [h]
  · by_cases h2 : k = c
    · subst h2; simp [h1]
    · simp [h1, h2]

theorem getD_heapBytes (a : Arr) {k : Nat} (hk : k < 40000) :
    (heapBytes a).getD k .undef = (recBytes (a (k / 8))).getD (k % 8) .undef := by
  simp [heapBytes, List.getD_eq_getElem?_getD, hk]

/-- **Record `j`'s bytes** in a block holding `heapBytes a`. -/
theorem getBytes_heap (blk : Block) (a : Arr) {j : Nat} (hj : j < 5000) :
    Mem.getBytes (Mem.setBytes blk 0 (heapBytes a)) (8 * j) 8 = recBytes (a j) := by
  apply List.ext_getElem (by simp [Mem.getBytes, recBytes_length])
  intro t h1 h2
  simp only [Mem.getBytes, List.length_map, List.length_range] at h1
  have hk : 8 * j + t < 40000 := by omega
  simp only [Mem.getBytes, Mem.setBytes, List.getElem_map, List.getElem_range, heapBytes_length, Nat.zero_le,
    true_and, Nat.zero_add, hk, ↓reduceIte, Nat.sub_zero, getD_heapBytes a hk]
  have e1 : (8 * j + t) / 8 = j := by omega
  have e2 : (8 * j + t) % 8 = t := by omega
  rw [e1, e2, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]
  rfl

/-- **A record's bytes written over the heap's** replace the record. -/
theorem setBytes_heap (blk : Block) (a : Arr) {c : Nat} (hc : c < 5000) (r : Rec) :
    Mem.setBytes (Mem.setBytes blk 0 (heapBytes a)) (8 * c) (recBytes r) =
      Mem.setBytes blk 0 (heapBytes (updA a c r)) := by
  simp only [Mem.setBytes, heapBytes_length, recBytes_length, Block.mk.injEq, and_true, true_and]
  funext k
  by_cases hk : k < 40000
  · simp only [Nat.zero_le, true_and, Nat.zero_add, hk, ↓reduceIte, Nat.sub_zero, getD_heapBytes _ hk, updA]
    by_cases hr : 8 * c ≤ k ∧ k < 8 * c + 8
    · have e1 : k / 8 = c := by omega
      have e2 : k % 8 = k - 8 * c := by omega
      simp only [hr, and_self, ↓reduceIte, e1, e2]
    · have e1 : k / 8 ≠ c := by omega
      simp only [hr, ↓reduceIte, e1]
  · have h1 : ¬ (8 * c ≤ k ∧ k < 8 * c + 8) := by omega
    simp [hk, h1]

/-- Writing the same range twice is writing it once, the second time. -/
theorem setBytes_setBytes_same (blk : Block) (off : Nat) {bs bs' : List AByte} (h : bs.length ≤ bs'.length) :
    Mem.setBytes (Mem.setBytes blk off bs) off bs' = Mem.setBytes blk off bs' := by
  simp only [Mem.setBytes, Block.mk.injEq, and_true, true_and]
  funext k
  by_cases h1 : off ≤ k ∧ k < off + bs'.length
  · simp [h1]
  · have h2 : ¬ (off ≤ k ∧ k < off + bs.length) := by omega
    simp [h1, h2]

/-- **Two adjacent writes are one write** of the bytes of both. -/
theorem setBytes_append (blk : Block) (off : Nat) (bs bs' : List AByte) :
    Mem.setBytes (Mem.setBytes blk off bs) (off + bs.length) bs' = Mem.setBytes blk off (bs ++ bs') := by
  simp only [Mem.setBytes, Block.mk.injEq, and_true, true_and, List.length_append]
  funext k
  by_cases h1 : off + bs.length ≤ k ∧ k < off + bs.length + bs'.length
  · have h2 : ¬ (off ≤ k ∧ k < off + bs.length) := by omega
    have h3 : off ≤ k ∧ k < off + (bs.length + bs'.length) := by omega
    simp only [h1, h2, h3, and_self, ↓reduceIte, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega)]
    congr 2; omega
  · by_cases h2 : off ≤ k ∧ k < off + bs.length
    · have h3 : off ≤ k ∧ k < off + (bs.length + bs'.length) := by omega
      simp only [h1, h2, h3, and_self, ↓reduceIte, List.getD_eq_getElem?_getD]
      rw [List.getElem?_append_left (by omega)]
    · have h3 : ¬ (off ≤ k ∧ k < off + (bs.length + bs'.length)) := by omega
      simp [h1, h2, h3]

/-- **Bytes written over part of record `c`** replace it by `r`, when
they are `r`'s bytes there and `r`'s other bytes are the record's. -/
theorem setBytes_heap_part (blk : Block) (a : Arr) {c : Nat} (hc : c < 5000) (r : Rec) {t : Nat} (bs : List AByte)
    (hl : t + bs.length ≤ 8) (hin : ∀ q, q < bs.length → (recBytes r).getD (t + q) .undef = bs.getD q .undef)
    (hout : ∀ p, p < 8 → ¬ (t ≤ p ∧ p < t + bs.length) →
      (recBytes r).getD p .undef = (recBytes (a c)).getD p .undef) :
    Mem.setBytes (Mem.setBytes blk 0 (heapBytes a)) (8 * c + t) bs = Mem.setBytes blk 0 (heapBytes (updA a c r)) := by
  simp only [Mem.setBytes, heapBytes_length, Block.mk.injEq, and_true, true_and]
  funext k
  by_cases hk : k < 40000
  · simp only [Nat.zero_le, true_and, Nat.zero_add, hk, ↓reduceIte, Nat.sub_zero, getD_heapBytes _ hk, updA]
    by_cases hr : 8 * c + t ≤ k ∧ k < 8 * c + t + bs.length
    · have e1 : k / 8 = c := by omega
      have e2 : k % 8 = t + (k - (8 * c + t)) := by omega
      simp only [hr, and_self, ↓reduceIte, e1, e2]
      exact (hin _ (by omega)).symm
    · by_cases e1 : k / 8 = c
      · simp only [hr, ↓reduceIte, e1]
        exact (hout (k % 8) (Nat.mod_lt _ (by decide)) (by omega)).symm
      · simp only [hr, ↓reduceIte, e1]
  · have h1 : ¬ (8 * c + t ≤ k ∧ k < 8 * c + t + bs.length) := by omega
    simp [hk, h1]

theorem recBytes_getD_key (r : Rec) {q : Nat} (hq : q < 4) :
    (recBytes r).getD q .undef = ((bytesOfInt 4 r.1).map VerifiedCC.Spike.AByte.int).getD q .undef := by
  simp only [recBytes, List.map_append, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by simp [bytesOfInt]; omega)]

theorem recBytes_getD_serial (r : Rec) {q : Nat} (hq : 4 ≤ q) :
    (recBytes r).getD q .undef = ((bytesOfInt 4 r.2).map VerifiedCC.Spike.AByte.int).getD (q - 4) .undef := by
  simp only [recBytes, List.map_append, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by simp [bytesOfInt]; omega)]
  simp [bytesOfInt]

/-! ### The block -/

/-- **A block like `heap`'s at startup**, whatever its bytes hold. -/
structure HeapOK (blk : Block) : Prop where
  alive : blk.alive = true
  kind : blk.kind = .object true
  size : blk.size = 40000
  align : blk.align = 16
  vol : blk.volatile = []
  shared : blk.shared = false

theorem HeapOK.setBytes {blk : Block} (h : HeapOK blk) (off : Nat) (bs : List AByte) :
    HeapOK (Mem.setBytes blk off bs) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6⟩

theorem HeapOK.isObject {blk : Block} (h : HeapOK blk) : blk.isObject = true := by
  simp [Block.isObject, h.kind]

/-- **Block `bh` of `m` is `heap`'s, holding the records `a`.** -/
def HeapHolds (bh : BlockId) (m : Mem) (a : Arr) : Prop :=
  ∃ blk, m.blocks bh = some blk ∧ HeapOK blk ∧ Mem.setBytes blk 0 (heapBytes a) = blk

/-- **`m` with the heap `bh` holding `a`.** -/
def heapSet (m : Mem) (bh : BlockId) (a : Arr) : Mem := setMem m bh 0 (heapBytes a)

section
variable {bh : BlockId} {m m' : Mem} {a : Arr}

theorem HeapHolds.of_blocks (h : HeapHolds bh m a) (e : m'.blocks bh = m.blocks bh) : HeapHolds bh m' a := by
  obtain ⟨blk, hb, hok, he⟩ := h; exact ⟨blk, e.trans hb, hok, he⟩

/-- The heap holding `a` is `heapSet` of itself. -/
theorem HeapHolds.heapSet_eq (h : HeapHolds bh m a) : heapSet m bh a = m := by
  obtain ⟨blk, hb, -, he⟩ := h
  unfold heapSet setMem
  simp only [hb, he]
  cases m
  simp only [Mem.update, Mem.mk.injEq, and_true]
  funext b'
  by_cases e : b' = bh
  · subst e; simp_all
  · simp [e]

/-- **`heapSet` holds what it writes**, in a block of `heap`'s shape. -/
theorem heapHolds_heapSet {blk : Block} (hb : m.blocks bh = some blk) (hok : HeapOK blk) :
    HeapHolds bh (heapSet m bh a) a :=
  ⟨_, setMem_blocks_self hb, hok.setBytes _ _, setBytes_setBytes_same _ _ (Nat.le_refl _)⟩

/-- **A record's bytes written over the heap** replace the record. -/
theorem heapSet_setMem (h : HeapHolds bh m a) {c : Nat} (hc : c < 5000) (r : Rec) :
    setMem m bh (8 * c) (recBytes r) = heapSet m bh (updA a c r) := by
  obtain ⟨blk, hb, -, he⟩ := h
  unfold heapSet setMem
  have := setBytes_heap blk a hc r
  rw [he] at this
  simp only [hb, this]

theorem HeapHolds.setMem (h : HeapHolds bh m a) {c : Nat} (hc : c < 5000) (r : Rec) :
    HeapHolds bh (VerifiedCC.Logic.setMem m bh (8 * c) (recBytes r)) (updA a c r) := by
  rw [heapSet_setMem h hc r]
  obtain ⟨blk, hb, hok, -⟩ := h
  exact heapHolds_heapSet hb hok

/-- **A store of `v` into the key of record `c`** (its 4 bytes at
`8 c`, as `heap[c].key = v` writes them) replaces the record by `(v,
serial)`. -/
theorem heapSet_setKey (h : HeapHolds bh m a) {c : Nat} (hc : c < 5000) (v : Nat) :
    VerifiedCC.Logic.setMem m bh (8 * c) ((bytesOfInt 4 (v : Int)).map VerifiedCC.Spike.AByte.int) =
      heapSet m bh (updA a c (v, (a c).2)) := by
  obtain ⟨blk, hb, -, he⟩ := h
  unfold heapSet VerifiedCC.Logic.setMem
  have := setBytes_heap_part blk a hc (v, (a c).2) (t := 0) ((bytesOfInt 4 (v : Int)).map VerifiedCC.Spike.AByte.int)
    (by simp [bytesOfInt])
    (fun q hq => by rw [Nat.zero_add, recBytes_getD_key _ (by simpa [bytesOfInt] using hq)])
    (fun p _ hp => by
      have h4 : 4 ≤ p := by simp [bytesOfInt] at hp; omega
      rw [recBytes_getD_serial _ h4, recBytes_getD_serial _ h4])
  rw [Nat.add_zero, he] at this
  simp only [hb, this]

/-- **A store of `v` into the serial of record `c`** (its 4 bytes at
`8 c + 4`, as `heap[c].serial = v` writes them) replaces the record by
`(key, v)`. -/
theorem heapSet_setSerial (h : HeapHolds bh m a) {c : Nat} (hc : c < 5000) (v : Nat) :
    VerifiedCC.Logic.setMem m bh (8 * c + 4) ((bytesOfInt 4 (v : Int)).map VerifiedCC.Spike.AByte.int) =
      heapSet m bh (updA a c ((a c).1, v)) := by
  obtain ⟨blk, hb, -, he⟩ := h
  unfold heapSet VerifiedCC.Logic.setMem
  have := setBytes_heap_part blk a hc ((a c).1, v) (t := 4) ((bytesOfInt 4 (v : Int)).map VerifiedCC.Spike.AByte.int)
    (by simp [bytesOfInt])
    (fun q hq => by
      rw [recBytes_getD_serial _ (by omega)]
      simp only [Nat.add_sub_cancel_left])
    (fun p hp8 hp => by
      have h4 : p < 4 := by simp [bytesOfInt] at hp; omega
      rw [recBytes_getD_key _ h4, recBytes_getD_key _ h4])
  rw [he] at this
  simp only [hb, this]

theorem HeapHolds.setKey (h : HeapHolds bh m a) {c : Nat} (hc : c < 5000) (v : Nat) :
    HeapHolds bh (VerifiedCC.Logic.setMem m bh (8 * c) ((bytesOfInt 4 (v : Int)).map VerifiedCC.Spike.AByte.int))
      (updA a c (v, (a c).2)) := by
  rw [heapSet_setKey h hc v]
  obtain ⟨blk, hb, hok, -⟩ := h
  exact heapHolds_heapSet hb hok

theorem HeapHolds.setSerial (h : HeapHolds bh m a) {c : Nat} (hc : c < 5000) (v : Nat) :
    HeapHolds bh (VerifiedCC.Logic.setMem m bh (8 * c + 4) ((bytesOfInt 4 (v : Int)).map VerifiedCC.Spike.AByte.int))
      (updA a c ((a c).1, v)) := by
  rw [heapSet_setSerial h hc v]
  obtain ⟨blk, hb, hok, -⟩ := h
  exact heapHolds_heapSet hb hok

/-- **Record `j`'s 8 bytes**, as a whole read of it sees them. -/
theorem HeapHolds.recAt (h : HeapHolds bh m a) {j : Nat} (hj : j < 5000) :
    ∃ blk, m.blocks bh = some blk ∧ HeapOK blk ∧ Mem.getBytes blk (8 * j) 8 = recBytes (a j) := by
  obtain ⟨blk, hb, hok, he⟩ := h
  exact ⟨blk, hb, hok, by rw [← he, getBytes_heap blk a hj]⟩

theorem getBytes_take (blk : Block) (off n k : Nat) (h : k ≤ n) :
    Mem.getBytes blk off k = (Mem.getBytes blk off n).take k := by
  apply List.ext_getElem (by simp [Mem.getBytes]; omega)
  intro t h1 h2
  simp [Mem.getBytes]

theorem getBytes_drop (blk : Block) (off n k : Nat) :
    Mem.getBytes blk (off + k) n = (Mem.getBytes blk off (k + n)).drop k := by
  apply List.ext_getElem (by simp [Mem.getBytes])
  intro t h1 h2
  simp [Mem.getBytes, Nat.add_assoc]

theorem readOK_heap {blk : Block} (hok : HeapOK blk) {j : Nat} (hj : j < 5000) (t : Nat) (ht : t = 0 ∨ t = 4) :
    ReadOK blk (8 * j + t) 4 4 :=
  ⟨by decide, hok.alive, hok.isObject, by rw [hok.size]; omega, by rw [hok.align]; decide,
    ⟨2 * j + t / 4, by omega⟩, by decide, hok.vol⟩

/-- **A member of record `j` is a writable slot** of 4 bytes at
alignment 4 (`t = 0`, the key; `t = 4`, the serial). -/
theorem HeapHolds.slot (h : HeapHolds bh m a) {j : Nat} (hj : j < 5000) (t : Nat) (ht : t = 0 ∨ t = 4) :
    SlotAt m bh (8 * j + t) 4 4 := by
  obtain ⟨blk, hb, hok, -⟩ := h
  exact ⟨blk, hb, readOK_heap hok hj t ht, by simp [Block.isWritable, hok.kind]⟩

/-- **Arrays that agree below 5000** have the same heap bytes. -/
theorem heapBytes_congr {a a' : Arr} (h : ∀ k, k < 5000 → a k = a' k) : heapBytes a = heapBytes a' := by
  unfold heapBytes
  apply List.map_congr_left
  intro k hk
  rw [h (k / 8) (by simp at hk; omega)]

theorem HeapHolds.congr {a a' : Arr} (hh : HeapHolds bh m a) (h : ∀ k, k < 5000 → a k = a' k) : HeapHolds bh m a' := by
  obtain ⟨blk, hb, hok, he⟩ := hh
  exact ⟨blk, hb, hok, by rw [← heapBytes_congr h]; exact he⟩

/-- **The key of record `j`**, read as an `unsigned`. -/
theorem HeapHolds.key (h : HeapHolds bh m a) {j : Nat} (hj : j < 5000) (hk : (a j).1 < 2 ^ 32) :
    cellValAt m bh (8 * j) 4 false 4 = some ((a j).1 : Int) := by
  obtain ⟨blk, hb, hok, hg⟩ := h.recAt hj
  have hr := readOK_heap hok hj 0 (.inl rfl)
  rw [Nat.add_zero] at hr
  have h4 : Mem.getBytes blk (8 * j) 4 = (bytesOfInt 4 (a j).1).map .int := by
    rw [getBytes_take blk _ 8 4 (by decide), hg]; simp [recBytes, bytesOfInt]
  simp only [cellValAt, hb, hr, ↓reduceIte, h4, intsOf_map, Option.map_some, intOfBytes_bytesOfInt]
  simp only [wrapInt, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
  congr 1; omega

/-- **The serial of record `j`**, read as an `unsigned`. -/
theorem HeapHolds.serial (h : HeapHolds bh m a) {j : Nat} (hj : j < 5000) (hs : (a j).2 < 2 ^ 32) :
    cellValAt m bh (8 * j + 4) 4 false 4 = some ((a j).2 : Int) := by
  obtain ⟨blk, hb, hok, hg⟩ := h.recAt hj
  have hr := readOK_heap hok hj 4 (.inr rfl)
  have h4 : Mem.getBytes blk (8 * j + 4) 4 = (bytesOfInt 4 (a j).2).map .int := by
    rw [getBytes_drop blk _ 4 4, hg]; simp [recBytes, bytesOfInt]
  simp only [cellValAt, hb, hr, ↓reduceIte, h4, intsOf_map, Option.map_some, intOfBytes_bytesOfInt]
  simp only [wrapInt, Bool.false_eq_true, ↓reduceIte, BitVec.toNat_ofInt]
  congr 1; omega

/-- **A memory kept from `heapSet m bh a`**, for `bh` a block of `m`
of `heap`'s shape, holds `a`. -/
theorem HeapHolds.of_keeps {blk : Block} (hb : m.blocks bh = some blk) (hok : HeapOK blk) (hlt : bh < m.next)
    (hk : Keeps (heapSet m bh a) m') : HeapHolds bh m' a :=
  (heapHolds_heapSet hb hok).of_blocks (hk.old bh (by rw [heapSet, setMem_next]; exact hlt))

/-- **A memory kept but for its constraints from `heapSet m bh a`**
(`KeepsP`) holds `a`. -/
theorem HeapHolds.of_keepsP {blk : Block} (hb : m.blocks bh = some blk) (hok : HeapOK blk) (hlt : bh < m.next)
    (hk : KeepsP (heapSet m bh a) m') : HeapHolds bh m' a :=
  (heapHolds_heapSet hb hok).of_blocks (hk.old (by rw [heapSet, setMem_next]; exact hlt))

end

end TrackerTheorems.Heapsort
