/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.FrameStore

/-!
# What a call changes, and the cells outside the frame

`ChangesOnly m M bs`: the memory `M` differs from `m` only in the blocks
`bs`, and in blocks numbered from `m.next` on (those allocated since). It
is what a function's specification says of the memory it returns
(nauty's `Spec.ChangesOnly`, the same definition).

* `ChangesOnly.refl`, `.trans` (over the union), `.mono` (a larger list).
* `ChangesOnly.setMem`: one more write into a block of the list.
* `ChangesOnly.keeps`, `.of_keeps`: a memory `KeepsH` (a return, which
  frees only the call's own blocks; `KeepsB.keepsH` from either frame
  mode's link).

A body's stores outside its frame move the frame's entry memory along
(`FrB.setMemS_lt`); the return gives `KeepsH` from that moved entry memory to
the returned one. So the specification's `ChangesOnly m M bs` is the
chain of the stores (`ChangesOnly.setMem`, from `refl`) closed by
`ChangesOnly.keeps`.

The cells outside the frame (nauty's `Spec` names, the same definitions):

* `LiveObj m b sz`: block `b` is a live object of at least `sz` bytes.
* `LiveAt m b sz al`: and it is placed at a multiple of `al`
  (`BlkAligned`: by its alignment or its revealed address).
* `CellsAt m b off w sg cs`: from byte `off`, the `w`-byte cells, signed
  `sg`, aligned `w`, hold the integers `cs`.
* `PtrAt m b off p`: the 8-byte pointer cell at `off` holds `p`.

Each is a fact of the block alone (`.of_blocks`), so it is kept by a write
to another block (`.setMem_ne`) and by `ChangesOnly` for a block not in
the list (`.changesOnly`). `LiveObj` and `LiveAt` are kept by any write
(`.setMem`); `CellsAt.setMem_disjoint` keeps cells a write of the same
block misses, and `CellsAt.set` is a write of one cell.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic

/-- **`M` differs from `m` only in the blocks `bs`** and in blocks
allocated since `m` (module documentation). -/
def ChangesOnly (m M : Mem) (bs : List BlockId) : Prop :=
  m.next ≤ M.next ∧ ∀ b, b < m.next → b ∉ bs → M.blocks b = m.blocks b

namespace ChangesOnly

variable {m m₁ m₂ m₃ M : Mem} {bs bs' : List BlockId}

theorem refl (m : Mem) (bs : List BlockId) : ChangesOnly m m bs := ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

theorem next_le (h : ChangesOnly m M bs) : m.next ≤ M.next := h.1

theorem blocks (h : ChangesOnly m M bs) {b : BlockId} (hb : b < m.next) (hn : b ∉ bs) :
    M.blocks b = m.blocks b :=
  h.2 b hb hn

theorem trans (h₁ : ChangesOnly m₁ m₂ bs) (h₂ : ChangesOnly m₂ m₃ bs') : ChangesOnly m₁ m₃ (bs ++ bs') := by
  refine ⟨Nat.le_trans h₁.1 h₂.1, fun b hb hn => ?_⟩
  simp only [List.mem_append, not_or] at hn
  rw [h₂.2 b (Nat.lt_of_lt_of_le hb h₁.1) hn.2, h₁.2 b hb hn.1]

theorem mono (h : ChangesOnly m M bs) (hs : ∀ b ∈ bs, b ∈ bs') : ChangesOnly m M bs' :=
  ⟨h.1, fun b hb hn => h.2 b hb fun hm => hn (hs b hm)⟩

/-- **One more write**, into a block of the list. -/
theorem setMem (h : ChangesOnly m M bs) {b : BlockId} (hb : b ∈ bs) (off : Nat) (v : List AByte) :
    ChangesOnly m (VerifiedCC.Logic.setMem M b off v) bs := by
  refine ⟨by simpa using h.1, fun b' hb' hn => ?_⟩
  have hne : b' ≠ b := fun e => hn (e ▸ hb)
  rw [setMem_blocks_ne hne, h.2 b' hb' hn]

theorem of_setMem {b : BlockId} (hb : b ∈ bs) (off : Nat) (v : List AByte) :
    ChangesOnly m (VerifiedCC.Logic.setMem m b off v) bs :=
  (refl m bs).setMem hb off v

/-- A memory the call `KeepsH` (its return) changes none of the caller's blocks. -/
theorem of_keeps (h : KeepsH m M) (bs : List BlockId) : ChangesOnly m M bs :=
  ⟨h.next_le, fun b hb _ => h.old b hb⟩

/-- **The changes, then a return.** -/
theorem keeps (h : ChangesOnly m₁ m₂ bs) (hk : KeepsH m₂ M) : ChangesOnly m₁ M bs := by
  refine ⟨Nat.le_trans h.1 hk.next_le, fun b hb hn => ?_⟩
  rw [hk.old b (Nat.lt_of_lt_of_le hb h.1), h.2 b hb hn]

end ChangesOnly

/-! ### Cells outside the frame -/

/-- Block `b` is a live object block of at least `sz` bytes. -/
def LiveObj (m : Mem) (b : BlockId) (sz : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ sz ≤ blk.size

/-- A live object of at least `sz` bytes placed at a multiple of `al`
(`BlkAligned`): room for `al`-byte cells. -/
def LiveAt (m : Mem) (b : BlockId) (sz al : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ sz ≤ blk.size ∧ BlkAligned blk al

/-- Cells of `w` bytes, signed `sg`, aligned `w`, from offset `off` of `b`, hold `cs`. -/
def CellsAt (m : Mem) (b : BlockId) (off w : Nat) (sg : Bool) (cs : List Int) : Prop :=
  LiveAt m b (off + w * cs.length) w ∧ ∀ i (h : i < cs.length), cellValAt m b (off + w * i) w sg w = some cs[i]

/-- A pointer cell. -/
def PtrAt (m : Mem) (b : BlockId) (off : Nat) (p : Ptr) : Prop := ptrCellAt m b off 8 = some p

section
variable {m M : Mem} {b b' : BlockId} {bs : List BlockId}

theorem LiveObj.of_blocks {sz : Nat} (h : LiveObj m b sz) (he : M.blocks b = m.blocks b) : LiveObj M b sz := by
  obtain ⟨blk, hb, hr⟩ := h; exact ⟨blk, he.trans hb, hr⟩

theorem LiveAt.of_blocks {sz al : Nat} (h : LiveAt m b sz al) (he : M.blocks b = m.blocks b) : LiveAt M b sz al := by
  obtain ⟨blk, hb, hr⟩ := h; exact ⟨blk, he.trans hb, hr⟩

theorem CellsAt.of_blocks {off w : Nat} {sg : Bool} {cs : List Int} (h : CellsAt m b off w sg cs)
    (he : M.blocks b = m.blocks b) : CellsAt M b off w sg cs :=
  ⟨h.1.of_blocks he, fun i hi => by rw [cellValAt_eqB he]; exact h.2 i hi⟩

theorem PtrAt.of_blocks {off : Nat} {p : Ptr} (h : PtrAt m b off p) (he : M.blocks b = m.blocks b) :
    PtrAt M b off p := by
  unfold PtrAt; rw [ptrCellAt_eqB he]; exact h

theorem LiveAt.liveObj {sz al : Nat} (h : LiveAt m b sz al) : LiveObj m b sz := by
  obtain ⟨blk, hb, h1, h2, h3, -⟩ := h; exact ⟨blk, hb, h1, h2, h3⟩

theorem LiveAt.mono {sz sz' al al' : Nat} (h : LiveAt m b sz al) (hs : sz' ≤ sz) (ha : al' ∣ al) :
    LiveAt m b sz' al' := by
  obtain ⟨blk, hb, h1, h2, h3, h4⟩ := h; exact ⟨blk, hb, h1, h2, Nat.le_trans hs h3, h4.mono ha⟩

/-! #### Kept by a write to another block, and by `ChangesOnly` -/

variable {off : Nat} {v : List AByte}

theorem LiveObj.setMem_ne {sz : Nat} (h : LiveObj m b' sz) (hne : b' ≠ b) :
    LiveObj (VerifiedCC.Logic.setMem m b off v) b' sz :=
  h.of_blocks (setMem_blocks_ne hne)

theorem LiveAt.setMem_ne {sz al : Nat} (h : LiveAt m b' sz al) (hne : b' ≠ b) :
    LiveAt (VerifiedCC.Logic.setMem m b off v) b' sz al :=
  h.of_blocks (setMem_blocks_ne hne)

theorem CellsAt.setMem_ne {o w : Nat} {sg : Bool} {cs : List Int} (h : CellsAt m b' o w sg cs) (hne : b' ≠ b) :
    CellsAt (VerifiedCC.Logic.setMem m b off v) b' o w sg cs :=
  h.of_blocks (setMem_blocks_ne hne)

theorem PtrAt.setMem_ne {o : Nat} {p : Ptr} (h : PtrAt m b' o p) (hne : b' ≠ b) :
    PtrAt (VerifiedCC.Logic.setMem m b off v) b' o p :=
  h.of_blocks (setMem_blocks_ne hne)

theorem LiveObj.changesOnly {sz : Nat} (hc : ChangesOnly m M bs) (h : LiveObj m b sz) (hb : b < m.next)
    (hn : b ∉ bs) : LiveObj M b sz :=
  h.of_blocks (hc.blocks hb hn)

theorem LiveAt.changesOnly {sz al : Nat} (hc : ChangesOnly m M bs) (h : LiveAt m b sz al) (hb : b < m.next)
    (hn : b ∉ bs) : LiveAt M b sz al :=
  h.of_blocks (hc.blocks hb hn)

theorem CellsAt.changesOnly {o w : Nat} {sg : Bool} {cs : List Int} (hc : ChangesOnly m M bs)
    (h : CellsAt m b o w sg cs) (hb : b < m.next) (hn : b ∉ bs) : CellsAt M b o w sg cs :=
  h.of_blocks (hc.blocks hb hn)

theorem PtrAt.changesOnly {o : Nat} {p : Ptr} (hc : ChangesOnly m M bs) (h : PtrAt m b o p) (hb : b < m.next)
    (hn : b ∉ bs) : PtrAt M b o p :=
  h.of_blocks (hc.blocks hb hn)

/-! #### Writes into the block itself -/

theorem setBytes_fields (blk : Block) (off : Nat) (v : List AByte) :
    (Mem.setBytes blk off v).alive = blk.alive ∧ (Mem.setBytes blk off v).isObject = blk.isObject ∧
      (Mem.setBytes blk off v).size = blk.size ∧ (BlkAligned (Mem.setBytes blk off v) = BlkAligned blk) :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- A live object stays one under any write. -/
theorem LiveObj.setMem {sz : Nat} (h : LiveObj m b' sz) : LiveObj (VerifiedCC.Logic.setMem m b off v) b' sz := by
  by_cases e : b' = b
  · subst e
    obtain ⟨blk, hb, h1, h2, h3⟩ := h
    obtain ⟨f1, f2, f3, -⟩ := setBytes_fields blk off v
    exact ⟨_, setMem_blocks_self hb, by rw [f1]; exact h1, by rw [f2]; exact h2, by rw [f3]; exact h3⟩
  · exact h.setMem_ne e

/-- So does a placed one. -/
theorem LiveAt.setMem {sz al : Nat} (h : LiveAt m b' sz al) : LiveAt (VerifiedCC.Logic.setMem m b off v) b' sz al := by
  by_cases e : b' = b
  · subst e
    obtain ⟨blk, hb, h1, h2, h3, h4⟩ := h
    obtain ⟨f1, f2, f3, f4⟩ := setBytes_fields blk off v
    exact ⟨_, setMem_blocks_self hb, by rw [f1]; exact h1, by rw [f2]; exact h2, by rw [f3]; exact h3,
      by rw [f4]; exact h4⟩
  · exact h.setMem_ne e

/-- **A write missing the cells keeps them**: it ends before them or
starts after them. -/
theorem CellsAt.setMem_disjoint {o w : Nat} {sg : Bool} {cs : List Int} (h : CellsAt m b o w sg cs)
    (hd : o + w * cs.length ≤ off ∨ off + v.length ≤ o) : CellsAt (VerifiedCC.Logic.setMem m b off v) b o w sg cs := by
  refine ⟨h.1.setMem, fun i hi => ?_⟩
  have hle : w * i + w ≤ w * cs.length := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hi
  rw [cellValAt_setMem_disjoint (by omega)]
  exact h.2 i hi

/-- **A write of one cell**: cell `i` holds `x` wrapped to `w` bytes. -/
theorem CellsAt.set {o w : Nat} {sg : Bool} {cs : List Int} (h : CellsAt m b o w sg cs) {i : Nat}
    (hi : i < cs.length) (x : Int) :
    CellsAt (VerifiedCC.Logic.setMem m b (o + w * i) ((bytesOfInt w x).map AByte.int)) b o w sg
      (cs.set i (wrapInt sg w x)) := by
  have hl : ((bytesOfInt w x).map AByte.int).length = w := by simp [bytesOfInt]
  refine ⟨by simpa using h.1.setMem, fun j hj => ?_⟩
  rw [List.length_set] at hj
  rw [List.getElem_set]
  split
  · subst j
    obtain ⟨blk, ints, hb, hok, -, -⟩ := cellValAt_some (h.2 i hi)
    exact cellValAt_setMem_self ⟨blk, hb, hok⟩ x
  · rename_i hne
    have hd : o + w * j + w ≤ o + w * i ∨ o + w * i + w ≤ o + w * j := by
      by_cases hlt : j < i
      · left; have := Nat.mul_le_mul_left w (show j + 1 ≤ i by omega); rw [Nat.mul_add, Nat.mul_one] at this; omega
      · right
        have := Nat.mul_le_mul_left w (show i + 1 ≤ j by omega); rw [Nat.mul_add, Nat.mul_one] at this; omega
    rw [cellValAt_setMem_disjoint (by rw [hl]; exact hd)]
    exact h.2 j hj

end

end VerifiedCC.Logic.VCG
