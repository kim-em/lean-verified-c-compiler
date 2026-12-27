/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Cells
import VerifiedCCSpec.C.Varargs

/-!
# Pointer objects

A store of a pointer `p` writes its eight fragments (`ptrFrags p`,
`encode_ptr`), which read back whole as `p` (`wholePtr_ptrFrags`): the
read of a pointer object is `ptrCellAt` (`VerifiedCCLogic/Cells.lean`).

* `setMem m b off bs`: the memory with the bytes `bs` written at offset
  `off` of block `b`, every other field kept. An integer store
  (`storeMem`) is its case of integer bytes at offset 0
  (`storeMem_eq_setMem`), a pointer store (`storePtrMem`) its case of
  `ptrFrags`. It changes no other block (`setMem_blocks_ne`), nor a
  block's size, alignment, liveness, kind or declared type (so its
  volatile bits; the bytes written are written, volatile or not: the
  slot hypotheses keep C's accesses off volatile bits: `SameMeta`,
  `sameMeta_setMem`), so a read's checks are as before (`cellAt_setMem`,
  `ReadAt.of_sameMeta`, `SlotAt.of_sameMeta`); a read of another block
  sees what it saw (`shapeOf_setMem_ne`). Revealing addresses keeps the
  same (`sameMeta_revealMore`; `SameMeta` keeps any address a block has,
  which `BlkAligned` may read).
* `SlotAt m b off n al`: block `b` is a live, writable object holding
  `n` bytes at offset `off`, read and written at alignment `al`
  (`ReadOK`), whatever they hold; a variable's cell (`CellAt`) is its
  case at offset 0 (`slotAt_of_cellAt`).
* `ReadAt m b off n al`: as `SlotAt`, the block perhaps read-only
  (a `const` object).
* A pointer store into a slot has one outcome, `storePtrMem`
  (`store_ptrCell`, `store_ptrCell_inv`), as has an initialisation of a
  readable slot (`initialise_ptrCell`, `initialise_ptrCell_inv`), and of
  an integer cell (`initialise_cellAt`, `initialise_cellAt_inv`); the
  slot then reads the pointer (`ptrCellAt_storePtrMem`), the cell the
  integer's wrap (`cellValAt_storeMem`).
* A pointer object's read (`ptrCellAt`) has one outcome, its pointer,
  leaving the memory as it is (`load_ptrCellAt`, `load_ptrCellAt_inv`),
  in any memory whose block reads alike (`ptrCellAt_congr`), and in one
  with addresses revealed (`ptrCellAt_revealMore`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C

/-! ### Writing bytes into a block -/

/-- **The memory with the bytes `bs` written** at offset `off` of block
`b`, if the block exists (module documentation). -/
def setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) : Mem :=
  match m.blocks b with
  | some blk => m.update b (Mem.setBytes blk off bs)
  | none => m

/-- An integer store is a byte write. -/
theorem storeMem_eq_setMem (m : Mem) (b : BlockId) (n : Nat) (v : Int) :
    storeMem m b n v = setMem m b 0 ((bytesOfInt n v).map VerifiedCC.C.AByte.int) := rfl

section
variable {m : Mem} {b : BlockId} {off : Nat} {bs : List AByte}

theorem setMem_blocks_ne {b' : BlockId} (hne : b' ≠ b) : (setMem m b off bs).blocks b' = m.blocks b' := by
  unfold setMem; split <;> simp [Mem.update, hne]

theorem setMem_blocks_self {blk : Block} (hb : m.blocks b = some blk) :
    (setMem m b off bs).blocks b = some (Mem.setBytes blk off bs) := by
  simp [setMem, hb, Mem.update]

@[simp] theorem setMem_choiceOf (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) (i : Nat) :
    (setMem m b off bs).choiceOf i = m.choiceOf i := by
  unfold setMem; split <;> rfl

theorem setMem_blocks (b' : BlockId) :
    (setMem m b off bs).blocks b' =
      if b' = b then (m.blocks b).map (Mem.setBytes · off bs) else m.blocks b' := by
  by_cases e : b' = b
  · subst e
    cases hb : m.blocks b' with
    | none => simp [setMem, hb]
    | some blk => simp [setMem_blocks_self hb]
  · simp [e, setMem_blocks_ne e]

/-- A byte write changes only the blocks' contents. -/
theorem setMem_eq : setMem m b off bs = { m with blocks := (setMem m b off bs).blocks } := by
  unfold setMem; split <;> rfl

@[simp] theorem setMem_next : (setMem m b off bs).next = m.next := by unfold setMem; split <;> rfl
@[simp] theorem setMem_clock : (setMem m b off bs).clock = m.clock := by unfold setMem; split <;> rfl
@[simp] theorem setMem_constraints : (setMem m b off bs).constraints = m.constraints := by
  unfold setMem; split <;> rfl
@[simp] theorem setMem_extCalls : (setMem m b off bs).extCalls = m.extCalls := by unfold setMem; split <;> rfl

theorem setMem_none {b' : BlockId} (hb : m.blocks b' = none) : (setMem m b off bs).blocks b' = none := by
  rw [setMem_blocks]; split
  · subst b'; simp [hb]
  · exact hb

/-- A byte write keeps every block's fields other than its contents. -/
theorem setMem_shape {b' : BlockId} {blk' : Block} (h : (setMem m b off bs).blocks b' = some blk') :
    ∃ blk, m.blocks b' = some blk ∧ blk' = Mem.setBytes blk off bs ∨
      m.blocks b' = some blk ∧ blk' = blk := by
  rw [setMem_blocks] at h
  split at h
  · subst b'
    cases hb : m.blocks b with
    | none => simp [hb] at h
    | some blk => simp [hb] at h; exact ⟨blk, .inl ⟨rfl, h.symm⟩⟩
  · exact ⟨blk', .inr ⟨h, rfl⟩⟩

theorem shapeOf_setMem_ne {b' : BlockId} (hne : b' ≠ b) : shapeOf (setMem m b off bs) b' = shapeOf m b' :=
  shapeOf_of_blocks (setMem_blocks_ne hne)

theorem cellVal_setMem_ne {b' : BlockId} (hne : b' ≠ b) (n : Nat) (s : Bool) (al : Nat) :
    cellVal (setMem m b off bs) b' n s al = cellVal m b' n s al := by
  simp only [cellVal, setMem_blocks_ne hne]

theorem cellValAt_setMem_ne {b' : BlockId} (hne : b' ≠ b) (off' n : Nat) (s : Bool) (al : Nat) :
    cellValAt (setMem m b off bs) b' off' n s al = cellValAt m b' off' n s al := by
  simp only [cellValAt, setMem_blocks_ne hne]

theorem ptrCellAt_setMem_ne {b' : BlockId} (hne : b' ≠ b) (off' al : Nat) :
    ptrCellAt (setMem m b off bs) b' off' al = ptrCellAt m b' off' al := by
  simp only [ptrCellAt, setMem_blocks_ne hne]

/-- A cell of any block keeps its checks after a byte write. -/
theorem cellAt_setMem {b' : BlockId} {n al : Nat} (h : CellAt m b' n al) : CellAt (setMem m b off bs) b' n al := by
  obtain ⟨blk, hb, hok⟩ := h
  by_cases e : b' = b
  · subst e
    exact ⟨_, setMem_blocks_self hb, by simpa [CellOK, BlkAligned, Mem.setBytes, blockConstFree, blockVolFree] using hok⟩
  · exact ⟨blk, by rw [setMem_blocks_ne e, hb], hok⟩

/-- The block, its bytes `bs` written back over what a write left
(`Red.defer`'s revert). -/
theorem setMem_revert {blk : Block} (hb : m.blocks b = some blk) {n : Nat} (hl : bs.length = n) :
    (setMem m b off bs).update b (Mem.setBytes (Mem.setBytes blk off bs) off (Mem.getBytes blk off n)) = m := by
  have hblk : Mem.setBytes (Mem.setBytes blk off bs) off (Mem.getBytes blk off n) = blk := by
    cases blk
    simp only [Mem.setBytes, Block.mk.injEq, and_true, true_and]
    funext j
    simp only [Mem.getBytes, List.length_map, List.length_range]
    split
    · rename_i hj
      have hj2 : j - off < n := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hj2]
      congr 1; omega
    · split
      · omega
      · rfl
  simp only [setMem, hb, Mem.update, hblk]
  cases m
  simp only [Mem.mk.injEq, and_true]
  funext b'
  split
  · subst b'; exact hb.symm
  · rfl
end

theorem getBytes_setBytes_at (blk : Block) (off : Nat) (bs : List AByte) :
    Mem.getBytes (Mem.setBytes blk off bs) off bs.length = bs := by
  apply List.ext_getElem (by simp [Mem.getBytes])
  intro i h1 h2
  simp [Mem.getBytes, Mem.setBytes, List.getD_eq_getElem?_getD, h2]

/-! ### Slots -/

/-- **A writable slot**: block `b` is a live object holding `n` bytes at
offset `off`, accessed at alignment `al` (`ReadOK`), whatever its bytes
hold, all of whose bits may be modified (`Block.WritableBytes`). -/
def SlotAt (m : Mem) (b : BlockId) (off n al : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ ReadOK blk off n al ∧ blk.WritableBytes off n

theorem readOK_of_cellOK {blk : Block} {n al : Nat} (h : CellOK blk n al) : ReadOK blk 0 n al :=
  ⟨h.1, h.2.1, by simp [Block.isObject, h.2.2.1], by simpa using h.2.2.2.1, h.2.2.2.2.1, Nat.dvd_zero _,
    h.2.2.2.2.2.1, h.2.2.2.2.2.2.1⟩

/-- **A readable slot**: as `SlotAt`, but the block may be read-only (a
`const` object, which only its initialisation writes, C17 6.7.3p6 and
6.7.9p11). Initialisations need no more (`initialise_ptrCell`,
`initialise_cellAt`). -/
def ReadAt (m : Mem) (b : BlockId) (off n al : Nat) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ ReadOK blk off n al

theorem SlotAt.readAt {m : Mem} {b : BlockId} {off n al : Nat} (h : SlotAt m b off n al) : ReadAt m b off n al :=
  let ⟨blk, hb, hok, _⟩ := h; ⟨blk, hb, hok⟩

/-- A variable's cell is readable at offset 0. -/
theorem CellAt.readAt {m : Mem} {b : BlockId} {n al : Nat} (h : CellAt m b n al) : ReadAt m b 0 n al :=
  let ⟨blk, hb, hok⟩ := h; ⟨blk, hb, readOK_of_cellOK hok⟩

/-- A variable's cell is a slot at offset 0. -/
theorem slotAt_of_cellAt {m : Mem} {b : BlockId} {n al : Nat} (h : CellAt m b n al) : SlotAt m b 0 n al := by
  obtain ⟨blk, hb, hok⟩ := h
  exact ⟨blk, hb, readOK_of_cellOK hok,
    writableBytes_of_blockConstFree (by simp [Block.isWritable, hok.2.2.1]) hok.2.2.2.2.2.2.2 _ _⟩

/-- **Block `b` keeps what `ReadOK` and writability check** from `m` to
`m'`: its size, alignment, liveness, kind and declared type (so its
volatile bits) and any address it has (so `BlkAligned`), its contents
free to change and an address free to be recorded. -/
def SameMeta (m m' : Mem) (b : BlockId) : Prop :=
  ∀ blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧
    blk'.align = blk.align ∧ blk'.alive = blk.alive ∧ blk'.kind = blk.kind ∧ blk'.ty = blk.ty ∧
    ∀ a, blk.addr = some a → blk'.addr = some a

theorem ReadAt.of_sameMeta {m m' : Mem} {b : BlockId} {off n al : Nat} (h : SameMeta m m' b)
    (hr : ReadAt m b off n al) : ReadAt m' b off n al := by
  obtain ⟨blk, hb, hok⟩ := hr
  obtain ⟨blk', hb', e1, e2, e3, e4, e5, e6⟩ := h blk hb
  exact ⟨blk', hb', readOK_le ⟨e1, e2, e3, e4, rfl, e5, e6⟩ (blk := { blk with contents := blk'.contents })
    (by simpa [ReadOK, BlkAligned, Block.isObject, blockVolFree] using hok)⟩

/-- `ReadAt.of_sameMeta`, with the writability the kind and declared type give. -/
theorem SlotAt.of_sameMeta {m m' : Mem} {b : BlockId} {off n al : Nat} (h : SameMeta m m' b)
    (hs : SlotAt m b off n al) : SlotAt m' b off n al := by
  obtain ⟨blk, hb, hok, hw⟩ := hs
  obtain ⟨blk', hb', e1, -, -, e4, e7, -⟩ := h blk hb
  obtain ⟨blk'', hb'', hok'⟩ := ReadAt.of_sameMeta h ⟨blk, hb, hok⟩
  rw [hb'] at hb''; cases hb''
  exact ⟨blk', hb', hok', (writableBytes_congr e4 e7 e1).2 hw⟩

/-- A byte write changes contents only. -/
theorem sameMeta_setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) (b' : BlockId) :
    SameMeta m (setMem m b off bs) b' := by
  intro blk hb
  by_cases e : b' = b
  · subst e; exact ⟨_, setMem_blocks_self hb, by simp [Mem.setBytes]⟩
  · exact ⟨blk, by rw [setMem_blocks_ne e, hb], rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩

/-- Revealing addresses keeps every block's metadata (`shapeLE_revealMore`). -/
theorem sameMeta_revealMore {m m' : Mem} (h : Mem.RevealMore m m') (b : BlockId) : SameMeta m m' b := by
  intro blk hb
  rcases shapeLE_revealMore h b with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, e1, e2, e3, e4, -, e7, e8⟩
  · rw [hb] at h₂; cases h₂
  · rw [hb] at h₂; cases h₂; exact ⟨blk₁, h₁, e1, e2, e3, e4, e7, e8⟩

theorem slotAt_setMem {m : Mem} {b b' : BlockId} {off off' n al : Nat} {bs : List AByte}
    (h : SlotAt m b' off' n al) : SlotAt (setMem m b off bs) b' off' n al :=
  h.of_sameMeta (sameMeta_setMem m b off bs b')

theorem slotAt_revealMore {m m' : Mem} (h : Mem.RevealMore m m') {b : BlockId} {off n al : Nat}
    (hs : SlotAt m b off n al) : SlotAt m' b off n al := hs.of_sameMeta (sameMeta_revealMore h b)

theorem readAt_revealMore {m m' : Mem} (h : Mem.RevealMore m m') {b : BlockId} {off n al : Nat}
    (hs : ReadAt m b off n al) : ReadAt m' b off n al := hs.of_sameMeta (sameMeta_revealMore h b)

/-- A readable object stays readable after a byte write (to any block):
a write changes contents only. -/
theorem readAt_setMem {m : Mem} {b b' : BlockId} {off off' n al : Nat} {bs : List AByte}
    (h : ReadAt m b' off' n al) : ReadAt (setMem m b off bs) b' off' n al :=
  h.of_sameMeta (sameMeta_setMem m b off bs b')

/-- A slot is resolved where it is. -/
theorem resolve_slot {m : Mem} {b : BlockId} {blk : Block} {off n al : Nat} (hb : m.blocks b = some blk)
    (hok : ReadOK blk off n al) : m.Resolve (.blk b off .whole) n al b off :=
  resolve_at hb hok

/-! ### Pointer bytes -/

theorem ptrFrags_length (p : Ptr) : (ptrFrags p).length = 8 := by simp [ptrFrags]

/-- **A pointer's fragments read back whole as the pointer.** -/
theorem wholePtr_ptrFrags (p : Ptr) : Mem.wholePtr (ptrFrags p) = some p := by
  simp [Mem.wholePtr, ptrFrags, List.range_succ]

theorem encode_ptr (p : Ptr) : Mem.encode .ptr (.ptr p) = some (ptrFrags p) := rfl

/-- A function pointer's store writes the same eight fragments (`Mem.encode`). -/
theorem encode_fnPtr (p : Ptr) : Mem.encode .fnPtr (.ptr p) = some (ptrFrags p) := rfl

/-- The memory after storing the pointer `p` into the slot at offset
`off` of block `b` (`store_ptrCell`). -/
abbrev storePtrMem (m : Mem) (b : BlockId) (off : Nat) (p : Ptr) : Mem := setMem m b off (ptrFrags p)

/-! ### Reading a pointer object -/

/-- **Revealing addresses keeps every pointer object** (one may become
readable, `BlkAligned`). -/
theorem ptrCellAt_revealMore {m m' : Mem} (h : Mem.RevealMore m m') {b : BlockId} {off al : Nat} {q : Ptr}
    (hq : ptrCellAt m b off al = some q) : ptrCellAt m' b off al = some q :=
  ptrCellAt_le (shapeLE_revealMore h b) hq

/-- A pointer object is a slot when its bytes may be modified. -/
theorem slotAt_of_ptrCellAt {m : Mem} {b : BlockId} {off al : Nat} {p : Ptr} {blk : Block}
    (h : ptrCellAt m b off al = some p) (hb : m.blocks b = some blk) (hw : blk.WritableBytes off 8) :
    SlotAt m b off 8 al := by
  obtain ⟨blk', hb', hok, -⟩ := ptrCellAt_some h
  rw [hb] at hb'; cases hb'
  exact ⟨blk, hb, hok, hw⟩

/-! ### Writing a pointer object -/

section
variable {m : Mem} {b : BlockId} {off al : Nat}

/-- **A pointer object holds the pointer stored into it.** -/
theorem ptrCellAt_storePtrMem (h : ReadAt m b off 8 al) (p : Ptr) :
    ptrCellAt (storePtrMem m b off p) b off al = some p := by
  obtain ⟨blk, hb, hok⟩ := h
  have hok' : ReadOK (Mem.setBytes blk off (ptrFrags p)) off 8 al := by
    simpa [ReadOK, BlkAligned, Block.isObject, Mem.setBytes, blockVolFree] using hok
  have hg := getBytes_setBytes_at blk off (ptrFrags p)
  rw [ptrFrags_length] at hg
  simp [ptrCellAt, setMem_blocks_self hb, hok', hg, wholePtr_ptrFrags]

/-- **A store of a pointer into a slot**, in its fragments. -/
theorem store_ptrCell (h : SlotAt m b off 8 al) (p : Ptr) :
    m.Store .ptr al (.blk b off .whole) (.ptr p) b off (storePtrMem m b off p) := by
  obtain ⟨blk, hb, hok, hw⟩ := h
  have := Mem.Store.mk (c := .ptr) (v := .ptr p) (p := .blk b off .whole) (resolve_at hb hok) hb hw (encode_ptr p)
  simpa [setMem, hb, Mem.commit] using this

theorem store_ptrCell_inv (h : SlotAt m b off 8 al) {p : Ptr} {b' off' : Nat} {m' : Mem}
    (hs : m.Store .ptr al (.blk b off .whole) (.ptr p) b' off' m') : b' = b ∧ off' = off ∧ m' = storePtrMem m b off p := by
  obtain ⟨blk, hb, hok, -⟩ := h
  cases hs with
  | mk hr hb' _ he =>
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [hb] at hb'; cases hb'
    rw [encode_ptr] at he; cases he
    exact ⟨rfl, rfl, by simp [setMem, hb, Mem.commit]⟩

/-- **An initialisation of a pointer object**, as a store: an object
pointer's (`.ptr`) or a function pointer's (`.fnPtr`), both encoded as
the pointer's fragments. -/
theorem initialise_ptrCell {c : Chunk} (hc : c = .ptr ∨ c = .fnPtr) (h : ReadAt m b off 8 al) (p : Ptr) :
    m.Initialise c al (.blk b off .whole) (.ptr p) b off (storePtrMem m b off p) := by
  obtain ⟨blk, hb, hok⟩ := h
  rcases hc with rfl | rfl
  · have := Mem.Initialise.mk (c := .ptr) (v := .ptr p) (p := .blk b off .whole) (resolve_at hb hok) hb (rfl : _ = some (ptrFrags p))
    simpa [setMem, hb, Mem.commit] using this
  · have := Mem.Initialise.mk (c := .fnPtr) (v := .ptr p) (p := .blk b off .whole) (resolve_at hb hok) hb (rfl : _ = some (ptrFrags p))
    simpa [setMem, hb, Mem.commit] using this

theorem initialise_ptrCell_inv {c : Chunk} (hc : c = .ptr ∨ c = .fnPtr) (h : ReadAt m b off 8 al) {p : Ptr}
    {b' off' : Nat} {m' : Mem}
    (hs : m.Initialise c al (.blk b off .whole) (.ptr p) b' off' m') : m' = storePtrMem m b off p := by
  obtain ⟨blk, hb, hok⟩ := h
  have he' : Mem.encode c (.ptr p) = some (ptrFrags p) := by rcases hc with rfl | rfl <;> rfl
  have hsz : c.size = 8 := by rcases hc with rfl | rfl <;> rfl
  cases hs with
  | mk hr hb' he =>
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [hb] at hb'; cases hb'
    rw [he'] at he; cases he
    simp [setMem, hb, Mem.commit]

/-- **An initialisation of an integer cell** of a readable block (a
`const` object's too), as `initialise_cell` for a writable one. -/
theorem initialise_cellAt {n : Nat} {s : Bool} (h : ReadAt m b 0 n al) (v : Int) :
    m.Initialise (.int n s) al (.blk b 0 .whole) (.int v) b 0 (storeMem m b n v) := by
  obtain ⟨blk, hb, hok⟩ := h
  have := Mem.Initialise.mk (c := .int n s) (v := .int v) (p := .blk b 0 .whole) (resolve_at hb hok) hb (encode_int n s v)
  simpa [storeMem, hb, Mem.commit] using this

/-- **An integer initialisation reads back** at offset 0 of a readable
block (`cellValAt`, a `const` object's too): the wrap of the value
(`intOfBytes_bytesOfInt`), the value itself when representable
(`cellValAt_storeMem_eq`). -/
theorem cellValAt_storeMem {n : Nat} {s : Bool} (h : ReadAt m b 0 n al) (v : Int) :
    cellValAt (storeMem m b n v) b 0 n s al = some (wrapInt s n v) := by
  obtain ⟨blk, hb, hok⟩ := h
  have hl : ((bytesOfInt n v).map VerifiedCC.C.AByte.int).length = n := by simp [bytesOfInt]
  have hok' : ReadOK (Mem.setBytes blk 0 ((bytesOfInt n v).map VerifiedCC.C.AByte.int)) 0 n al := by
    simpa [ReadOK, BlkAligned, Block.isObject, Mem.setBytes, blockVolFree] using hok
  have hg := getBytes_setBytes blk ((bytesOfInt n v).map VerifiedCC.C.AByte.int)
  rw [hl] at hg
  rw [← intOfBytes_bytesOfInt]
  simp [cellValAt, storeMem, hb, Mem.update, hok', hg, intsOf_map]

theorem cellValAt_storeMem_eq {n : Nat} {s : Bool} (h : ReadAt m b 0 n al) {v : Int} (hw : wrapInt s n v = v) :
    cellValAt (storeMem m b n v) b 0 n s al = some v := by
  rw [cellValAt_storeMem h, hw]

theorem initialise_cellAt_inv {n : Nat} {s : Bool} (h : ReadAt m b 0 n al) {x : Int} {b' off' : Nat} {m' : Mem}
    (hs : m.Initialise (.int n s) al (.blk b 0 .whole) (.int x) b' off' m') : m' = storeMem m b n x := by
  obtain ⟨blk, hb, hok⟩ := h
  cases hs with
  | mk hr hb' he =>
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [hb] at hb'; cases hb'
    simp [Mem.encode] at he
    subst he
    simp [storeMem, hb, Mem.commit]

theorem slotAt_storePtrMem {b' : BlockId} {off' n al' : Nat} {p : Ptr} (h : SlotAt m b' off' n al') :
    SlotAt (storePtrMem m b off p) b' off' n al' := slotAt_setMem h

/-- A pointer store into a variable's cell keeps every cell's checks. -/
theorem cellAt_storePtrMem {b' : BlockId} {n al' : Nat} {p : Ptr} (h : CellAt m b' n al') :
    CellAt (storePtrMem m b off p) b' n al' := cellAt_setMem h
end

/-- **A store of an integer into a cell keeps other cells' checks**, of
a pointer object say. -/
theorem slotAt_storeMem {m : Mem} {b b' : BlockId} {off n n' al : Nat} {v : Int} (h : SlotAt m b' off n' al) :
    SlotAt (storeMem m b n v) b' off n' al := by
  rw [storeMem_eq_setMem]; exact slotAt_setMem h

theorem ptrCellAt_storeMem_ne {m : Mem} {b b' : BlockId} {n : Nat} {v : Int} (hne : b' ≠ b) (off al : Nat) :
    ptrCellAt (storeMem m b n v) b' off al = ptrCellAt m b' off al := by
  rw [storeMem_eq_setMem]; exact ptrCellAt_setMem_ne hne off al

end VerifiedCC.Logic
