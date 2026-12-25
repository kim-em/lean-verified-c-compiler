/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.VolFree

/-!
# Integer objects

`cellVal m b n s al`: the integer an object of block `b` holds when it
is read at offset 0 with the chunk `.int n s` and alignment `al`, if
the block is a live, writable object of at least `n` bytes whose
recorded alignment `al` divides, with no volatile bit (`blockVolFree`) and no
`const` bit (`blockConstFree`, so that a store may write its bytes,
`Block.WritableBytes`), and its first `n` bytes
are integer bytes (no pointer fragment, none indeterminate). Then the
read has exactly one outcome, which leaves the memory as it is
(`load_cell`, `load_cell_inv`), and a store of an integer has exactly
one outcome, which changes only that block (`store_cell`,
`store_cell_inv`). Revealing addresses changes no `cellVal`
(`cellVal_revealMore`).

`cellValAt m b off n s al`: the same for a read at offset `off`, of a
block that may be read-only (`ReadOK`), aligned to `al` by its recorded
alignment or by its fixed address (`BlkAligned`: the environment's heap,
whose blocks record alignment 1 and a 16-aligned address; `BlkAligned`
implies the semantics' `Mem.Aligned` in every placement,
`BlkAligned.aligned`): what a read through a pointer into an array sees
(`load_cellAt`, `load_cellAt_inv`). Both depend only on the block's
shape (`shapeOf`: size, alignment, liveness, kind, contents, declared
type and address). Revealing an address may only make more reads
succeed, each with its old value (`ShapeLE`, `shapeLE_revealMore`,
`cellValAt_le`, `ptrCellAt_le`); `cellVal`, which asks the recorded
alignment, it keeps (`cellVal_le`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C

/-- The integer bytes of a list of abstract bytes, if all are integer
bytes. -/
def intsOf : List AByte → Option (List (BitVec 8))
  | [] => some []
  | .int v :: bs => (intsOf bs).map (v :: ·)
  | _ => none

/-- A block that a scalar integer access of `n` bytes at offset 0, with
alignment `al`, reads and writes as an integer object: its declared
type has no `const` bit and no volatile bit (`blockConstFree`,
`blockVolFree`: neither the type, at any array depth, nor a member of a
structure or union an object of it contains; other composites of the
unit are not read). -/
def CellOK (blk : Block) (n al : Nat) : Prop :=
  0 < n ∧ blk.alive = true ∧ blk.kind = .object true ∧ n ≤ blk.size ∧ al ∣ blk.align ∧ 0 < al ∧
    blockVolFree blk = true ∧ blockConstFree blk = true

instance (blk : Block) (n al : Nat) : Decidable (CellOK blk n al) := by unfold CellOK; infer_instance

/-- **The integer held by block `b`**, read with the chunk `.int n s`
and alignment `al` (module documentation). -/
def cellVal (m : Mem) (b : BlockId) (n : Nat) (s : Bool) (al : Nat) : Option Int :=
  match m.blocks b with
  | some blk => if CellOK blk n al then (intsOf (Mem.getBytes blk 0 n)).map (intOfBytes s) else none
  | none => none

/-! ### Bytes -/

theorem intsOf_length {bs : List AByte} {ints : List (BitVec 8)} (h : intsOf bs = some ints) :
    ints.length = bs.length := by
  induction bs generalizing ints with
  | nil => simp [intsOf] at h; simp [h]
  | cons x bs ih =>
    cases x <;> simp [intsOf] at h
    obtain ⟨ints', h1, rfl⟩ := h
    simp [ih h1]

theorem intsOf_map (ints : List (BitVec 8)) : intsOf (ints.map VerifiedCC.C.AByte.int) = some ints := by
  induction ints with
  | nil => rfl
  | cons x xs ih => simp [intsOf, ih]

/-- Integer bytes expose nothing. -/
theorem exposeFrags_ints {m m' : Mem} {bs : List AByte} {ints : List (BitVec 8)} (h : intsOf bs = some ints)
    (he : Mem.ExposeFrags m bs m') : m' = m := by
  induction he generalizing ints with
  | nil => rfl
  | fragLive => simp [intsOf] at h
  | fragDead => simp [intsOf] at h
  | other _ _ ih =>
    rename_i b _ _ _
    cases b <;> simp [intsOf] at h
    obtain ⟨_, h1, -⟩ := h
    exact ih h1

theorem exposeFrags_of_ints (m : Mem) {bs : List AByte} {ints : List (BitVec 8)} (h : intsOf bs = some ints) :
    Mem.ExposeFrags m bs m := by
  induction bs generalizing ints with
  | nil => exact .nil
  | cons x bs ih =>
    cases x <;> simp [intsOf] at h
    obtain ⟨_, h1, -⟩ := h
    exact .other (fun _ _ h => by cases h) (ih h1)

theorem intBytes_of_ints (m : Mem) {bs : List AByte} {ints : List (BitVec 8)} (h : intsOf bs = some ints) :
    m.intBytes bs = some ints := by
  induction bs generalizing ints with
  | nil => simp [intsOf] at h; simp [h, Mem.intBytes]
  | cons x bs ih =>
    cases x <;> simp [intsOf] at h
    obtain ⟨_, h1, rfl⟩ := h
    have := ih h1
    simp only [Mem.intBytes] at this ⊢
    simp [List.mapM_cons, Mem.intByte, this]

/-! ### Reading a cell -/

theorem intsOf_mem {bs : List AByte} {ints : List (BitVec 8)} (h : intsOf bs = some ints) :
    ∀ a ∈ bs, ∃ x, a = .int x := by
  induction bs generalizing ints with
  | nil => simp
  | cons a bs ih =>
    cases a with
    | int v =>
      simp only [intsOf] at h
      obtain ⟨ints', h', -⟩ := Option.map_eq_some_iff.mp h
      intro a' ha'
      rcases List.mem_cons.mp ha' with rfl | ha'
      · exact ⟨v, rfl⟩
      · exact ih h' a' ha'
    | _ => simp [intsOf] at h

theorem cellVal_some {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellVal m b n s al = some v) :
    ∃ blk ints, m.blocks b = some blk ∧ CellOK blk n al ∧ intsOf (Mem.getBytes blk 0 n) = some ints ∧
      v = intOfBytes s ints := by
  unfold cellVal at h
  split at h
  · rename_i blk hb
    split at h
    · rename_i hok
      cases hi : intsOf (Mem.getBytes blk 0 n) with
      | none => simp [hi] at h
      | some ints => simp [hi] at h; exact ⟨blk, ints, hb, hok, hi, h.symm⟩
    · cases h
  · cases h

/-- The block of a cell is aligned for its access, in every placement. -/
theorem aligned_cell {m : Mem} {b : BlockId} {blk : Block} {n al : Nat} (hb : m.blocks b = some blk)
    (hok : CellOK blk n al) : Mem.Aligned m (.blk b 0 .whole) al := by
  intro pl hpl
  obtain ⟨h1, -, -, -⟩ := hpl.1.1 b blk hb
  simp only [Ptr.loc, Mem.locOf, Nat.add_zero]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hok.2.2.2.2.1 (Nat.dvd_of_mod_eq_zero h1))

theorem resolve_cell {m : Mem} {b : BlockId} {blk : Block} {n al : Nat} (hb : m.blocks b = some blk)
    (hok : CellOK blk n al) : m.Resolve (.blk b 0 .whole) n al b 0 :=
  .blk hb hok.2.1 (by simp [Block.isObject, hok.2.2.1]) (by simpa using hok.2.2.2.1) (aligned_cell hb hok)

theorem resolve_blk_inv {m : Mem} {b b' off n al : Nat} (h : m.Resolve (.blk b 0 .whole) n al b' off) :
    b' = b ∧ off = 0 := by
  cases h; exact ⟨rfl, rfl⟩

/-- **A cell reads its value**, leaving the memory as it is. -/
theorem load_cell {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellVal m b n s al = some v) : m.Load (.int n s) al (.blk b 0 .whole) b 0 m (.int v) := by
  obtain ⟨blk, ints, hb, hok, hi, rfl⟩ := cellVal_some h
  exact .mk (resolve_cell hb hok) hb (.int (exposeFrags_of_ints _ hi) (intBytes_of_ints _ hi))

/-- **A cell's read has one outcome.** -/
theorem load_cell_inv {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellVal m b n s al = some v) {b' off : Nat} {m' : Mem} {v' : Val}
    (hl : m.Load (.int n s) al (.blk b 0 .whole) b' off m' v') : b' = b ∧ off = 0 ∧ m' = m ∧ v' = .int v := by
  obtain ⟨blk, ints, hb, hok, hi, rfl⟩ := cellVal_some h
  cases hl with
  | mk hr hb' hd =>
    obtain ⟨rfl, rfl⟩ := resolve_blk_inv hr
    rw [hb] at hb'; cases hb'
    simp only [Mem.commit, Chunk.size] at hd
    cases hd with
    | int he hbytes =>
      obtain rfl := exposeFrags_ints hi he
      rw [intBytes_of_ints _ hi] at hbytes; cases hbytes
      exact ⟨rfl, rfl, rfl, rfl⟩
    | indet _ _ he hbytes =>
      obtain rfl := exposeFrags_ints hi he
      rw [intBytes_of_ints _ hi] at hbytes; cases hbytes

/-- A cell's scalar read (`Mem.LoadV`, a character read included) is its
`Load`. -/
theorem loadV_cell {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellVal m b n s al = some v) : m.LoadV (.int n s) al (.blk b 0 .whole) b 0 m (.int v) :=
  Mem.LoadV.ofLoad (load_cell h) (by simp)

/-- The bytes of a cell are integer bytes. -/
theorem cellVal_byte {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int} {blk : Block}
    (h : cellVal m b n s al = some v) (hb : m.blocks b = some blk) {i : Nat} (hi : i < n) :
    ∃ x, blk.contents i = .int x := by
  obtain ⟨blk', ints, hb', -, hints, -⟩ := cellVal_some h
  rw [hb] at hb'; cases hb'
  exact intsOf_mem hints _ (by simp [Mem.getBytes]; exact ⟨i, hi, by simp⟩)

theorem loadV_cell_inv {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellVal m b n s al = some v) {b' off : Nat} {m' : Mem} {v' : Val}
    (hl : m.LoadV (.int n s) al (.blk b 0 .whole) b' off m' v') : b' = b ∧ off = 0 ∧ m' = m ∧ v' = .int v := by
  cases hl with
  | char hc =>
    cases hc with
    | load hl _ => exact load_cell_inv h hl
    | regLike hl => exact absurd (load_cell_inv h hl).2.2.2 (by simp)
    | undef hl => exact absurd (load_cell_inv h hl).2.2.2 (by simp)
    | pick hl => exact absurd (load_cell_inv h hl).2.2.2 (by simp)
  | wide _ hl hx hp _ =>
    obtain ⟨rfl, rfl, -, -⟩ := load_cell_inv h hl
    cases hp with
    | mk hb _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      obtain ⟨x, hx'⟩ := cellVal_byte h hb (i := i) (by simpa [hx, Chunk.size] using hi)
      rw [Nat.zero_add, hx'] at hu; cases hu
  | other _ hl => exact load_cell_inv h hl

/-! ### Writing a cell -/

/-- Block `b` is a cell for an access of `n` bytes with alignment `al`,
whatever its bytes hold. -/
def CellAt (m : Mem) (b : BlockId) (n al : Nat) : Prop := ∃ blk, m.blocks b = some blk ∧ CellOK blk n al

theorem cellAt_of_cellVal {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat} {w : Int}
    (h : cellVal m b n s al = some w) : CellAt m b n al := by
  obtain ⟨blk, ints, hb, hok, -, -⟩ := cellVal_some h
  exact ⟨blk, hb, hok⟩

/-- The memory after storing `v` into the cell `b` (`store_cell`). -/
def storeMem (m : Mem) (b : BlockId) (n : Nat) (v : Int) : Mem :=
  match m.blocks b with
  | some blk => m.update b (Mem.setBytes blk 0 ((bytesOfInt n v).map VerifiedCC.C.AByte.int))
  | none => m

theorem encode_int (n : Nat) (s : Bool) (v : Int) :
    Mem.encode (.int n s) (.int v) = some ((bytesOfInt n v).map VerifiedCC.C.AByte.int) := rfl

/-- **A store into a cell** of `v`, in the bytes `bytesOfInt n v`: the
cell then reads back `wrapInt s n v` (`cellVal_storeMem'`), which is `v`
only when `v` is representable in it. -/
theorem store_cell {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat}
    (h : CellAt m b n al) (v : Int) : m.Store (.int n s) al (.blk b 0 .whole) (.int v) b 0 (storeMem m b n v) := by
  obtain ⟨blk, hb, hok⟩ := h
  have := Mem.Store.mk (c := .int n s) (v := .int v) (p := .blk b 0 .whole) (resolve_cell hb hok) hb
    (writableBytes_of_blockConstFree (by simp [Block.isWritable, hok.2.2.1]) hok.2.2.2.2.2.2.2 _ _) (encode_int n s v)
  simpa [storeMem, hb, Mem.commit] using this

theorem store_cell_inv {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat}
    (h : CellAt m b n al) {x : Int} {b' off : Nat} {m' : Mem}
    (hs : m.Store (.int n s) al (.blk b 0 .whole) (.int x) b' off m') : b' = b ∧ off = 0 ∧ m' = storeMem m b n x := by
  obtain ⟨blk, hb, hok⟩ := h
  cases hs with
  | mk hr hb' _ he =>
    obtain ⟨rfl, rfl⟩ := resolve_blk_inv hr
    rw [hb] at hb'; cases hb'
    simp [Mem.encode] at he
    subst he
    exact ⟨rfl, rfl, by simp [storeMem, hb, Mem.commit]⟩

theorem storeMem_blocks_ne {m : Mem} {b b' : BlockId} {n : Nat} {v : Int} (hne : b' ≠ b) :
    (storeMem m b n v).blocks b' = m.blocks b' := by
  unfold storeMem; split <;> simp [Mem.update, hne]

theorem getBytes_setBytes (blk : Block) (bs : List AByte) :
    Mem.getBytes (Mem.setBytes blk 0 bs) 0 bs.length = bs := by
  apply List.ext_getElem (by simp [Mem.getBytes])
  intro i h1 h2
  simp [Mem.getBytes, Mem.setBytes, List.getD_eq_getElem?_getD, h2]

theorem cellVal_storeMem {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat}
    (h : CellAt m b n al) (v : Int) :
    cellVal (storeMem m b n v) b n s al = some (intOfBytes s (bytesOfInt n v)) := by
  obtain ⟨blk, hb, hok⟩ := h
  have hl : ((bytesOfInt n v).map VerifiedCC.C.AByte.int).length = n := by simp [bytesOfInt]
  have hok' : CellOK (Mem.setBytes blk 0 ((bytesOfInt n v).map VerifiedCC.C.AByte.int)) n al := by
    simpa [CellOK, Mem.setBytes, blockConstFree, blockVolFree] using hok
  have hg := getBytes_setBytes blk ((bytesOfInt n v).map VerifiedCC.C.AByte.int)
  rw [hl] at hg
  simp [cellVal, storeMem, hb, Mem.update, hok', hg, intsOf_map]

theorem cellVal_storeMem_ne {m : Mem} {b b' : BlockId} {n n' : Nat} {s : Bool} {al : Nat} {v : Int}
    (hne : b' ≠ b) : cellVal (storeMem m b n v) b' n' s al = cellVal m b' n' s al := by
  simp only [cellVal, storeMem_blocks_ne hne]

/-! ### Revealed addresses -/

theorem cellVal_reveal {m m' : Mem} {b a : Nat} (h : m.Reveal b m' a) (b' : BlockId) (n : Nat) (s : Bool)
    (al : Nat) : cellVal m' b' n s al = cellVal m b' n s al := by
  cases h with
  | known => rfl
  | fresh hb _ _ _ =>
    by_cases hbb : b' = b
    · subst hbb; simp [cellVal, Mem.update, hb, CellOK, blockConstFree, blockVolFree, Mem.getBytes]
    · simp [cellVal, Mem.update, hbb]

theorem cellVal_revealDead {m m' : Mem} {p : Ptr} (h : m.RevealDead p m') (b' : BlockId) (n : Nat) (s : Bool)
    (al : Nat) : cellVal m' b' n s al = cellVal m b' n s al := by
  cases h with
  | @fresh b _ _ _ _ hb _ _ _ =>
    by_cases hbb : b' = b
    · subst hbb; simp [cellVal, Mem.update, hb, CellOK, blockConstFree, blockVolFree, Mem.getBytes]
    · simp [cellVal, Mem.update, hbb]
  | _ => rfl

/-- **Revealing addresses changes no cell.** -/
theorem cellVal_revealMore {m m' : Mem} (h : Mem.RevealMore m m') (b : BlockId) (n : Nat) (s : Bool) (al : Nat) :
    cellVal m' b n s al = cellVal m b n s al := by
  induction h with
  | refl => rfl
  | step hr _ ih => rw [ih, cellVal_reveal hr]
  | dead hr _ ih => rw [ih, cellVal_revealDead hr]

/-- The block of a cell has no volatile bit. -/
theorem cellVal_nonvol {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int} {blk : Block}
    (h : cellVal m b n s al = some v) (hb : m.blocks b = some blk) : blockVolFree blk = true := by
  obtain ⟨blk', ints, hb', hok, -, -⟩ := cellVal_some h
  rw [hb] at hb'; cases hb'; exact hok.2.2.2.2.2.2.1

/-! ### Reading at an offset -/

/-- **Block `blk` is aligned to `al`** in every placement: its recorded
alignment is a multiple of `al`, or its address is fixed (`Block.addr`,
which every consistent placement keeps, `Mem.Consistent`) and a
multiple of `al`. The second case is the environment's heap: a block
`malloc` gives records alignment 1 and a 16-aligned address
(`Libc.malloc`, `Mem.EnvOps.alloc`; `BlkAligned.of_addr`). Stores keep
it; revealing an address can only make it hold (`BlkAligned.reveal`). -/
def BlkAligned (blk : Block) (al : Nat) : Prop :=
  al ∣ blk.align ∨ ∃ a, blk.addr = some a ∧ al ∣ a

instance (blk : Block) (al : Nat) : Decidable (BlkAligned blk al) := by
  unfold BlkAligned
  cases h : blk.addr with
  | none => exact if hd : al ∣ blk.align then isTrue (.inl hd) else isFalse (by simp [hd])
  | some a => exact if hd : al ∣ blk.align ∨ al ∣ a then isTrue (by simpa using hd) else isFalse (by simpa using hd)

theorem BlkAligned.of_addr {blk : Block} {a al : Nat} (h : blk.addr = some a) (ha : al ∣ a) :
    BlkAligned blk al := .inr ⟨a, h, ha⟩

theorem BlkAligned.mono {blk : Block} {al al' : Nat} (h : BlkAligned blk al') (hd : al ∣ al') :
    BlkAligned blk al := by
  rcases h with h | ⟨a, ha, h⟩
  · exact .inl (Nat.dvd_trans hd h)
  · exact .inr ⟨a, ha, Nat.dvd_trans hd h⟩

/-- An aligned block is aligned at an offset `al` divides, in every
placement. -/
theorem BlkAligned.aligned {m : Mem} {b : BlockId} {blk : Block} {off al : Nat} {ps : PtrSub}
    (hb : m.blocks b = some blk) (ha : BlkAligned blk al) (ho : al ∣ off) :
    Mem.Aligned m (.blk b off ps) al := by
  intro pl hpl
  obtain ⟨h1, -, -, h4⟩ := hpl.1.1 b blk hb
  simp only [Mem.locOf, Ptr.loc]
  rcases ha with ha | ⟨a, hadr, ha⟩
  · exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans ha (Nat.dvd_of_mod_eq_zero h1)) ho)
  · rw [h4 a hadr]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add ha ho)

/-- A block that a scalar integer read of `n` bytes at offset `off`,
with alignment `al`, reads as an integer object: a live object,
writable or read-only, holding the bytes, with no volatile bit, the
block aligned to `al` (`BlkAligned`) and the offset a multiple of
`al`. -/
def ReadOK (blk : Block) (off n al : Nat) : Prop :=
  0 < n ∧ blk.alive = true ∧ blk.isObject = true ∧ off + n ≤ blk.size ∧ BlkAligned blk al ∧ al ∣ off ∧
    0 < al ∧ blockVolFree blk = true

instance (blk : Block) (off n al : Nat) : Decidable (ReadOK blk off n al) := by unfold ReadOK; infer_instance

/-- **The integer at byte offset `off` of block `b`**, read with the
chunk `.int n s` and alignment `al`, if the block reads it (`ReadOK`)
and its `n` bytes there are integer bytes. Unlike `cellVal`, the block
may be read-only (a `const` object); `cellVal` is its offset-0 case for
writable blocks (`cellValAt_of_cellVal`). -/
def cellValAt (m : Mem) (b : BlockId) (off n : Nat) (s : Bool) (al : Nat) : Option Int :=
  match m.blocks b with
  | some blk => if ReadOK blk off n al then (intsOf (Mem.getBytes blk off n)).map (intOfBytes s) else none
  | none => none

/-- **The pointer at byte offset `off` of block `b`**, read whole (a
pointer object's eight bytes are the fragments of one pointer,
`wholePtr`, as a store of it leaves them: `Decode.ptrWhole` at the
chunk `.ptr`, `Decode.fnWhole` at `.fnPtr`, which keep its provenance),
with the checks `ReadOK` makes of an integer read at alignment `al`;
none otherwise (other bytes, whose outcome depends on the chunk and the
bytes, `Decode.ptrInts` or `Decode.fnInts` say, are not covered). -/
def ptrCellAt (m : Mem) (b : BlockId) (off al : Nat) : Option Ptr :=
  match m.blocks b with
  | some blk => if ReadOK blk off 8 al then Mem.wholePtr (Mem.getBytes blk off 8) else none
  | none => none

theorem cellValAt_some {m : Mem} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellValAt m b off n s al = some v) :
    ∃ blk ints, m.blocks b = some blk ∧ ReadOK blk off n al ∧ intsOf (Mem.getBytes blk off n) = some ints ∧
      v = intOfBytes s ints := by
  unfold cellValAt at h
  split at h
  · rename_i blk hb
    split at h
    · rename_i hok
      cases hi : intsOf (Mem.getBytes blk off n) with
      | none => simp [hi] at h
      | some ints => simp [hi] at h; exact ⟨blk, ints, hb, hok, hi, h.symm⟩
    · cases h
  · cases h

/-- A writable cell's value is its value at offset 0. -/
theorem cellValAt_of_cellVal {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellVal m b n s al = some v) : cellValAt m b 0 n s al = some v := by
  obtain ⟨blk, ints, hb, hok, hi, rfl⟩ := cellVal_some h
  have hok' : ReadOK blk 0 n al :=
    ⟨hok.1, hok.2.1, by simp [Block.isObject, hok.2.2.1], by simpa using hok.2.2.2.1, .inl hok.2.2.2.2.1,
      Nat.dvd_zero _, hok.2.2.2.2.2.1, hok.2.2.2.2.2.2.1⟩
  simp [cellValAt, hb, hok', hi]

/-- A block read at an offset is aligned for its access, in every
placement. -/
theorem aligned_at {m : Mem} {b : BlockId} {blk : Block} {off al : Nat} (hb : m.blocks b = some blk)
    (ha : al ∣ blk.align) (ho : al ∣ off) : Mem.Aligned m (.blk b off .whole) al := by
  intro pl hpl
  obtain ⟨h1, -, -, -⟩ := hpl.1.1 b blk hb
  simp only [Mem.locOf]
  exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add (Nat.dvd_trans ha (Nat.dvd_of_mod_eq_zero h1)) ho)

theorem resolve_at {m : Mem} {ps : PtrSub} {b : BlockId} {blk : Block} {off n al : Nat} (hb : m.blocks b = some blk)
    (hok : ReadOK blk off n al) : m.Resolve (.blk b off ps) n al b off :=
  .blk hb hok.2.1 hok.2.2.1 hok.2.2.2.1 (hok.2.2.2.2.1.aligned hb hok.2.2.2.2.2.1)

theorem resolve_at_inv {m : Mem} {b off n al b' off' : Nat} {ps : PtrSub} (h : m.Resolve (.blk b off ps) n al b' off') :
    b' = b ∧ off' = off := by
  cases h; exact ⟨rfl, rfl⟩

/-- **A read at an offset reads its value**, leaving the memory as it is. -/
theorem load_cellAt {m : Mem} {ps : PtrSub} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellValAt m b off n s al = some v) : m.Load (.int n s) al (.blk b off ps) b off m (.int v) := by
  obtain ⟨blk, ints, hb, hok, hi, rfl⟩ := cellValAt_some h
  exact .mk (resolve_at hb hok) hb (.int (exposeFrags_of_ints _ hi) (intBytes_of_ints _ hi))

/-- **A read at an offset has one outcome.** -/
theorem load_cellAt_inv {m : Mem} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellValAt m b off n s al = some v) {ps : PtrSub} {b' off' : Nat} {m' : Mem} {v' : Val}
    (hl : m.Load (.int n s) al (.blk b off ps) b' off' m' v') : b' = b ∧ off' = off ∧ m' = m ∧ v' = .int v := by
  obtain ⟨blk, ints, hb, hok, hi, rfl⟩ := cellValAt_some h
  cases hl with
  | mk hr hb' hd =>
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [hb] at hb'; cases hb'
    simp only [Mem.commit, Chunk.size] at hd
    cases hd with
    | int he hbytes =>
      obtain rfl := exposeFrags_ints hi he
      rw [intBytes_of_ints _ hi] at hbytes; cases hbytes
      exact ⟨rfl, rfl, rfl, rfl⟩
    | indet _ _ he hbytes =>
      obtain rfl := exposeFrags_ints hi he
      rw [intBytes_of_ints _ hi] at hbytes; cases hbytes

/-- A read at an offset as a scalar read (`Mem.LoadV`, a character read
included). -/
theorem loadV_cellAt {m : Mem} {ps : PtrSub} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellValAt m b off n s al = some v) : m.LoadV (.int n s) al (.blk b off ps) b off m (.int v) :=
  Mem.LoadV.ofLoad (load_cellAt h) (by simp)

/-- The bytes a read at an offset reads are integer bytes. -/
theorem cellValAt_byte {m : Mem} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int} {blk : Block}
    (h : cellValAt m b off n s al = some v) (hb : m.blocks b = some blk) {i : Nat} (hi : i < n) :
    ∃ x, blk.contents (off + i) = .int x := by
  obtain ⟨blk', ints, hb', -, hints, -⟩ := cellValAt_some h
  rw [hb] at hb'; cases hb'
  exact intsOf_mem hints _ (by simp [Mem.getBytes]; exact ⟨i, hi, by simp⟩)

theorem loadV_cellAt_inv {m : Mem} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (h : cellValAt m b off n s al = some v) {ps : PtrSub} {b' off' : Nat} {m' : Mem} {v' : Val}
    (hl : m.LoadV (.int n s) al (.blk b off ps) b' off' m' v') : b' = b ∧ off' = off ∧ m' = m ∧ v' = .int v := by
  cases hl with
  | char hc =>
    cases hc with
    | load hl _ => exact load_cellAt_inv h hl
    | regLike hl => exact absurd (load_cellAt_inv h hl).2.2.2 (by simp)
    | undef hl => exact absurd (load_cellAt_inv h hl).2.2.2 (by simp)
    | pick hl => exact absurd (load_cellAt_inv h hl).2.2.2 (by simp)
  | wide _ hl hx hp _ =>
    obtain ⟨rfl, rfl, -, -⟩ := load_cellAt_inv h hl
    cases hp with
    | mk hb _ _ hex =>
      obtain ⟨i, hi, hu⟩ := hex
      obtain ⟨x, hx'⟩ := cellValAt_byte h hb (i := i) (by simpa [hx, Chunk.size] using hi)
      rw [hx'] at hu; cases hu
  | other _ hl => exact load_cellAt_inv h hl

theorem cellValAt_nonvol {m : Mem} {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int} {blk : Block}
    (h : cellValAt m b off n s al = some v) (hb : m.blocks b = some blk) : blockVolFree blk = true := by
  obtain ⟨blk', ints, hb', hok, -, -⟩ := cellValAt_some h
  rw [hb] at hb'; cases hb'; exact hok.2.2.2.2.2.2.2

theorem ptrCellAt_some {m : Mem} {b : BlockId} {off al : Nat} {p : Ptr} (h : ptrCellAt m b off al = some p) :
    ∃ blk, m.blocks b = some blk ∧ ReadOK blk off 8 al ∧ Mem.wholePtr (Mem.getBytes blk off 8) = some p := by
  unfold ptrCellAt at h
  split at h
  · rename_i blk hb
    split at h
    · rename_i hok; exact ⟨blk, hb, hok, h⟩
    · cases h
  · cases h

/-- **A whole pointer read at an offset reads it**, with an object or
`void` pointer's chunk `.ptr` or a function pointer's `.fnPtr`, leaving the
memory as it is (`Decode.ptrWhole`, `Decode.fnWhole`). -/
theorem load_ptrCellAt {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} {p : Ptr} {c : Chunk}
    (hc : c = .ptr ∨ c = .fnPtr) (h : ptrCellAt m b off al = some p) :
    m.Load c al (.blk b off ps) b off m (.ptr p) := by
  obtain ⟨blk, hb, hok, hw⟩ := ptrCellAt_some h
  rcases hc with rfl | rfl
  · exact .mk (resolve_at hb hok) hb (.ptrWhole hw)
  · exact .mk (resolve_at hb hok) hb (.fnWhole hw)

/-- **A whole pointer read has one outcome**, with either chunk. -/
theorem load_ptrCellAt_inv {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} {p : Ptr} {c : Chunk}
    (hc : c = .ptr ∨ c = .fnPtr) (h : ptrCellAt m b off al = some p)
    {b' off' : Nat} {m' : Mem} {v' : Val} (hl : m.Load c al (.blk b off ps) b' off' m' v') :
    b' = b ∧ off' = off ∧ m' = m ∧ v' = .ptr p := by
  obtain ⟨blk, hb, hok, hw⟩ := ptrCellAt_some h
  cases hl with
  | mk hr hb' hd =>
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [hb] at hb'; cases hb'
    rcases hc with rfl | rfl
    · simp only [Mem.commit, Chunk.size] at hd
      cases hd with
      | ptrWhole hw' => rw [hw] at hw'; cases hw'; exact ⟨rfl, rfl, rfl, rfl⟩
      | ptrInts hn => rw [hw] at hn; cases hn
      | ptrIndet hn => rw [hw] at hn; cases hn
      | indet hc => exact absurd rfl hc
    · simp only [Mem.commit, Chunk.size] at hd
      cases hd with
      | fnWhole hw' => rw [hw] at hw'; cases hw'; exact ⟨rfl, rfl, rfl, rfl⟩
      | fnInts hn => rw [hw] at hn; cases hn
      | fnIndet hn => rw [hw] at hn; cases hn
      | indet _ hc => exact absurd rfl hc

theorem loadV_ptrCellAt {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} {p : Ptr} {c : Chunk}
    (hc : c = .ptr ∨ c = .fnPtr) (h : ptrCellAt m b off al = some p) :
    m.LoadV c al (.blk b off ps) b off m (.ptr p) :=
  Mem.LoadV.ofLoad (load_ptrCellAt hc h) (by simp)

/-- A whole pointer's bytes hold no `.undef`. -/
theorem wholePtr_getBytes_ne_undef {blk : Block} {off : Nat} {p : Ptr}
    (h : Mem.wholePtr (Mem.getBytes blk off 8) = some p) {i : Nat} (hi : i < 8) :
    blk.contents (off + i) ≠ .undef := by
  have hbs : Mem.getBytes blk off 8 = (List.range 8).map (fun j => (.frag p j : AByte)) := by
    unfold Mem.wholePtr at h
    split at h
    · split at h
      · rename_i q _ _ heq; cases h; exact heq
      · cases h
    · cases h
  have e := congrArg (fun l : List AByte => l[i]?) hbs
  simp only [Mem.getBytes, List.getElem?_map, List.getElem?_range hi, Option.map_some] at e
  intro hu; rw [hu] at e; cases e

theorem loadV_ptrCellAt_inv {m : Mem} {ps : PtrSub} {b : BlockId} {off al : Nat} {p : Ptr} {c : Chunk}
    (hc : c = .ptr ∨ c = .fnPtr) (h : ptrCellAt m b off al = some p)
    {b' off' : Nat} {m' : Mem} {v' : Val} (hl : m.LoadV c al (.blk b off ps) b' off' m' v') :
    b' = b ∧ off' = off ∧ m' = m ∧ v' = .ptr p := by
  cases hl with
  | char => rcases hc with hc | hc <;> cases hc
  | wide _ hl₁ hx hp =>
    obtain ⟨rfl, rfl, -⟩ := load_ptrCellAt_inv hc h hl₁
    obtain ⟨blk, hb, -, hw⟩ := ptrCellAt_some h
    cases hp with
    | mk hb' _ _ hex =>
      rw [hb] at hb'; cases hb'
      obtain ⟨i, hi, hu⟩ := hex
      rw [hx] at hi
      exact absurd hu (wholePtr_getBytes_ne_undef hw (by rcases hc with rfl | rfl <;> simpa [Chunk.size] using hi))
  | other _ hl => exact load_ptrCellAt_inv hc h hl

theorem ptrCellAt_nonvol {m : Mem} {b : BlockId} {off al : Nat} {p : Ptr} {blk : Block}
    (h : ptrCellAt m b off al = some p) (hb : m.blocks b = some blk) : blockVolFree blk = true := by
  obtain ⟨blk', hb', hok, -⟩ := ptrCellAt_some h
  rw [hb] at hb'; cases hb'; exact hok.2.2.2.2.2.2.2

theorem cellValAt_storeMem_ne {m : Mem} {b b' : BlockId} {off n n' : Nat} {s : Bool} {al : Nat} {v : Int}
    (hne : b' ≠ b) : cellValAt (storeMem m b n v) b' off n' s al = cellValAt m b' off n' s al := by
  simp only [cellValAt, storeMem_blocks_ne hne]

/-! ### What a read sees of a block -/

/-- What the reads of a block see (`cellVal`, `cellValAt`, and the checks
of array decay and pointer arithmetic): every field but its address,
exposure, lifetime stamps, sharing, owner and `register`-likeness (its
declared type included: `CellOK` asks it to have no `const` bit), and
its address, which `BlkAligned` reads. -/
def blockShape (blk : Block) : Nat × Nat × Bool × BlockKind × (Nat → AByte) × DeclTy × Option Nat :=
  (blk.size, blk.align, blk.alive, blk.kind, blk.contents, blk.ty, blk.addr)

/-- What the reads of block `b` see in memory `m`. -/
def shapeOf (m : Mem) (b : BlockId) :
    Option (Nat × Nat × Bool × BlockKind × (Nat → AByte) × DeclTy × Option Nat) :=
  (m.blocks b).map blockShape

theorem shapeOf_eq {m₁ m : Mem} {b : BlockId} (h : shapeOf m₁ b = shapeOf m b) :
    (m₁.blocks b = none ∧ m.blocks b = none) ∨ ∃ blk₁ blk, m₁.blocks b = some blk₁ ∧ m.blocks b = some blk ∧
      blk₁.size = blk.size ∧ blk₁.align = blk.align ∧ blk₁.alive = blk.alive ∧ blk₁.kind = blk.kind ∧
      blk₁.contents = blk.contents ∧ blk₁.ty = blk.ty := by
  unfold shapeOf at h
  cases h₁ : m₁.blocks b <;> cases h₂ : m.blocks b <;> simp_all [blockShape]

theorem shapeOf_addr {m₁ m : Mem} {b : BlockId} (h : shapeOf m₁ b = shapeOf m b) {blk₁ blk : Block}
    (h₁ : m₁.blocks b = some blk₁) (h₂ : m.blocks b = some blk) : blk₁.addr = blk.addr := by
  simp [shapeOf, h₁, h₂, blockShape] at h; exact h.2.2.2.2.2.2

theorem cellValAt_congr {m₁ m : Mem} {b : BlockId} (h : shapeOf m₁ b = shapeOf m b) (off n : Nat) (s : Bool)
    (al : Nat) : cellValAt m₁ b off n s al = cellValAt m b off n s al := by
  rcases shapeOf_eq h with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, e1, e2, e3, e4, e6, e7⟩
  · simp [cellValAt, h₁, h₂]
  · have hr : ReadOK blk₁ off n al = ReadOK blk off n al := by
      simp [ReadOK, BlkAligned, BlkAligned, Block.isObject, blockVolFree, e1, e2, e3, e4, e7, shapeOf_addr h h₁ h₂]
    have hg : Mem.getBytes blk₁ off n = Mem.getBytes blk off n := by simp [Mem.getBytes, e6]
    simp only [cellValAt, h₁, h₂, hr, hg]

theorem cellVal_congr {m₁ m : Mem} {b : BlockId} (h : shapeOf m₁ b = shapeOf m b) (n : Nat) (s : Bool)
    (al : Nat) : cellVal m₁ b n s al = cellVal m b n s al := by
  rcases shapeOf_eq h with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, e1, e2, e3, e4, e6, e7⟩
  · simp [cellVal, h₁, h₂]
  · have hr : CellOK blk₁ n al = CellOK blk n al := by simp [CellOK, blockConstFree, blockVolFree, e1, e2, e3, e4, e7]
    have hg : Mem.getBytes blk₁ 0 n = Mem.getBytes blk 0 n := by simp [Mem.getBytes, e6]
    simp only [cellVal, h₁, h₂, hr, hg]

theorem ptrCellAt_congr {m₁ m : Mem} {b : BlockId} (h : shapeOf m₁ b = shapeOf m b) (off al : Nat) :
    ptrCellAt m₁ b off al = ptrCellAt m b off al := by
  rcases shapeOf_eq h with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, e1, e2, e3, e4, e6, e7⟩
  · simp [ptrCellAt, h₁, h₂]
  · have hr : ReadOK blk₁ off 8 al = ReadOK blk off 8 al := by
      simp [ReadOK, BlkAligned, BlkAligned, Block.isObject, blockVolFree, e1, e2, e3, e4, e7, shapeOf_addr h h₁ h₂]
    have hg : Mem.getBytes blk₁ off 8 = Mem.getBytes blk off 8 := by simp [Mem.getBytes, e6]
    simp only [ptrCellAt, h₁, h₂, hr, hg]

/-- **Block `blk₁` reads at least as `blk` does**: every field
`blockShape` holds is the same, but an address `blk` lacks `blk₁` may
have (a reveal records one, `Mem.Reveal.fresh`). Every read that
succeeds in `blk` succeeds in `blk₁` with the same result
(`readOK_le`, `cellValAt_le`, `ptrCellAt_le`); `BlkAligned` may hold
in `blk₁` only. -/
def BlockLE (blk blk₁ : Block) : Prop :=
  blk₁.size = blk.size ∧ blk₁.align = blk.align ∧ blk₁.alive = blk.alive ∧ blk₁.kind = blk.kind ∧
    blk₁.contents = blk.contents ∧ blk₁.ty = blk.ty ∧ ∀ a, blk.addr = some a → blk₁.addr = some a

/-- **Block `b` reads in `m₁` at least as in `m`** (`BlockLE`): both
absent, or both present and related. -/
def ShapeLE (m₁ m : Mem) (b : BlockId) : Prop :=
  (m₁.blocks b = none ∧ m.blocks b = none) ∨
    ∃ blk₁ blk, m₁.blocks b = some blk₁ ∧ m.blocks b = some blk ∧ BlockLE blk blk₁

theorem BlockLE.refl (blk : Block) : BlockLE blk blk := ⟨rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => h⟩

theorem BlockLE.trans {a b c : Block} (h₁ : BlockLE a b) (h₂ : BlockLE b c) : BlockLE a c := by
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := h₁
  obtain ⟨f1, f2, f3, f4, f5, f6, f7⟩ := h₂
  exact ⟨f1.trans e1, f2.trans e2, f3.trans e3, f4.trans e4, f5.trans e5, f6.trans e6, fun x h => f7 x (e7 x h)⟩

theorem ShapeLE.of_eq {m₁ m : Mem} {b : BlockId} (h : shapeOf m₁ b = shapeOf m b) : ShapeLE m₁ m b := by
  rcases shapeOf_eq h with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, e1, e2, e3, e4, e6, e7⟩
  · exact .inl ⟨h₁, h₂⟩
  · exact .inr ⟨blk₁, blk, h₁, h₂, e1, e2, e3, e4, e6, e7, fun a ha => by rw [shapeOf_addr h h₁ h₂]; exact ha⟩

theorem ShapeLE.refl (m : Mem) (b : BlockId) : ShapeLE m m b := .of_eq rfl

theorem ShapeLE.trans {m₂ m₁ m : Mem} {b : BlockId} (h₁ : ShapeLE m₂ m₁ b) (h₂ : ShapeLE m₁ m b) :
    ShapeLE m₂ m b := by
  rcases h₁ with ⟨a1, a2⟩ | ⟨x₂, x₁, a1, a2, hx⟩ <;> rcases h₂ with ⟨c1, c2⟩ | ⟨y₁, y, c1, c2, hy⟩
  · exact .inl ⟨a1, c2⟩
  · rw [a2] at c1; cases c1
  · rw [a2] at c1; cases c1
  · rw [a2] at c1; cases c1; exact .inr ⟨x₂, y, a1, c2, hy.trans hx⟩

theorem ShapeLE.blocks_none {m₁ m : Mem} {b : BlockId} (h : ShapeLE m₁ m b) : m₁.blocks b = none ↔ m.blocks b = none := by
  rcases h with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, -⟩ <;> simp [*]

/-- The fields of `ShapeLE` but the address, as `shapeOf_eq` gives them. -/
theorem ShapeLE.core {m₁ m : Mem} {b : BlockId} (h : ShapeLE m₁ m b) :
    (m₁.blocks b = none ∧ m.blocks b = none) ∨ ∃ blk₁ blk, m₁.blocks b = some blk₁ ∧ m.blocks b = some blk ∧
      blk₁.size = blk.size ∧ blk₁.align = blk.align ∧ blk₁.alive = blk.alive ∧ blk₁.kind = blk.kind ∧
      blk₁.contents = blk.contents ∧ blk₁.ty = blk.ty := by
  rcases h with h | ⟨blk₁, blk, h₁, h₂, e1, e2, e3, e4, e5, e6, -⟩
  · exact .inl h
  · exact .inr ⟨blk₁, blk, h₁, h₂, e1, e2, e3, e4, e5, e6⟩

/-- An address block `b` has in `m` it has in `m₁`. -/
theorem ShapeLE.addr {m₁ m : Mem} {b : BlockId} (h : ShapeLE m₁ m b) {blk₁ blk : Block}
    (h₁ : m₁.blocks b = some blk₁) (h₂ : m.blocks b = some blk) : ∀ a, blk.addr = some a → blk₁.addr = some a := by
  rcases h with ⟨h, -⟩ | ⟨x₁, x, g₁, g₂, -, -, -, -, -, -, e⟩
  · rw [h] at h₁; cases h₁
  · rw [h₁] at g₁; cases g₁; rw [h₂] at g₂; cases g₂; exact e

theorem readOK_le {blk blk₁ : Block} (h : BlockLE blk blk₁) {off n al : Nat} (hr : ReadOK blk off n al) :
    ReadOK blk₁ off n al := by
  obtain ⟨e1, e2, e3, e4, -, e6, e7⟩ := h
  obtain ⟨r1, r2, r3, r4, r5, r6, r7, r8⟩ := hr
  refine ⟨r1, by rw [e3]; exact r2, by simpa [Block.isObject, e4] using r3, by rw [e1]; exact r4, ?_, r6, r7,
    by simpa [blockVolFree, e6] using r8⟩
  rcases r5 with r5 | ⟨a, ha, r5⟩
  · exact .inl (by rw [e2]; exact r5)
  · exact .inr ⟨a, e7 a ha, r5⟩

theorem cellValAt_le {m₁ m : Mem} {b : BlockId} (h : ShapeLE m₁ m b) {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (hv : cellValAt m b off n s al = some v) : cellValAt m₁ b off n s al = some v := by
  obtain ⟨blk, ints, hb, hok, hi, rfl⟩ := cellValAt_some hv
  rcases h with ⟨-, h₂⟩ | ⟨blk₁, blk', h₁, h₂, hle⟩
  · rw [hb] at h₂; cases h₂
  · rw [hb] at h₂; cases h₂
    have hg : Mem.getBytes blk₁ off n = Mem.getBytes blk off n := by simp [Mem.getBytes, hle.2.2.2.2.1]
    simp [cellValAt, h₁, readOK_le hle hok, hg, hi]

theorem ptrCellAt_le {m₁ m : Mem} {b : BlockId} (h : ShapeLE m₁ m b) {off al : Nat} {q : Ptr}
    (hv : ptrCellAt m b off al = some q) : ptrCellAt m₁ b off al = some q := by
  unfold ptrCellAt at hv ⊢
  rcases h with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, hle⟩
  · simp [h₂] at hv
  · simp only [h₂] at hv; simp only [h₁]
    split at hv
    · rename_i hok
      have hg : Mem.getBytes blk₁ off 8 = Mem.getBytes blk off 8 := by simp [Mem.getBytes, hle.2.2.2.2.1]
      simp only [readOK_le hle hok, ↓reduceIte, hg]; exact hv
    · cases hv

theorem cellVal_le {m₁ m : Mem} {b : BlockId} (h : ShapeLE m₁ m b) (n : Nat) (s : Bool) (al : Nat) :
    cellVal m₁ b n s al = cellVal m b n s al := by
  rcases h with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, e1, e2, e3, e4, e6, e7, -⟩
  · simp [cellVal, h₁, h₂]
  · have hr : CellOK blk₁ n al = CellOK blk n al := by simp [CellOK, blockConstFree, blockVolFree, e1, e2, e3, e4, e7]
    have hg : Mem.getBytes blk₁ 0 n = Mem.getBytes blk 0 n := by simp [Mem.getBytes, e6]
    simp only [cellVal, h₁, h₂, hr, hg]

theorem shapeLE_reveal {m m' : Mem} {b a : Nat} (h : m.Reveal b m' a) (b' : BlockId) : ShapeLE m' m b' := by
  cases h with
  | known => exact .refl _ _
  | @fresh blk _ hb _ hn _ =>
    by_cases hbb : b' = b
    · subst hbb
      exact .inr ⟨{ blk with addr := some a }, blk, by simp [Mem.update], hb, rfl, rfl, rfl, rfl, rfl, rfl, by simp [hn]⟩
    · exact .of_eq (by simp [shapeOf, Mem.update, hbb])

theorem shapeLE_revealDead {m m' : Mem} {p : Ptr} (h : m.RevealDead p m') (b' : BlockId) : ShapeLE m' m b' := by
  cases h with
  | @fresh b _ _ blk a' hb _ hn _ =>
    by_cases hbb : b' = b
    · subst hbb
      exact .inr ⟨{ blk with addr := some a' }, blk, by simp [Mem.update], hb, rfl, rfl, rfl, rfl, rfl, rfl, by simp [hn]⟩
    · exact .of_eq (by simp [shapeOf, Mem.update, hbb])
  | _ => exact .refl _ _

/-- **Revealing addresses keeps every read** (`ShapeLE`: the raw
contents are kept, a reveal changes how a fragment decodes, through
`Mem.intByte`, not the stored byte; a recorded address may make a block
aligned, `BlkAligned`, so a read may succeed only after it). -/
theorem shapeLE_revealMore {m m' : Mem} (h : Mem.RevealMore m m') (b : BlockId) : ShapeLE m' m b := by
  induction h with
  | refl => exact .refl _ _
  | step hr _ ih => exact ih.trans (shapeLE_reveal hr b)
  | dead hr _ ih => exact ih.trans (shapeLE_revealDead hr b)

theorem shapeOf_of_blocks {m₁ m : Mem} {b : BlockId} (h : m₁.blocks b = m.blocks b) : shapeOf m₁ b = shapeOf m b := by
  simp [shapeOf, h]

/-! ### The integer a store leaves -/

/-- The integer `v` as an integer of `n` bytes, signed or not: its
value modulo `2 ^ (8 * n)`, in the type's range. -/
def wrapInt (s : Bool) (n : Nat) (v : Int) : Int :=
  if s then (BitVec.ofInt (8 * n) v).toInt else (BitVec.ofInt (8 * n) v).toNat

theorem byte_toNat {w : Nat} (x : BitVec w) (i : Nat) :
    (x.extractLsb' (8 * i) 8).toNat = x.toNat / 2 ^ (8 * i) % 256 := by
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

theorem pow_bytes_succ (n : Nat) : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
  rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]

theorem natOfBytes_ofBV (n : Nat) (x : BitVec (8 * n)) :
    natOfBytes ((List.range n).map fun i => x.extractLsb' (8 * i) 8) = x.toNat := by
  induction n with
  | zero => have := x.isLt; simp [natOfBytes] at this ⊢; omega
  | succ n ih =>
    have key : ((List.range (n + 1)).map fun i => x.extractLsb' (8 * i) 8) =
        x.extractLsb' 0 8 :: (List.range n).map fun i =>
          (BitVec.ofNat (8 * n) (x.toNat / 256)).extractLsb' (8 * i) 8 := by
      simp only [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, List.cons.injEq, true_and]
      apply List.map_congr_left
      intro i _
      apply BitVec.eq_of_toNat_eq
      simp only [Function.comp, byte_toNat]
      rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, BitVec.toNat_ofNat]
      have hx := x.isLt
      have := pow_bytes_succ n
      have : x.toNat / 256 < 2 ^ (8 * n) := by omega
      rw [Nat.mod_eq_of_lt this]
    rw [key]
    simp only [natOfBytes]
    rw [ih]
    have h0 := byte_toNat x 0
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
    rw [h0, BitVec.toNat_ofNat]
    have hx := x.isLt
    have := pow_bytes_succ n
    have : x.toNat / 256 < 2 ^ (8 * n) := by omega
    rw [Nat.mod_eq_of_lt this]; omega

/-- **The bytes of an integer read back as the integer wrapped.** -/
theorem intOfBytes_bytesOfInt (s : Bool) (n : Nat) (v : Int) :
    intOfBytes s (bytesOfInt n v) = wrapInt s n v := by
  have hl : (bytesOfInt n v).length = n := by simp [bytesOfInt]
  have hn : natOfBytes (bytesOfInt n v) = (BitVec.ofInt (8 * n) v).toNat := natOfBytes_ofBV n _
  unfold intOfBytes wrapInt
  rw [hl, hn]
  cases s
  · rfl
  · show (BitVec.ofNat (8 * n) (BitVec.ofInt (8 * n) v).toNat).toInt = (BitVec.ofInt (8 * n) v).toInt
    rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- An integer in its type's range is its own wrap. -/
theorem wrapInt_signed {n : Nat} {v : Int} (h1 : -2 ^ (8 * n - 1) ≤ v) (h2 : v < 2 ^ (8 * n - 1)) (hn : 0 < n) :
    wrapInt true n v = v := by
  unfold wrapInt
  simp only [ite_true]
  rw [BitVec.toInt_ofInt]
  have e : (2:Int) ^ (8 * n) = 2 * 2 ^ (8 * n - 1) := by
    rw [← Int.pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le
  · push_cast; rw [e]; omega
  · push_cast; rw [e]; omega

/-- The integer the cell holds after a store of `v`. -/
theorem cellVal_storeMem' {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat}
    (h : CellAt m b n al) (v' : Int) :
    cellVal (storeMem m b n v') b n s al = some (wrapInt s n v') := by
  rw [cellVal_storeMem h, intOfBytes_bytesOfInt]

theorem cellAt_storeMem {m : Mem} {b : BlockId} {n al' : Nat} {v : Int} (h : CellAt m b n al') :
    CellAt (storeMem m b n v) b n al' := by
  obtain ⟨blk, hb, hok⟩ := h
  exact ⟨Mem.setBytes blk 0 ((bytesOfInt n v).map VerifiedCC.C.AByte.int), by simp [storeMem, hb, Mem.update],
    by simpa [CellOK, Mem.setBytes, blockConstFree, blockVolFree] using hok⟩

theorem cellAt_storeMem_ne {m : Mem} {b b' : BlockId} {n n' al' : Nat} {v : Int} (hne : b' ≠ b)
    (h : CellAt m b' n' al') : CellAt (storeMem m b n v) b' n' al' := by
  obtain ⟨blk, hb, hok⟩ := h
  exact ⟨blk, by rw [storeMem_blocks_ne hne, hb], hok⟩

theorem cellAt_reveal {m m' : Mem} {b₀ a : Nat} (h : m.Reveal b₀ m' a) {b : BlockId} {n al : Nat}
    (hc : CellAt m b n al) : CellAt m' b n al := by
  obtain ⟨blk, hb, hok⟩ := hc
  cases h with
  | known => exact ⟨blk, hb, hok⟩
  | fresh hb' _ _ _ =>
    by_cases hbb : b = b₀
    · subst hbb; rw [hb] at hb'; cases hb'
      exact ⟨{ blk with addr := some a }, by simp [Mem.update], by simpa [CellOK, blockConstFree, blockVolFree] using hok⟩
    · exact ⟨blk, by simp [Mem.update, hbb, hb], hok⟩

theorem cellAt_revealDead {m m' : Mem} {p : Ptr} (h : m.RevealDead p m') {b : BlockId} {n al : Nat}
    (hc : CellAt m b n al) : CellAt m' b n al := by
  obtain ⟨blk, hb, hok⟩ := hc
  cases h with
  | @fresh b₀ _ _ _ a hb' _ _ _ =>
    by_cases hbb : b = b₀
    · subst hbb; rw [hb] at hb'; cases hb'
      exact ⟨{ blk with addr := some a }, by simp [Mem.update], by simpa [CellOK, blockConstFree, blockVolFree] using hok⟩
    · exact ⟨blk, by simp [Mem.update, hbb, hb], hok⟩
  | _ => exact ⟨blk, hb, hok⟩

theorem cellAt_revealMore {m m' : Mem} (h : Mem.RevealMore m m') {b : BlockId} {n al : Nat} (hc : CellAt m b n al) :
    CellAt m' b n al := by
  induction h with
  | refl => exact hc
  | step hr _ ih => exact ih (cellAt_reveal hr hc)
  | dead hr _ ih => exact ih (cellAt_revealDead hr hc)

/-- **A cell's bytes put back**: storing the old bytes again restores
the memory. -/
theorem storeMem_revert {m : Mem} {b : BlockId} {n : Nat} {v : Int} {blk : Block} (hb : m.blocks b = some blk) :
    (storeMem m b n v).update b (Mem.setBytes (Mem.setBytes blk 0 ((bytesOfInt n v).map VerifiedCC.C.AByte.int)) 0
      (Mem.getBytes blk 0 n)) = m := by
  have hl : ((bytesOfInt n v).map VerifiedCC.C.AByte.int).length = n := by simp [bytesOfInt]
  have hblk : Mem.setBytes (Mem.setBytes blk 0 ((bytesOfInt n v).map VerifiedCC.C.AByte.int)) 0
      (Mem.getBytes blk 0 n) = blk := by
    cases blk
    simp only [Mem.setBytes, Block.mk.injEq, and_true, true_and]
    funext j
    simp only [hl, Mem.getBytes, List.length_map, List.length_range]
    split
    · rename_i hj
      have hj2 : j < n := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_range hj2]
    · rfl
  simp only [storeMem, hb, Mem.update, hblk]
  cases m
  simp only [Mem.mk.injEq, and_true]
  funext b'
  split
  · subst b'; exact hb.symm
  · rfl

/-- **An initialisation of a cell**, as a store. -/
theorem initialise_cell {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat} (h : CellAt m b n al) (v : Int) :
    m.Initialise (.int n s) al (.blk b 0 .whole) (.int v) b 0 (storeMem m b n v) := by
  obtain ⟨blk, hb, hok⟩ := h
  have := Mem.Initialise.mk (c := .int n s) (v := .int v) (p := .blk b 0 .whole) (resolve_cell hb hok) hb (encode_int n s v)
  simpa [storeMem, hb, Mem.commit] using this

theorem initialise_cell_inv {m : Mem} {b : BlockId} {n : Nat} {s : Bool} {al : Nat} (h : CellAt m b n al) {x : Int}
    {b' off : Nat} {m' : Mem} (hs : m.Initialise (.int n s) al (.blk b 0 .whole) (.int x) b' off m') :
    m' = storeMem m b n x := by
  obtain ⟨blk, hb, hok⟩ := h
  cases hs with
  | mk hr hb' he =>
    obtain ⟨rfl, rfl⟩ := resolve_blk_inv hr
    rw [hb] at hb'; cases hb'
    simp [Mem.encode] at he
    subst he
    simp [storeMem, hb, Mem.commit]

/-! ### Allocation -/

theorem cellAt_alloc {m : Mem} {size align : Nat} {ty : DeclTy} {owner : Owner} {rl : Bool} {n al : Nat} (hn : 0 < n)
    (hsz : n ≤ size) (hal : al ∣ align) (hal0 : 0 < al) (hvty : tyVolFree ty = true) (hty : tyConstFree ty = true) :
    CellAt (m.alloc size align ty (.object true) owner rl).1 m.next n al :=
  ⟨{ size, align, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := m.clock,
      died := none, kind := .object true, owner, regLike := rl, ty },
    by simp [Mem.alloc, Mem.update], hn, rfl, rfl, hsz, hal, hal0, hvty, hty⟩

theorem alloc_blocks_ne {m : Mem} {size align : Nat} {ty : DeclTy} {kind : BlockKind} {owner : Owner}
    {rl : Bool} {b : BlockId} (hb : b ≠ m.next) : (m.alloc size align ty kind owner rl).1.blocks b = m.blocks b := by
  simp [Mem.alloc, Mem.update, hb]

theorem cellVal_alloc_ne {m : Mem} {size align : Nat} {ty : DeclTy} {kind : BlockKind} {owner : Owner}
    {rl : Bool} {b : BlockId} (hb : b ≠ m.next) (n : Nat) (s : Bool) (al : Nat) :
    cellVal (m.alloc size align ty kind owner rl).1 b n s al = cellVal m b n s al := by
  simp only [cellVal, alloc_blocks_ne hb]

theorem alloc_next {m : Mem} {size align : Nat} {ty : DeclTy} {kind : BlockKind} {owner : Owner}
    {rl : Bool} : (m.alloc size align ty kind owner rl).1.next = m.next + 1 := rfl

theorem alloc_id {m : Mem} {size align : Nat} {ty : DeclTy} {kind : BlockKind} {owner : Owner}
    {rl : Bool} : (m.alloc size align ty kind owner rl).2 = m.next := rfl

theorem storeMem_next {m : Mem} {b : BlockId} {n : Nat} {v : Int} : (storeMem m b n v).next = m.next := by
  unfold storeMem; split <;> rfl


/-! ### Placements -/

/-- `storeMem` changes only a block's contents. -/
theorem storeMem_shape {m : Mem} {b b' : BlockId} {n : Nat} {v : Int} {blk' : Block}
    (h : (storeMem m b n v).blocks b' = some blk') :
    ∃ blk, m.blocks b' = some blk ∧ blk'.size = blk.size ∧ blk'.align = blk.align ∧ blk'.addr = blk.addr := by
  by_cases hb : b' = b
  · subst hb
    unfold storeMem at h
    split at h
    · rename_i blk hblk
      simp [Mem.update] at h
      subst h
      exact ⟨blk, hblk, rfl, rfl, rfl⟩
    · exact ⟨blk', h, rfl, rfl, rfl⟩
  · rw [storeMem_blocks_ne hb] at h
    exact ⟨blk', h, rfl, rfl, rfl⟩

theorem storeMem_constraints {m : Mem} {b : BlockId} {n : Nat} {v : Int} :
    (storeMem m b n v).constraints = m.constraints := by
  unfold storeMem; split <;> rfl

/-- **A spread placement**: when every block is below `m.next`, has no
fixed address, and fits in `K` bytes at an alignment dividing `K`, and
`m` records no placement constraints, then placing block `b` at
`K * (b + 1)` is consistent. -/
theorem consistent_spread {m : Mem} {K : Nat} (hK : 0 < K)
    (hb : ∀ b blk, m.blocks b = some blk →
      b < m.next ∧ blk.addr = none ∧ 0 < blk.align ∧ K % blk.align = 0 ∧ blk.size ≤ K)
    (hc : m.constraints = []) (hfit : K * (m.next + 1) ≤ Mem.addrBound) :
    Mem.Consistent m (fun b => K * (b + 1)) := by
  have hmono : ∀ x y, x ≤ y → K * x ≤ K * y := fun x y h => Nat.mul_le_mul_left K h
  refine ⟨fun b blk h => ?_, fun b b' blk blk' hne h h' _ _ => ?_, fun c hc' => by simp [hc] at hc'⟩
  · obtain ⟨hlt, ha, hal, hK', hs⟩ := hb b blk h
    have h0 : K * (b + 1) % blk.align = 0 := by
      rw [Nat.mul_mod, hK']; simp
    have h1 : 0 < K * (b + 1) := Nat.mul_pos hK (by omega)
    have h2 : K * (b + 1) + blk.size ≤ Mem.addrBound := by
      have := hmono (b + 2) (m.next + 1) (Nat.succ_le_succ hlt)
      simp only [Nat.mul_add, Nat.mul_one] at this hfit ⊢; omega
    have h3 : ∀ a, blk.addr = some a → K * (b + 1) = a := by simp [ha]
    exact Block.placed_of_le h0 h1 h2 h3
  · obtain ⟨-, -, -, -, hs⟩ := hb b blk h
    obtain ⟨-, -, -, -, hs'⟩ := hb b' blk' h'
    rcases Nat.lt_or_gt_of_ne hne with hl | hl
    · have := hmono (b + 2) (b' + 1) (by omega)
      simp only [Nat.mul_add, Nat.mul_one] at this ⊢; left; omega
    · have := hmono (b' + 2) (b + 1) (by omega)
      simp only [Nat.mul_add, Nat.mul_one] at this ⊢; right; omega


/-! ### A declaration with no initialiser -/

/-- `m'` is `m`, or `m` with the first `n` bytes of block `b` (the
object's size), live and at least that large, made indeterminate: exactly
what reaching `int x;` may do to `x`'s block (`Step.initS`,
`Step.initIndet`). -/
def ResetOf (m : Mem) (b : BlockId) (n : Nat) (m' : Mem) : Prop :=
  m' = m ∨ ∃ blk, m.blocks b = some blk ∧ blk.alive ∧ n ≤ blk.size ∧
    m' = m.update b (Mem.setBytes blk 0 (List.replicate n .undef))

theorem resetOf_blocks_ne {m m' : Mem} {b b' : BlockId} {n : Nat} (h : ResetOf m b n m') (hne : b' ≠ b) :
    m'.blocks b' = m.blocks b' := by
  rcases h with rfl | ⟨blk, -, -, -, rfl⟩
  · rfl
  · simp [Mem.update, hne]

theorem resetOf_cellVal_ne {m m' : Mem} {b b' : BlockId} {n₀ : Nat} (h : ResetOf m b n₀ m') (hne : b' ≠ b) (n : Nat)
    (s : Bool)
    (al : Nat) : cellVal m' b' n s al = cellVal m b' n s al := by
  simp only [cellVal, resetOf_blocks_ne h hne]

theorem resetOf_cellAt {m m' : Mem} {b b' : BlockId} {n' n al : Nat} (h : ResetOf m b n' m')
    (hc : CellAt m b' n al) : CellAt m' b' n al := by
  by_cases hne : b' = b
  · subst hne
    rcases h with rfl | ⟨blk, hb, -, -, rfl⟩
    · exact hc
    · obtain ⟨blk', hb', hok⟩ := hc
      rw [hb] at hb'; cases hb'
      exact ⟨Mem.setBytes blk 0 (List.replicate n' .undef), by simp [Mem.update], by simpa [CellOK, Mem.setBytes, blockConstFree, blockVolFree] using hok⟩
  · obtain ⟨blk', hb', hok⟩ := hc
    exact ⟨blk', by rw [resetOf_blocks_ne h hne, hb'], hok⟩

theorem resetOf_next {m m' : Mem} {b : BlockId} {n : Nat} (h : ResetOf m b n m') : m'.next = m.next := by
  rcases h with rfl | ⟨blk, -, -, -, rfl⟩ <;> rfl

end VerifiedCC.Logic
