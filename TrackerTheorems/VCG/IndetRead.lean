/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.CallAsgL
import TrackerTheorems.VCG.ReachStore
import VerifiedCCLogic.AssignAgg

/-!
# `lhs = src` reading a possibly indeterminate integer cell

The pure engine reads an integer object only when its bytes are integer
bytes (`pureVal`, `cellValAt`). nauty.c:884, `canoncode[i] = firstcode[i]`
with `i = 0`, reads a `short` of a malloc'd array that was never written:
its bytes are `.undef`. The lvalue conversion's read (`Red.load`,
`Mem.LoadV`) is then `LoadV.wide`: each indeterminate byte of an object
that is not `register`-like is given an unspecified byte, chosen and
written back (`Mem.PickAt`), and the bytes are read as `Load` reads them
(C17 6.2.6.1p5, 3.19.3). With no `.undef` byte the read is `LoadV.other`,
the bytes as they are.

`IndCell` says `src` locates an integer cell, read with a wide chunk
(`1 < n`), whose block is not `register`-like and whose bytes are each an
integer byte or `.undef`. `CellPick blk off n ys` says the bytes `ys`
keep each integer byte of the cell and give each `.undef` one any byte.
Each outcome `LoadV` allows is among these (`loadV_indBlk_inv`): the
memory with `ys` written back at the cell (`setMem m b off (ys.map .int)`,
`m` itself when no byte is `.undef`, `setMem_getBytes_self`), and the
value `intOfBytes s ys`, no more than what the read decodes. The rules
ask their continuation for every such `ys`.

* `reach_asgIndL`, `reach_asgIndLStmt`: `lhs = src` for a place `lhs`
  (`AsgPlace`), in any `NotAsm` context and as a statement. The operands
  are unsequenced (C17 6.5.16p3), so `lhs` may be partly evaluated before
  the read and the rest after it, in the memory with the bytes picked:
  as `reach_asgCallGL`, `lhs` is the same place there (`hlvR`) with the
  same values of its subexpressions (`hagR`).
* `reach_vcg_asgIndStmt`: over the frame, the pick and the store both
  into blocks no slot of the frame but an object slot's (as
  `reach_vcg_assignAt`).

Limits: a one-byte read (`LoadV.char`, `LoadChar.pick`) is not covered
(`IndCell.wide`); nor is a cell holding pointer fragments, or an object
that is `register`-like (whose indeterminate read is `mixed`, `c17-2`).
The cell's location is a premise (`IndCell.loc`), not computed here. At
nauty.c:884, canoncode and firstcode are static heap pointers, so the
IndCell.loc premise is discharged through the static-cell/view work
(tracker row ft-G1, afc3).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### The cell and its picks -/

/-- **The bytes a read of a possibly indeterminate integer cell leaves**
(`Mem.LoadV`: `wide`'s `PickAt`, or `other` when no byte is `.undef`):
`ys` has the cell's `n` bytes, each integer byte of the cell kept, each
`.undef` one any byte (C17 6.2.6.1p5, 3.19.3). Each outcome `LoadV`
allows is among these (`loadV_indBlk_inv`). -/
def CellPick (blk : Block) (off n : Nat) (ys : List (BitVec 8)) : Prop :=
  ys.length = n ∧ ∀ i x, i < n → blk.contents (off + i) = .int x → ys[i]? = some x

/-- **A possibly indeterminate integer cell read by `src`**: `src` (a
non-volatile integer lvalue, `intTy`) locates offset `off` of block `b`, read with a
wide chunk `.int n s` (`1 < n`) at `al`; the block `blk` reads the bytes
(`ReadOK`), is not `register`-like, and each of its bytes there is an
integer byte or `.undef`. -/
structure IndCell (X : Ctx) (m : Mem) (src : Ast.Expr) (b : BlockId) (blk : Block) (off n : Nat) (s : Bool)
    (al : Nat) : Prop where
  loc : locVal X m src = some (.blk b off .whole)
  vol : volFree X src = true
  acc : accessOf X.L.target (X.L.enums X.act.unit) src.ty = some (.int n s, al)
  ity : intTy src.ty = true
  wide : 1 < n
  blkAt : m.blocks b = some blk
  read : ReadOK blk off n al
  reg : blk.regLike = false
  bytes : ∀ i, i < n → blk.contents (off + i) = .undef ∨ ∃ x, blk.contents (off + i) = .int x

/-- The bytes of a cell, each an integer byte or `.undef`. -/
def IntOrUndef (bs : List AByte) : Prop := ∀ x ∈ bs, x = .undef ∨ ∃ v, x = .int v

theorem intOrUndef_getBytes {blk : Block} {off n : Nat}
    (h : ∀ i, i < n → blk.contents (off + i) = .undef ∨ ∃ x, blk.contents (off + i) = .int x) :
    IntOrUndef (getBytes blk off n) := by
  intro x hx
  simp only [getBytes, List.mem_map, List.mem_range] at hx
  obtain ⟨i, hi, rfl⟩ := hx
  exact h i hi

/-- Bytes with no pointer fragment expose nothing. -/
theorem exposeFrags_intOrUndef (m : Mem) {bs : List AByte} (h : IntOrUndef bs) : ExposeFrags m bs m := by
  induction bs with
  | nil => exact .nil
  | cons x bs ih =>
    refine .other ?_ (ih fun y hy => h y (List.mem_cons_of_mem _ hy))
    intro p i e
    rcases h x (List.mem_cons_self) with h' | ⟨v, h'⟩ <;> rw [h'] at e <;> cases e

theorem exposeFrags_intOrUndef_inv {m m' : Mem} {bs : List AByte} (h : IntOrUndef bs) (he : ExposeFrags m bs m') :
    m' = m := by
  induction bs generalizing m with
  | nil => cases he; rfl
  | cons x bs ih =>
    cases he with
    | fragLive => rcases h _ List.mem_cons_self with h' | ⟨v, h'⟩ <;> cases h'
    | fragDead => rcases h _ List.mem_cons_self with h' | ⟨v, h'⟩ <;> cases h'
    | other _ he' => exact ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) he'

theorem intBytes_intOrUndef {m : Mem} {bs : List AByte} (h : IntOrUndef bs) : m.intBytes bs = intsOf bs := by
  induction bs with
  | nil => rfl
  | cons x bs ih =>
    have ih' := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    rcases h x List.mem_cons_self with rfl | ⟨v, rfl⟩
    · simp [Mem.intBytes, intByte, intsOf]
    · simp only [Mem.intBytes, List.mapM_cons, intByte, intsOf] at ih' ⊢
      rw [ih']; cases intsOf bs <;> rfl

theorem intsOf_map_int (ys : List (BitVec 8)) : intsOf (ys.map AByte.int) = some ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih => simp [intsOf, ih]

theorem intOrUndef_map_int (ys : List (BitVec 8)) : IntOrUndef (ys.map AByte.int) := by
  intro x hx
  simp only [List.mem_map] at hx
  obtain ⟨v, -, rfl⟩ := hx
  exact .inr ⟨v, rfl⟩

theorem intsOf_eq_some {bs : List AByte} {ys : List (BitVec 8)} (h : intsOf bs = some ys) : bs = ys.map AByte.int := by
  induction bs generalizing ys with
  | nil => simp [intsOf] at h; simp [h]
  | cons x bs ih =>
    cases x <;> simp [intsOf] at h
    obtain ⟨zs, h1, rfl⟩ := h
    simp [ih h1]

/-- `fillUndef` of integer-or-undef bytes with as many picked bytes: integer
bytes, each integer byte kept. -/
theorem fillUndef_intOrUndef {bs : List AByte} (h : IntOrUndef bs) {xs : List (BitVec 8)}
    (hl : xs.length = bs.length) :
    ∃ ys : List (BitVec 8), fillUndef bs xs = ys.map AByte.int ∧ ys.length = bs.length ∧
      ∀ (i : Nat) (x : BitVec 8), bs[i]? = some (AByte.int x) → ys[i]? = some x := by
  induction bs generalizing xs with
  | nil => exact ⟨[], by cases xs <;> rfl, rfl, by simp⟩
  | cons b bs ih =>
    obtain ⟨x₀, xs, rfl⟩ : ∃ x₀ xs', xs = x₀ :: xs' := by
      cases xs with
      | nil => simp at hl
      | cons x₀ xs' => exact ⟨x₀, xs', rfl⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    obtain ⟨ys, hy, hyl, hyk⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hl
    rcases h b List.mem_cons_self with rfl | ⟨v, rfl⟩
    · refine ⟨x₀ :: ys, by simp [fillUndef, hy], by simp [hyl], ?_⟩
      intro i x hi
      cases i with
      | zero => simp at hi
      | succ i => simpa using hyk i x (by simpa using hi)
    · refine ⟨v :: ys, by simp [fillUndef, hy], by simp [hyl], ?_⟩
      intro i x hi
      cases i with
      | zero => simp at hi ⊢; exact hi
      | succ i => simpa using hyk i x (by simpa using hi)

theorem cellPick_of_getBytes {blk : Block} {off n : Nat} {ys : List (BitVec 8)} (hl : ys.length = n)
    (hk : ∀ (i : Nat) (x : BitVec 8), (getBytes blk off n)[i]? = some (AByte.int x) → ys[i]? = some x) : CellPick blk off n ys :=
  ⟨hl, fun i x hi hx => hk i x (by simp [getBytes, hi, hx])⟩

/-- Writing back the bytes a block already holds changes nothing. -/
theorem setBytes_getBytes_self (blk : Block) (off n : Nat) : setBytes blk off (getBytes blk off n) = blk := by
  cases blk
  simp only [setBytes, Block.mk.injEq, and_true, true_and]
  funext j
  split
  · rename_i hj
    simp only [getBytes, List.length_map, List.length_range] at hj
    have : j - off < n := by omega
    simp [getBytes, List.getD_eq_getElem?_getD, this, show off + (j - off) = j by omega]
  · rfl

/-- **The memory with a cell's own bytes written back is the memory.** -/
theorem setMem_getBytes_self {m : Mem} {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off n : Nat) :
    setMem m b off (getBytes blk off n) = m := by
  simp only [setMem, hb, setBytes_getBytes_self]
  cases m
  simp only [Mem.update, Mem.mk.injEq, and_true]
  funext b'
  by_cases e : b' = b
  · subst e; simp; exact hb.symm
  · simp [e]

/-! ### The read -/

section
variable {m : Mem} {b : BlockId} {blk : Block} {off n : Nat} {s : Bool} {al : Nat}

/-- The facts of the cell's block a read needs. -/
structure IndBlk (m : Mem) (b : BlockId) (blk : Block) (off n al : Nat) : Prop where
  blkAt : m.blocks b = some blk
  read : ReadOK blk off n al
  reg : blk.regLike = false
  bytes : IntOrUndef (getBytes blk off n)

theorem IndCell.indBlk {X : Ctx} {src : Ast.Expr} (h : IndCell X m src b blk off n s al) : IndBlk m b blk off n al :=
  ⟨h.blkAt, h.read, h.reg, intOrUndef_getBytes h.bytes⟩

/-- **The read of the cell**, before any pick: the bytes decode, as an
integer if none is `.undef`, else as a partly indeterminate value. -/
theorem load_indBlk (h : IndBlk m b blk off n al) (hn : 1 < n) :
    ∃ v, m.Load (.int n s) al (.blk b off .whole) b off m v ∧
      ((∃ ys, intsOf (getBytes blk off n) = some ys ∧ v = .int (intOfBytes s ys)) ∨
        (intsOf (getBytes blk off n) = none ∧ v.Indet)) := by
  have hi := intBytes_intOrUndef (m := m) h.bytes
  cases hy : intsOf (getBytes blk off n) with
  | some ys =>
    refine ⟨_, .mk (resolve_at h.blkAt h.read) h.blkAt ?_, .inl ⟨ys, rfl, rfl⟩⟩
    simpa [Chunk.size] using Decode.int (n := n) (s := s) (exposeFrags_intOrUndef m h.bytes) (hi.trans hy)
  | none =>
    have hd := Decode.indet (m := m) (c := .int n s) (by simp) (by simp) (exposeFrags_intOrUndef m h.bytes)
      (hi.trans hy)
    refine ⟨_, .mk (resolve_at h.blkAt h.read) h.blkAt (by simpa [Chunk.size] using hd), .inr ⟨rfl, ?_⟩⟩
    have : (Chunk.int n s).isByte = false := by simp [Chunk.isByte, Chunk.size]; omega
    rw [this]; simp [Val.Indet]

/-- A `Load` of the cell: its location, the memory unchanged, and the
bytes decoded. -/
theorem load_indBlk_inv (h : IndBlk m b blk off n al) {b' off' : Nat} {m' : Mem} {v : Val}
    (hl : m.Load (.int n s) al (.blk b off .whole) b' off' m' v) :
    b' = b ∧ off' = off ∧ m' = m ∧
      ((∃ ys, intsOf (getBytes blk off n) = some ys ∧ v = .int (intOfBytes s ys)) ∨
        (intsOf (getBytes blk off n) = none ∧ v.Indet)) := by
  cases hl with
  | mk hr hb hd =>
    obtain ⟨rfl, rfl⟩ := resolve_at_inv hr
    rw [h.blkAt] at hb; cases hb
    simp only [commit_blk, Chunk.size] at hd
    have hi := intBytes_intOrUndef (m := m) h.bytes
    cases hd with
    | int he hbs =>
      obtain rfl := exposeFrags_intOrUndef_inv h.bytes he
      rw [hi] at hbs
      exact ⟨rfl, rfl, rfl, .inl ⟨_, hbs, rfl⟩⟩
    | indet _ _ he hbs =>
      obtain rfl := exposeFrags_intOrUndef_inv h.bytes he
      rw [hi] at hbs
      refine ⟨rfl, rfl, rfl, .inr ⟨hbs, ?_⟩⟩
      split <;> simp [Val.Indet]

/-- The bytes are not all integer bytes: one is `.undef`. -/
theorem exists_undef_of_intsOf_none {bs : List AByte} (h : IntOrUndef bs) (hn : intsOf bs = none) :
    ∃ i, i < bs.length ∧ bs[i]? = some .undef := by
  induction bs with
  | nil => simp [intsOf] at hn
  | cons x bs ih =>
    rcases h x List.mem_cons_self with rfl | ⟨v, rfl⟩
    · exact ⟨0, by simp, rfl⟩
    · simp only [intsOf, Option.map_eq_none_iff] at hn
      obtain ⟨i, hi, he⟩ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy)) hn
      exact ⟨i + 1, by simp; omega, by simpa using he⟩

/-- **Each outcome `LoadV` allows of the cell is a `CellPick`**: the memory
with the picked bytes written back, and their value. -/
theorem loadV_indBlk_inv (h : IndBlk m b blk off n al) (hn : 1 < n) {b' off' : Nat} {m' : Mem} {v : Val}
    (hl : m.LoadV (.int n s) al (.blk b off .whole) b' off' m' v) :
    b' = b ∧ off' = off ∧ ∃ ys, CellPick blk off n ys ∧ m' = setMem m b off (ys.map .int) ∧
      v = .int (intOfBytes s ys) := by
  have hlen : (getBytes blk off n).length = n := by simp [getBytes]
  cases hl with
  | char _ => omega
  | wide _ hl₁ hx hp hl₀ =>
    obtain ⟨e1, e2, -⟩ := load_indBlk_inv h hl₁
    subst b' off'
    cases hp with
    | mk hb _ _ _ =>
      rw [h.blkAt] at hb; cases hb
      have hxn : _ = n := hx
      simp only [hxn] at hl₀
      obtain ⟨ys, hy, hyl, hyk⟩ := fillUndef_intOrUndef h.bytes (xs := _) (by rw [hlen]; exact hxn)
      rw [hy] at hl₀
      have hb' : (m.update b (setBytes blk off (ys.map AByte.int))).blocks b = some (setBytes blk off (ys.map AByte.int)) := by
        simp [Mem.update]
      have hok : ReadOK (setBytes blk off (ys.map AByte.int)) off n al := by
        simpa [ReadOK, BlkAligned, Block.isObject, setBytes, blockVolFree] using h.read
      have hgb : getBytes (setBytes blk off (ys.map AByte.int)) off n = ys.map AByte.int := by
        have := getBytes_setBytes_at blk off (ys.map AByte.int)
        rwa [List.length_map, hyl, hlen] at this
      have h₀ : IndBlk (m.update b (setBytes blk off (ys.map AByte.int))) b (setBytes blk off (ys.map AByte.int)) off n al :=
        ⟨hb', hok, by simpa [setBytes] using h.reg, by rw [hgb]; exact intOrUndef_map_int ys⟩
      obtain ⟨-, -, rfl, hv⟩ := load_indBlk_inv h₀ hl₀
      rw [hgb, intsOf_map_int] at hv
      rcases hv with ⟨ys', he, rfl⟩ | ⟨he, -⟩
      · cases he
        refine ⟨rfl, rfl, ys, cellPick_of_getBytes (by rw [hyl, hlen]) hyk, ?_, rfl⟩
        simp [setMem, h.blkAt]
      · cases he
  | other _ hl₀ hside =>
    obtain ⟨e1, e2, e3, hv⟩ := load_indBlk_inv h hl₀
    subst b' off' m'
    rcases hv with ⟨ys, hy, rfl⟩ | ⟨hy, hind⟩
    · have he := intsOf_eq_some hy
      refine ⟨rfl, rfl, ys, cellPick_of_getBytes ?_ ?_, ?_, rfl⟩
      · have := congrArg List.length he; simpa [hlen] using this.symm
      · intro i x hi; rw [he] at hi; simpa using hi
      · rw [← he, setMem_getBytes_self h.blkAt]
    · exfalso
      obtain ⟨blk', hb', hr | hall⟩ := hside (by simp [Chunk.wide]; omega) hind
      · rw [h.blkAt] at hb'; cases hb'; rw [h.reg] at hr; cases hr
      · rw [h.blkAt] at hb'; cases hb'
        obtain ⟨i, hi, he⟩ := exists_undef_of_intsOf_none h.bytes hy
        rw [hlen] at hi
        exact hall i (by simpa [Chunk.size] using hi) (by simpa [getBytes, hi] using he)

/-- **The cell's read has an outcome**: with the bytes picked as zero if
one is `.undef`, else as they are. -/
theorem loadV_indBlk_exists (h : IndBlk m b blk off n al) (hn : 1 < n) :
    ∃ m' v, m.LoadV (.int n s) al (.blk b off .whole) b off m' v := by
  have hlen : (getBytes blk off n).length = n := by simp [getBytes]
  obtain ⟨v₁, hl₁, hv₁⟩ := load_indBlk (s := s) h hn
  rcases hv₁ with ⟨ys, -, rfl⟩ | ⟨hy, -⟩
  · exact ⟨_, _, Mem.LoadV.ofLoad hl₁ (by simp)⟩
  · obtain ⟨i, hi, he⟩ := exists_undef_of_intsOf_none h.bytes hy
    rw [hlen] at hi
    have hpk : PickAt m b off (List.replicate n 0) _ :=
      .mk h.blkAt h.read.2.1 h.reg ⟨i, by simpa using hi, by simpa [getBytes, hi] using he⟩
    obtain ⟨ys, hy', hyl, -⟩ := fillUndef_intOrUndef h.bytes (xs := List.replicate n 0) (by simp [hlen])
    simp only [List.length_replicate] at hpk
    rw [hy'] at hpk
    have hb' : (m.update b (setBytes blk off (ys.map AByte.int))).blocks b = some (setBytes blk off (ys.map AByte.int)) := by
      simp [Mem.update]
    have hok : ReadOK (setBytes blk off (ys.map AByte.int)) off n al := by
      simpa [ReadOK, BlkAligned, Block.isObject, setBytes, blockVolFree] using h.read
    have hgb : getBytes (setBytes blk off (ys.map AByte.int)) off n = ys.map AByte.int := by
      have := getBytes_setBytes_at blk off (ys.map AByte.int)
      rwa [List.length_map, hyl, hlen] at this
    have h₀ : IndBlk (m.update b (setBytes blk off (ys.map AByte.int))) b (setBytes blk off (ys.map AByte.int)) off n al :=
      ⟨hb', hok, by simpa [setBytes] using h.reg, by rw [hgb]; exact intOrUndef_map_int ys⟩
    obtain ⟨v₀, hl₀, -⟩ := load_indBlk (s := s) h₀ hn
    exact ⟨_, _, .wide (by simp [Chunk.wide]; omega) hl₁ (xs := List.replicate n 0) (by simp [Chunk.size]) hpk hl₀⟩

end


/-! ### The block after a reveal or a pick -/

section
variable {m : Mem} {b : BlockId} {blk : Block} {off n al : Nat}

theorem reveal_blk {m m₁ : Mem} {b₀ : BlockId} {a : Nat} (hr : m.Reveal b₀ m₁ a) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) :
    ∃ blk', m₁.blocks b = some blk' ∧ blk'.regLike = blk.regLike ∧ blk'.contents = blk.contents := by
  cases hr with
  | known => exact ⟨blk, hb, rfl, rfl⟩
  | fresh hb₀ =>
    simp only [Mem.update]
    split
    · rename_i e; subst e; rw [hb] at hb₀; cases hb₀; exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨blk, hb, rfl, rfl⟩

theorem revealDead_blk {m m₁ : Mem} {p : Ptr} (hr : m.RevealDead p m₁) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) :
    ∃ blk', m₁.blocks b = some blk' ∧ blk'.regLike = blk.regLike ∧ blk'.contents = blk.contents := by
  cases hr with
  | fresh hb₀ =>
    simp only [Mem.update]
    split
    · rename_i e; subst e; rw [hb] at hb₀; cases hb₀; exact ⟨_, rfl, rfl, rfl⟩
    · exact ⟨blk, hb, rfl, rfl⟩
  | _ => exact ⟨blk, hb, rfl, rfl⟩

theorem regLike_revealMore {m m' : Mem} (h : Mem.RevealMore m m') {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) : ∃ blk', m'.blocks b = some blk' ∧ blk'.regLike = blk.regLike ∧
      blk'.contents = blk.contents := by
  induction h generalizing blk with
  | refl => exact ⟨blk, hb, rfl, rfl⟩
  | step hr _ ih =>
    obtain ⟨blk₁, h1, h2, h3⟩ := reveal_blk hr hb
    obtain ⟨blk', h1', h2', h3'⟩ := ih h1
    exact ⟨blk', h1', h2'.trans h2, h3'.trans h3⟩
  | dead hr _ ih =>
    obtain ⟨blk₁, h1, h2, h3⟩ := revealDead_blk hr hb
    obtain ⟨blk', h1', h2', h3'⟩ := ih h1
    exact ⟨blk', h1', h2'.trans h2, h3'.trans h3⟩

/-- **Revealing addresses keeps the cell's facts.** -/
theorem IndBlk.revealMore (h : IndBlk m b blk off n al) {m' : Mem} (hr : Mem.RevealMore m m') :
    ∃ blk', IndBlk m' b blk' off n al ∧ blk'.contents = blk.contents := by
  obtain ⟨blk', hb', hrl, hc⟩ := regLike_revealMore hr h.blkAt
  obtain ⟨blk'', hb'', hok⟩ := readAt_revealMore hr ⟨blk, h.blkAt, h.read⟩
  rw [hb'] at hb''; cases hb''
  have hg : getBytes blk' off n = getBytes blk off n := by simp [getBytes, hc]
  exact ⟨blk', ⟨hb', hok, hrl.trans h.reg, hg ▸ h.bytes⟩, hc⟩

/-- **A pick of the cell's bytes leaves integer bytes there.** -/
theorem IndBlk.pick (h : IndBlk m b blk off n al) {xs : List (BitVec 8)} {m₁ : Mem} (hp : PickAt m b off xs m₁)
    (hx : xs.length = n) : ∃ blk₁, IndBlk m₁ b blk₁ off n al := by
  have hlen : (getBytes blk off n).length = n := by simp [getBytes]
  cases hp with
  | mk hb _ _ _ =>
    rw [h.blkAt] at hb; cases hb
    rw [hx]
    obtain ⟨ys, hy, hyl, -⟩ := fillUndef_intOrUndef h.bytes (xs := xs) (by rw [hlen, hx])
    rw [hy]
    have hok : ReadOK (setBytes blk off (ys.map AByte.int)) off n al := by
      simpa [ReadOK, BlkAligned, Block.isObject, setBytes, blockVolFree] using h.read
    have hgb : getBytes (setBytes blk off (ys.map AByte.int)) off n = ys.map AByte.int := by
      have := getBytes_setBytes_at blk off (ys.map AByte.int)
      rwa [List.length_map, hyl, hlen] at this
    exact ⟨_, by simp [Mem.update], hok, by simpa [setBytes] using h.reg, by rw [hgb]; exact intOrUndef_map_int ys⟩

end

/-! ### The read's node -/

section
variable {X : Ctx} {m : Mem} {src : Ast.Expr} {b : BlockId} {blk : Block} {off n : Nat} {s : Bool} {al : Nat}
  {cst fe : Bool} {rp : List ConvKind} {ty : QualType}

theorem IndCell.src_done (h : IndCell X m src b blk off n s al) {k : RExpr} (hk : PE X m src k)
    (hd : k.done.isSome) : ∃ fp, Reads fp ∧ k = .loc (.blk b off .whole) fp := by
  obtain ⟨q, fp, hq, hf, rfl⟩ := hk.done_loc hd (by simp [h.loc])
  rw [h.loc] at hq; cases hq; exact ⟨fp, hf, rfl⟩

theorem IndCell.nonvol (h : IndCell X m src b blk off n s al) : src.ty.quals.volatile = false := by
  obtain ⟨_, _, _, hv⟩ := intTy_ty h.ity; exact hv

/-- The footprint of the read. -/
def indFp (m : Mem) (src : Ast.Expr) (fp : Footprint) (b off n : Nat) (s : Bool) : Footprint :=
  fp ++ [⟨false, b, off, (Chunk.int n s).size, false, false, MemberRepr m b off src, touchKindAt m b off (.int n s) src⟩]

theorem reads_indFp {fp : Footprint} (hf : Reads fp) (m : Mem) (src : Ast.Expr) (b off n : Nat) (s : Bool) :
    Reads (indFp m src fp b off n s) :=
  reads_append hf fun t ht => by simp at ht; subst ht; rfl

/-- **The steps of the read's node**: the read, its outcome a `CellPick`. -/
theorem IndCell.red_conv (h : IndCell X m src b blk off n s al) {ks : RExpr} (hk : PE X m src ks)
    {r' : RExpr} {m' : Mem} (hred : Red X (.op (.conv .lvalue src cst fe rp) ty [ks]) m r' m') :
    ∃ fp ys, Reads fp ∧ CellPick blk off n ys ∧ r' = .val (.int (intOfBytes s ys)) (indFp m src fp b off n s) ∧
      m' = setMem m b off (ys.map .int) := by
  cases hred with
  | load _ hacc hl hnc =>
    obtain ⟨fp, hf, hkk⟩ := h.src_done hk (by simp [RExpr.done])
    cases hkk
    rw [h.acc] at hacc
    simp only [Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl⟩ := hacc
    obtain ⟨e1, e2, ys, hp, rfl, rfl⟩ := loadV_indBlk_inv h.indBlk h.wide hl
    subst e1 e2
    exact ⟨_, ys, hf, hp, rfl, rfl⟩
  | loadNullptr _ ht => obtain ⟨_, htk, -⟩ := intTy_ty h.ity; rw [htk] at ht; cases ht
  | loadAgg _ _ ht => obtain ⟨_, htk, -⟩ := intTy_ty h.ity; rw [htk] at ht; cases ht
  | conv => obtain ⟨_, _, hkk⟩ := h.src_done hk (by simp [RExpr.done]); cases hkk
  | defer hsl => simp [storeLhs] at hsl
  | pendLift _ hki => have := getElem_singleton_pend hki; subst this; exact hk.not_pend.elim
  | _ => first
    | (simp_all [Ast.Expr.ty]; done)
    | (cases hk; done)
    | (obtain ⟨_, _, hkk⟩ := h.src_done hk (by simp [RExpr.done]); cases hkk; done)
    | skip

/-- The read has a step in any memory where the cell's facts hold. -/
theorem IndCell.red_conv_exists (h : IndCell X m src b blk off n s al) {fp : Footprint} (hf : Reads fp)
    {m₁ : Mem} {blk₁ : Block} (hb : IndBlk m₁ b blk₁ off n al) :
    ∃ r' m', Red X (.op (.conv .lvalue src cst fe rp) ty [.loc (.blk b off .whole) fp]) m₁ r' m' := by
  obtain ⟨m', v, hl⟩ := loadV_indBlk_exists (s := s) hb h.wide
  exact ⟨_, _, .load h.nonvol h.acc hl (not_writeClash_reads hf _)⟩

/-- **The read's node is not undefined**: every reveal and every pick of
the bytes it reads leaves it a step. -/
theorem IndCell.not_redUB_conv (h : IndCell X m src b blk off n s al) {ks : RExpr} (hk : PE X m src ks) :
    ¬ RedUB X (.op (.conv .lvalue src cst fe rp) ty [ks]) m := by
  obtain ⟨ik, htk, -, htv⟩ := intTy_ty h.ity
  intro hu
  cases hu with
  | placed hrm hs hn =>
    obtain ⟨fp, hf, rfl⟩ := h.src_done hk (hs.1 _ (by simp))
    obtain ⟨blk', hb', -⟩ := h.indBlk.revealMore hrm
    exact hn (h.red_conv_exists hf hb')
  | picked hrm hrc hpk hs hn =>
    obtain ⟨fp, hf, rfl⟩ := h.src_done hk (hs.1 _ (by simp))
    obtain ⟨t, p, c, al', hrt, ha, -, hsz, hres⟩ := hrc
    simp only [readTarget, Option.some.injEq, Prod.mk.injEq] at hrt
    obtain ⟨rfl, rfl⟩ := hrt
    rw [h.acc] at ha
    simp only [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    obtain ⟨blk', hb', -⟩ := h.indBlk.revealMore hrm
    obtain ⟨blk₁, hb₁⟩ := hb'.pick hpk (by simpa [Chunk.size] using hsz.symm)
    exact hn (h.red_conv_exists hf hb₁)
  | volObj hacc _ _ _ hres hb hvt _ =>
    obtain ⟨fp, -, hkk⟩ := h.src_done hk (by cases ks <;> simp_all [accessed, RExpr.done])
    cases hkk
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨rfl, rfl, rfl⟩ := hacc
    obtain ⟨rfl, rfl⟩ := resolve_at_inv (by simpa [Mem.norm] using hres)
    rw [h.blkAt] at hb; cases hb
    exact not_volTouch (by simpa using namedObj_volFree h.vol) h.read.2.2.2.2.2.2.2 hvt
  | volCplxLoad hv => simp [htv] at hv
  | nullptrAccess hn =>
    cases ks <;> simp only [NullptrRedex] at hn <;> simp_all
  | bitField _ hbf => cases hbf; cases hk
  | volBitField hba => cases ks <;> first | (simp [bfAccessed] at hba; done) | (cases hk <;> simp_all [bfAccessed])
  | volAgg hacc _ _ htc =>
    obtain ⟨fp, -, hkk⟩ := h.src_done hk (by cases ks <;> simp_all [accessed, RExpr.done])
    cases hkk
    simp only [accessed, Option.some.injEq, Prod.mk.injEq] at hacc
    obtain ⟨-, rfl, -⟩ := hacc
    rw [htk] at htc; cases htc
  | volVa hva => simp [vaAccessed] at hva
  | _ => first
    | (simp_all [Ast.Expr.ty]; done)
    | (cases hk; done)
    | (obtain ⟨_, _, hkk⟩ := h.src_done hk (by simp [RExpr.done]); cases hkk; done)
    | skip

end

section
variable {L : Linked} {a : Act} {m : Mem} {src : Ast.Expr} {b : BlockId} {blk : Block} {off n : Nat} {s : Bool}
  {al : Nat} {cst fe : Bool} {rp : List ConvKind} {ty : QualType}

theorem IndCell.inert_conv (h : IndCell ⟨L, a⟩ m src b blk off n s al) {ks : RExpr} (hk : PE ⟨L, a⟩ m src ks) :
    Inert L a m (.op (.conv .lvalue src cst fe rp) ty [ks]) := by
  obtain ⟨ik, htk, -, htv⟩ := intTy_ty h.ity
  exact {
    notBuiltin := rfl
    notCall := by intros; simp
    notVol := by
      intro _ _ _ _ hv
      cases hv with
      | load hvol => simp [htv] at hvol
    notVolRedex := by cases ks <;> simp [VolRedex, htv]
    notAtomic := by intro _ _ _ _ _ h; cases h
    notAtomicVol := by intro _ _ _ _ _ h; cases h
    notAtomicRedex := by simp [AtomicRedex, AtomicNodeIn]
    notAtomicUBSome := by intro _ _ h; cases h
    notAgg := by
      intro _ _ _ he hagg
      cases he
      simp [AggNodeIn, htk] at hagg
    notStmtExpr := by intros; simp
    notVolRMW := by intro _ _ _ _ _ _ _ h; cases h
    notVolRMWRedex := by cases ks <;> simp [VolRMWRedex]
    notUB := h.not_redUB_conv hk
    slice := fun hs => by
      obtain ⟨fp, hf, rfl⟩ := h.src_done hk (hs.1 _ (by simp))
      exact h.red_conv_exists hf h.indBlk }

end


/-! ### The evaluation -/

/-- The forms of the right operand before its read: the source, and the
read's node with `src` partly designated (`PE`). -/
inductive IndR (X : Ctx) (m : Mem) (src : Ast.Expr) (cst fe : Bool) (rp : List ConvKind) (tyr : QualType)
    (rc : ValueCat) (rl : SrcPos) : RExpr → Prop
  | src : IndR X m src cst fe rp tyr rc rl (.src (.mk (.conv .lvalue src cst fe rp) tyr rc rl))
  | node {ks} : PE X m src ks → IndR X m src cst fe rp tyr rc rl (.op (.conv .lvalue src cst fe rp) tyr [ks])

section
variable {X : Ctx} {m : Mem} {src : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {tyr : QualType} {rc : ValueCat}
  {rl : SrcPos}

theorem IndR.reads {kr : RExpr} (h : IndR X m src cst fe rp tyr rc rl kr) : Reads kr.touched := by
  cases h with
  | src => exact reads_nil
  | node hk => simpa [RExpr.touched, touchedList] using hk.reads

theorem IndR.not_done {kr : RExpr} (h : IndR X m src cst fe rp tyr rc rl kr) : kr.done = none := by
  cases h <;> rfl

theorem IndR.rhsV {kr : RExpr} (h : IndR X m src cst fe rp tyr rc rl kr) (z : Int) : RhsV z kr := by
  refine ⟨fun _ _ e => ?_, fun f hf => ?_⟩
  · cases h <;> cases e
  · rw [h.not_done] at hf; cases hf

end

/-- **The forms of the evaluation of `lhs = src`**, `src`'s cell read
(`CellPick`): the source; the node with `lhs` partly evaluated and the
right operand before its read, in `M`; the node with the value read, in
the memory with the bytes picked, `lhs` partly evaluated there; the
pending store; and the value, the store made. -/
inductive IGS (X : Ctx) (M : Mem) (lhs src : Ast.Expr) (cst fe : Bool) (rp : List ConvKind) (tyr : QualType)
    (rc : ValueCat) (rl : SrcPos) (ty : QualType) (cat : ValueCat) (loc : SrcPos) (bx : BlockId) (off n : Nat)
    (br : BlockId) (blk : Block) (offr nr : Nat) (sr : Bool) : RExpr → Mem → Prop
  | src : IGS X M lhs src cst fe rp tyr rc rl ty cat loc bx off n br blk offr nr sr
      (.src (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty cat loc)) M
  | node {kl kr} : PE X M lhs kl → IndR X M src cst fe rp tyr rc rl kr →
      IGS X M lhs src cst fe rp tyr rc rl ty cat loc bx off n br blk offr nr sr
        (.op (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty [kl, kr]) M
  | read {ys kl fp} : CellPick blk offr nr ys → PE X (setMem M br offr (ys.map .int)) lhs kl → Reads fp →
      IGS X M lhs src cst fe rp tyr rc rl ty cat loc bx off n br blk offr nr sr
        (.op (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty [kl, .val (.int (intOfBytes sr ys)) fp])
        (setMem M br offr (ys.map .int))
  | pend {ys fp} : CellPick blk offr nr ys →
      IGS X M lhs src cst fe rp tyr rc rl ty cat loc bx off n br blk offr nr sr
        (.pend (asgLPend bx off (asgBytes n (intOfBytes sr ys))) (.val (.int (intOfBytes sr ys)) fp))
        (setMem M br offr (ys.map .int))
  | done {ys fp} : CellPick blk offr nr ys →
      IGS X M lhs src cst fe rp tyr rc rl ty cat loc bx off n br blk offr nr sr (.val (.int (intOfBytes sr ys)) fp)
        (setMem (setMem M br offr (ys.map .int)) bx off (asgBytes n (intOfBytes sr ys)))

/-- The work left in the evaluation. -/
def igsW (lhs src : Ast.Expr) : RExpr → Nat
  | .src _ => ew lhs + ew src + 5
  | .op _ _ kids => Wl kids + 2
  | .pend _ _ => 1
  | _ => 0

section
variable {L : Linked} {a : Act} {M : Mem} {lhs src : Ast.Expr} {cst fe : Bool} {rp : List ConvKind}
  {tyr : QualType} {rc : ValueCat} {rl : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos} {bx : BlockId}
  {off n : Nat} {sg : Bool} {al : Nat} {br : BlockId} {blk : Block} {offr nr : Nat} {sr : Bool} {alr : Nat}

/-- The premises of the evaluation (module documentation). -/
structure IndAsg (L : Linked) (a : Act) (M : Mem) (lhs src : Ast.Expr) (bx : BlockId) (off n : Nat) (sg : Bool)
    (al : Nat) (br : BlockId) (blk : Block) (offr nr : Nat) (sr : Bool) (alr : Nat) : Prop where
  lv : AsgPlace ⟨L, a⟩ M lhs bx off n sg al
  rd : IndCell ⟨L, a⟩ M src br blk offr nr sr alr
  lvR : ∀ ys, CellPick blk offr nr ys → AsgPlace ⟨L, a⟩ (setMem M br offr (ys.map .int)) lhs bx off n sg al
  agR : ∀ ys, CellPick blk offr nr ys → AllSub (ValsAgree ⟨L, a⟩ (setMem M br offr (ys.map .int)) M) lhs

theorem IndR.inert_plug (h : IndCell ⟨L, a⟩ M src br blk offr nr sr alr) {kr : RExpr}
    (hr : IndR ⟨L, a⟩ M src cst fe rp tyr rc rl kr) {r₀ x r' : RExpr} (hp : Plug kr r₀ x r') : Inert L a M r₀ := by
  cases hr with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plug_single hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩
    · exact h.inert_conv hk
    · obtain ⟨_, he₀, -⟩ := plug_PE hp' hk; exact he₀.inert

theorem IndR.inert_plugRet (h : IndCell ⟨L, a⟩ M src br blk offr nr sr alr) {kr : RExpr}
    (hr : IndR ⟨L, a⟩ M src cst fe rp tyr rc rl kr) {r₀ x r' : RExpr} (hp : PlugRet kr r₀ x r') : Inert L a M r₀ := by
  cases hr with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hk =>
    rcases plugRet_single hp with rfl | ⟨_, hp'⟩
    · exact h.inert_conv hk
    · obtain ⟨_, he₀⟩ := plugRet_PE hp' hk; exact he₀.inert

/-- **The steps of the evaluation.** -/
theorem step_IGS {E : EnvSpec} {log : List Event}
    (ha : IndAsg L a M lhs src bx off n sg al br blk offr nr sr alr)
    {r : RExpr} {m' : Mem} (h : IGS ⟨L, a⟩ M lhs src cst fe rp tyr rc rl ty cat loc bx off n br blk offr nr sr r m')
    (hd : r.done = none) {ec : ExprCont} {k : Cont} {stk : List Frame} (hc : NotAsm ec) {l : Option Event}
    {st : State} (hs : Step L E log (.expr r ec k a stk m') l st) :
    l = none ∧ ∃ r' m'', st = .expr r' ec k a stk m'' ∧
      IGS ⟨L, a⟩ M lhs src cst fe rp tyr rc rl ty cat loc bx off n br blk offr nr sr r' m'' ∧
      igsW lhs src r' < igsW lhs src r := by
  cases h with
  | src =>
    have hin : Inert L a M (.src (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty cat loc)) :=
      inert_src (by intros; simp)
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plug_src hp; exact hin)
      (fun r₀ x r' hp => by obtain ⟨rfl, -⟩ := plugRet_src hp; exact hin)
      not_exprConflict_src hd hc hs
    obtain ⟨rfl, rfl⟩ := plug_src hp
    refine ⟨rfl, _, _, rfl, ?_⟩
    cases hred with
    | unfold hk =>
      simp [kidsOf] at hk; subst hk
      exact ⟨.node (.src (good_of_locVal ha.lv.loc)) .src, by simp [igsW, W, Wl, ew]; omega⟩
    | vmUnfold hk => simp [vmKids] at hk
  | @node kl kr hl hr =>
    have hnc : ¬ ExprConflict (.op (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty [kl, kr]) :=
      not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads hr.reads)
    have hpos : ∀ r₀ x r', Plug (.op (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty [kl, kr]) r₀ x r' →
        Inert L a M r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact ha.lv.inert_node hl (hr.rhsV 0)
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · exact hr.inert_plug ha.rd hp'
    have hposr : ∀ r₀ x r', PlugRet (.op (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty [kl, kr]) r₀ x r' →
        Inert L a M r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact ha.lv.inert_node hl (hr.rhsV 0)
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · exact hr.inert_plugRet ha.rd hp'
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr hnc hd hc hs
    refine ⟨rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · have := red_assign_rdone (fun _ _ e => PE.not_pend (e ▸ hl)) (hr.rhsV 0).1 hred
      rw [hr.not_done] at this; cases this
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨_, _, rfl, .node (back hx) hr, by simp [igsW, Wl]; omega⟩
    · cases hr with
      | src =>
        obtain ⟨rfl, rfl⟩ := plug_src hp'
        cases hred with
        | unfold hk =>
          simp [kidsOf] at hk; subst hk
          exact ⟨_, _, rfl, .node hl (.node (.src (good_of_locVal ha.rd.loc))), by simp [igsW, W, Wl, ew]⟩
        | vmUnfold hk => simp [vmKids] at hk
      | node hk =>
        rcases plug_single hp' with ⟨rfl, rfl⟩ | ⟨ks', hp'', rfl⟩
        · obtain ⟨fp, ys, hf, hpk, rfl, rfl⟩ := ha.rd.red_conv hk hred
          exact ⟨_, _, rfl, .read hpk (hl.agree (ha.agR ys hpk)) (reads_indFp hf _ _ _ _ _ _), by simp [igsW, W, Wl]⟩
        · obtain ⟨e₀, he₀, back⟩ := plug_PE hp'' hk
          obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
          have := plug_W hp'' hw
          exact ⟨_, _, rfl, .node hl (.node (back hx)), by simp [igsW, W, Wl]; omega⟩
  | @read ys kl fp hpk hl hf =>
    have hlv := ha.lvR ys hpk
    have hrv : RhsV (intOfBytes sr ys) (.val (.int (intOfBytes sr ys)) fp) :=
      ⟨fun _ _ h => (by cases h), fun f' hf' => by simp [RExpr.done] at hf'; subst hf'; exact ⟨rfl, hf⟩⟩
    have hnc : ¬ ExprConflict (.op (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty
        [kl, .val (.int (intOfBytes sr ys)) fp]) :=
      not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads hf)
    have hpos : ∀ r₀ x r', Plug (.op (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty
        [kl, .val (.int (intOfBytes sr ys)) fp]) r₀ x r' → Inert L a (setMem M br offr (ys.map .int)) r₀ := by
      intro r₀ x r' hp
      rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
      · exact hlv.inert_node hl hrv
      · obtain ⟨_, he₀, -⟩ := plug_PE hp' hl; exact he₀.inert
      · obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.op (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty
        [kl, .val (.int (intOfBytes sr ys)) fp]) r₀ x r' → Inert L a (setMem M br offr (ys.map .int)) r₀ := by
      intro r₀ x r' hp
      rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
      · exact hlv.inert_node hl hrv
      · obtain ⟨_, he₀⟩ := plugRet_PE hp' hl; exact he₀.inert
      · obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr hnc hd hc hs
    refine ⟨rfl, ?_⟩
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨kl', hp', rfl⟩ | ⟨kr', hp', rfl⟩
    · rcases hlv.red_node hl hrv hred with ⟨fp', rfl, rfl⟩ | ⟨fp', rfl, rfl⟩
      · exact ⟨_, _, rfl, .done hpk, by simp [igsW, W, Wl]⟩
      · exact ⟨_, _, rfl, .pend hpk, by simp [igsW, W, Wl]⟩
    · obtain ⟨e₀, he₀, back⟩ := plug_PE hp' hl
      obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hred
      have := plug_W hp' hw
      exact ⟨_, _, rfl, .read hpk (back hx) hf, by simp [igsW, W, Wl]; omega⟩
    · obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | @pend ys fp hpk =>
    have hlv := ha.lvR ys hpk
    have hpi : Inert L a (setMem M br offr (ys.map .int))
        (.pend (asgLPend bx off (asgBytes n (intOfBytes sr ys))) (.val (.int (intOfBytes sr ys)) fp)) :=
      (hlv.asgL _).inert_pend
    have hpos : ∀ r₀ x r', Plug (.pend (asgLPend bx off (asgBytes n (intOfBytes sr ys)))
        (.val (.int (intOfBytes sr ys)) fp)) r₀ x r' → Inert L a (setMem M br offr (ys.map .int)) r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact hpi
      | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; exact inert_val
    have hposr : ∀ r₀ x r', PlugRet (.pend (asgLPend bx off (asgBytes n (intOfBytes sr ys)))
        (.val (.int (intOfBytes sr ys)) fp)) r₀ x r' → Inert L a (setMem M br offr (ys.map .int)) r₀ := by
      intro r₀ x r' hp
      cases hp with
      | here => exact hpi
      | pend hp' => obtain ⟨rfl, -⟩ := plugRet_val hp'; exact inert_val
    obtain ⟨rfl, r₀, x, r', m'', hp, hred, rfl⟩ := step_inert hpos hposr not_exprConflict_pend hd hc hs
    refine ⟨rfl, ?_⟩
    cases hp with
    | here =>
      obtain ⟨rfl, rfl⟩ := (hlv.asgL _).red_pend hred
      exact ⟨_, _, rfl, .done hpk, by simp [igsW]⟩
    | pend hp' => obtain ⟨rfl, -⟩ := plug_val hp'; cases hred
  | done => simp [RExpr.done] at hd

theorem step_IGS_exists {E : EnvSpec} {log : List Event}
    (ha : IndAsg L a M lhs src bx off n sg al br blk offr nr sr alr)
    {r : RExpr} {m' : Mem} (h : IGS ⟨L, a⟩ M lhs src cst fe rp tyr rc rl ty cat loc bx off n br blk offr nr sr r m')
    (hd : r.done = none) {ec : ExprCont} {k : Cont} {stk : List Frame} :
    ∃ st, Step L E log (.expr r ec k a stk m') none st := by
  cases h with
  | src => exact step_of_red not_exprConflict_src rfl .here (.unfold rfl)
  | @node kl kr hl hr =>
    have hnc : ¬ ExprConflict (.op (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty [kl, kr]) :=
      not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads hr.reads)
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      cases hr with
      | src => exact step_of_red hnc rfl (.kid (i := 1) rfl .here) (.unfold rfl)
      | @node ks hk =>
        cases hdk : ks.done with
        | none =>
          obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hk hdk
          exact step_of_red hnc he₀.not_builtin (.kid (i := 1) rfl (.kid (i := 0) rfl hp)) hred
        | some _ =>
          obtain ⟨fp, hf, rfl⟩ := ha.rd.src_done hk (by simp [hdk])
          obtain ⟨r', m'', hred⟩ := ha.rd.red_conv_exists (cst := cst) (fe := fe) (rp := rp) (ty := tyr) hf ha.rd.indBlk
          exact step_of_red hnc rfl (.kid (i := 1) rfl .here) hred
  | @read ys kl fp hpk hl hf =>
    have hlv := ha.lvR ys hpk
    have hrv : RhsV (intOfBytes sr ys) (.val (.int (intOfBytes sr ys)) fp) :=
      ⟨fun _ _ h => (by cases h), fun f' hf' => by simp [RExpr.done] at hf'; subst hf'; exact ⟨rfl, hf⟩⟩
    have hnc : ¬ ExprConflict (.op (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty
        [kl, .val (.int (intOfBytes sr ys)) fp]) :=
      not_exprConflict_of_reads (by simpa [RExpr.touched, touchedList] using reads_append hl.reads hf)
    cases hdl : kl.done with
    | none =>
      obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hred⟩ := exists_red hl hdl
      exact step_of_red hnc he₀.not_builtin (.kid (i := 0) rfl hp) hred
    | some _ =>
      obtain ⟨r', m'', hred⟩ := hlv.red_exists (ty := ty) hl hrv (by simp [hdl]) (by simp [RExpr.done]) hlv.slot
      exact step_of_red hnc rfl .here hred
  | pend hpk =>
    obtain ⟨blk', hb, hok, -⟩ := (ha.lvR _ hpk).slot
    exact step_of_red not_exprConflict_pend rfl .here (.pendFire (by simpa [asgLPend] using hb) hok.2.1)
  | done => simp [RExpr.done] at hd

end


/-! ### The rules -/

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {M : Mem} {lhs src : Ast.Expr} {cst fe : Bool}
  {rp : List ConvKind} {tyr : QualType} {rc : ValueCat} {rl : SrcPos} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {bx : BlockId} {off n : Nat} {sg : Bool} {al : Nat} {br : BlockId} {blk : Block} {offr nr : Nat} {sr : Bool}
  {alr : Nat} {c : ExprCont} {kk : Cont} {stk : List Frame} {I W Q : State × List Event → Prop} {K : BlockId → Prop}

/-- **`lhs = src` reading a possibly indeterminate integer cell** (module
documentation), in any `NotAsm` context: `lhs` the slot at `off` of `bx`
in `M` and in the memory with any `CellPick` of the cell written back
(`hlvR`), with the same values of its subexpressions there (`hagR`). Each
outcome `LoadV` allows is a `CellPick` `ys`; the continuation is at the
memory with `ys` written back at the cell, then the value read,
`intOfBytes sr ys`, stored at the slot. -/
theorem reach_asgIndL (hc : NotAsm c) (hIK : IKeep I K) (hkx : ¬ K bx) (hkr : ¬ K br)
    (hlv : AsgPlace ⟨L, a⟩ M lhs bx off n sg al)
    (hrd : IndCell ⟨L, a⟩ M src br blk offr nr sr alr)
    (hlvR : ∀ ys, CellPick blk offr nr ys → AsgPlace ⟨L, a⟩ (setMem M br offr (ys.map .int)) lhs bx off n sg al)
    (hagR : ∀ ys, CellPick blk offr nr ys → AllSub (ValsAgree ⟨L, a⟩ (setMem M br offr (ys.map .int)) M) lhs)
    (hI : I (.expr (.src (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty cat loc)) c kk a stk M, log))
    (h : ∀ ys fp, CellPick blk offr nr ys →
      I (.expr (.val (.int (intOfBytes sr ys)) fp) c kk a stk
          (setMem (setMem M br offr (ys.map .int)) bx off (asgBytes n (intOfBytes sr ys))), log) →
      Reach (openLTS L E) I W Q (.expr (.val (.int (intOfBytes sr ys)) fp) c kk a stk
          (setMem (setMem M br offr (ys.map .int)) bx off (asgBytes n (intOfBytes sr ys))), log)) :
    Reach (openLTS L E) I W Q
      (.expr (.src (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty cat loc)) c kk a stk M, log) := by
  have ha : IndAsg L a M lhs src bx off n sg al br blk offr nr sr alr := ⟨hlv, hrd, hlvR, hagR⟩
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty cat loc))
    c kk a stk M) rfl (IGS ⟨L, a⟩ M lhs src cst fe rp tyr rc rl ty cat loc bx off n br blk offr nr sr) (igsW lhs src)
    ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m' hr
    cases hr with
    | src => exact Kept.refl _
    | node => exact Kept.refl _
    | read => exact Kept.setMem hkr _ _
    | pend => exact Kept.setMem hkr _ _
    | done => exact (Kept.setMem hkr _ _).trans (Kept.setMem hkx _ _)
  · intro r m' hr hd; exact step_IGS_exists ha hr hd
  · intro r m' hr hd l st hs; exact step_IGS ha hr hd hc hs
  · intro r m' hr hd hI'
    cases hr with
    | done hpk => exact h _ _ hpk hI'
    | _ => simp [RExpr.done] at hd

/-- **The statement `lhs = src;` reading a possibly indeterminate integer
cell** (`reach_asgIndL`). -/
theorem reach_asgIndLStmt (hIK : IKeep I K) (hkx : ¬ K bx) (hkr : ¬ K br)
    (hlv : AsgPlace ⟨L, a⟩ M lhs bx off n sg al)
    (hrd : IndCell ⟨L, a⟩ M src br blk offr nr sr alr)
    (hlvR : ∀ ys, CellPick blk offr nr ys → AsgPlace ⟨L, a⟩ (setMem M br offr (ys.map .int)) lhs bx off n sg al)
    (hagR : ∀ ys, CellPick blk offr nr ys → AllSub (ValsAgree ⟨L, a⟩ (setMem M br offr (ys.map .int)) M) lhs)
    (hI : I (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty cat loc)) kk a stk M, log))
    (h : ∀ ys, CellPick blk offr nr ys →
      I (.stmt .null kk a stk (setMem (setMem M br offr (ys.map .int)) bx off (asgBytes n (intOfBytes sr ys))), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null kk a stk (setMem (setMem M br offr (ys.map .int)) bx off (asgBytes n (intOfBytes sr ys))), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty cat loc)) kk a stk M, log) :=
  Only.reachSame hIK only_exprS rfl rfl hI fun hI₀ =>
    reach_asgIndL notAsm_discard hIK hkx hkr hlv hrd hlvR hagR hI₀ fun ys _ hp hI₁ =>
      Only.reachSame hIK only_discardV rfl rfl hI₁ (h ys hp)

end

/-! ### Over the frame -/

section
variable {L : Linked} {heap : Bool} {E : EnvSpec} {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
  {lhs src : Ast.Expr} {cst fe : Bool} {rp : List ConvKind} {tyr : QualType} {rc : ValueCat} {rl : SrcPos}
  {ty : QualType} {cat : ValueCat} {loc : SrcPos} {bx : BlockId} {off n : Nat} {sg : Bool} {al : Nat} {br : BlockId}
  {blk : Block} {offr nr : Nat} {sr : Bool} {alr : Nat} {k : Cont} {stk : List Frame}
  {I W Q : State × List Event → Prop} {K : BlockId → Prop}

/-- **`lhs = src;` over the frame, reading a possibly indeterminate integer
cell** (`reach_asgIndLStmt`): the pick and the store each into a block no
slot of the frame but an object slot's (`hsr`, `hsx`; a block of the
environment's heap, `FrB.heap_notSlot`), so the frame holds after both,
made on both sides (`FrB.setMemAt`: their bytes are integers). -/
theorem reach_vcg_asgIndStmt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) (hK : ∀ b, K b → b < m₀.next)
    (hlv : AsgPlace ⟨L, A⟩ M lhs bx off n sg al)
    (hrd : IndCell ⟨L, A⟩ M src br blk offr nr sr alr)
    (hlvR : ∀ ys, CellPick blk offr nr ys → AsgPlace ⟨L, A⟩ (setMem M br offr (ys.map .int)) lhs bx off n sg al)
    (hagR : ∀ ys, CellPick blk offr nr ys → AllSub (ValsAgree ⟨L, A⟩ (setMem M br offr (ys.map .int)) M) lhs)
    (hkx : ¬ K bx) (hkr : ¬ K br)
    (hsx : ∀ s ∈ flat S, s.b = bx → ∃ n al, s.lay = .obj n al)
    (hsr : ∀ s ∈ flat S, s.b = br → ∃ n al, s.lay = .obj n al)
    (hI : I (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty cat loc)) k A stk M, log))
    (h : ∀ ys, CellPick blk offr nr ys →
      FrB heap L (setMem (setMem m₀ br offr (ys.map .int)) bx off (asgBytes n (intOfBytes sr ys))) A S
        (setMem (setMem M br offr (ys.map .int)) bx off (asgBytes n (intOfBytes sr ys))) →
      (∀ b', K b' → b' < m₀.next) →
      I (.stmt .null k A stk (setMem (setMem M br offr (ys.map .int)) bx off (asgBytes n (intOfBytes sr ys))), log) →
      Reach (openLTS L E) I W Q
        (.stmt .null k A stk (setMem (setMem M br offr (ys.map .int)) bx off (asgBytes n (intOfBytes sr ys))), log)) :
    Reach (openLTS L E) I W Q
      (.stmt (.expr (.mk (.assign lhs (.mk (.conv .lvalue src cst fe rp) tyr rc rl)) ty cat loc)) k A stk M, log) :=
  reach_asgIndLStmt hIK hkx hkr hlv hrd hlvR hagR hI fun ys hp =>
    h ys hp ((hF.setMemAt StoreOK.ints hsr offr).setMemAt StoreOK.ints hsx off) hK

end

end VerifiedCC.Logic.VCG
