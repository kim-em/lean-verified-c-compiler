/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Ops

/-!
# The memory bridge: writing, allocation and deallocation

`MemInv` is preserved by the memory operations that change blocks:
writing bytes to a live object (with the corresponding flat write),
allocating a block at a target address no live block meets (the caller
supplies `Clear` from the frame and stack facts, or from the
environment's choice), and ending lifetimes. Flat memory may change
freely outside live objects (`MemInv.fmem`). Ported from
`Spike/Bridge/Lemmas.lean` to `C.Mem` and the stack-agnostic invariant.
-/

namespace VerifiedCC.Bridge

open C Flat

variable {ta : TA} {m : Mem} {f : FMem}

namespace MemInv

/-- Flat memory may change outside the bytes of live objects. -/
theorem fmem (hI : MemInv ta m f) {f' : FMem}
    (h : ∀ b blk a i, m.blocks b = some blk → blk.alive = true → blk.isObject = true → ta b = some a →
      i < blk.size → f' (a + i) = f (a + i)) : MemInv ta m f' :=
  { hI with
    contents := fun b blk a i hb hal ho hta hi => by
      rw [h b blk a i hb hal ho hta hi]; exact hI.contents b blk a i hb hal ho hta hi }

theorem update_cases {b : BlockId} {x : Block} {b' : BlockId} {blk' : Block}
    (h : (m.update b x).blocks b' = some blk') : (b' = b ∧ blk' = x) ∨ (b' ≠ b ∧ m.blocks b' = some blk') := by
  by_cases hbb : b' = b
  · subst hbb; simp at h; exact Or.inl ⟨rfl, h.symm⟩
  · simp [hbb] at h; exact Or.inr ⟨hbb, h⟩

/-- Writing related bytes to a live object, with the flat write at its
target address. -/
theorem setBytes (hI : MemInv ta m f) {b : BlockId} {blk : Block} {a : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ho : blk.isObject = true) (ha : ta b = some a)
    {off : Nat} {bs : List AByte} {ws : List (BitVec 8)} (hlen : ws.length = bs.length)
    (hoff : off + bs.length ≤ blk.size)
    (hrel : ∀ i (h : i < bs.length), ByteRel ta m bs[i] (ws[i]'(hlen ▸ h)))
    {f' : FMem} (hf' : ∀ j, f' j = if a + off ≤ j ∧ j < a + off + ws.length then ws[j - (a + off)]? else f j) :
    MemInv ta (m.update b (Mem.setBytes blk off bs)) f' := by
  have hext : MemExt ta ta m (m.update b (Mem.setBytes blk off bs)) :=
    ⟨fun _ _ => rfl, fun b' blk' h => by
      by_cases hbb : b' = b
      · subst hbb; rw [hb] at h; cases h; exact ⟨Mem.setBytes blk off bs, by simp, rfl, id⟩
      · exact ⟨blk', by simp [hbb, h], rfl, id⟩⟩
  constructor
  · intro b'; by_cases hbb : b' = b
    · subst hbb; simp [← hI.alloc b', hb]
    · simp [hbb, hI.alloc b']
  · intro b' blk' h
    rcases update_cases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.placed b' blk hb
    · exact hI.placed b' blk' h
  · intro b' blk' h
    rcases update_cases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.pos b' blk hb
    · exact hI.pos b' blk' h
  · intro b' blk' a' h hadd
    rcases update_cases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.revealed b' blk a' hb hadd
    · exact hI.revealed b' blk' a' h hadd
  · intro b' blk' h he
    rcases update_cases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.exposed b' blk hb he
    · exact hI.exposed b' blk' h he
  · intro b₁ b₂ blk₁ blk₂ a₁ a₂ hne h₁ h₂ hta₁ hta₂ hov
    rcases update_cases h₁ with ⟨rfl, rfl⟩ | ⟨-, h₁'⟩ <;> rcases update_cases h₂ with ⟨rfl, rfl⟩ | ⟨-, h₂'⟩
    · exact absurd rfl hne
    · exact hI.disjoint _ _ blk blk₂ a₁ a₂ hne hb h₂' hta₁ hta₂ hov
    · exact hI.disjoint _ _ blk₁ blk a₁ a₂ hne h₁' hb hta₁ hta₂ hov
    · exact hI.disjoint _ _ blk₁ blk₂ a₁ a₂ hne h₁' h₂' hta₁ hta₂ hov
  · intro b' blk' a' i h hal' ho' hta hi
    rcases update_cases h with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · rw [ha] at hta; cases hta
      simp only [Mem.setBytes] at hi ⊢
      rw [hf']
      by_cases hin : off ≤ i ∧ i < off + bs.length
      · have hj : i - off < bs.length := by omega
        refine ⟨ws[i - off]'(by omega), ?_, ?_⟩
        · rw [ite_eq_left (by omega), show a + i - (a + off) = i - off by omega]; simp
        · rw [ite_eq_left hin]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          exact hext.byteRel (hrel _ hj)
      · rw [ite_eq_right (by omega), ite_eq_right hin]
        obtain ⟨w, hw, hr⟩ := hI.contents b' blk a i hb hal ho ha hi
        exact ⟨w, hw, hext.byteRel hr⟩
    · obtain ⟨w, hw, hr⟩ := hI.contents b' blk' a' i h hal' ho' hta hi
      refine ⟨w, ?_, hext.byteRel hr⟩
      rw [hf', ite_eq_right]; exact hw
      have := hI.disjoint_alive hne h hb hal' hal hta ha
      omega
  · intro b' blk' h
    rcases update_cases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.born b' blk hb
    · exact hI.born b' blk' h
  · intro b' blk' d h
    rcases update_cases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.died b' blk d hb
    · exact hI.died b' blk' d h
  · intro b' blk' h
    rcases update_cases h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.aliveIff b' blk hb
    · exact hI.aliveIff b' blk' h
  · exact hext.cons rfl hI.cons

end MemInv

/-! ### Allocation -/

/-- The block allocated by `Mem.alloc`. -/
def newBlock (m : Mem) (n al : Nat) (ty : DeclTy) (vol : List (Nat × Nat)) (kind : BlockKind) (owner : Owner)
    (regLike : Bool := false) : Block :=
  { size := n, align := al, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := m.clock, died := none, kind, owner, ty, eff := fun _ => none, volatile := vol, regLike }

theorem alloc_blocks (m : Mem) (n al : Nat) (ty : DeclTy) (vol : List (Nat × Nat)) (kind : BlockKind) (owner : Owner) {rl : Bool} (b : BlockId) :
    (m.alloc n al ty vol kind owner rl).1.blocks b = if b = m.next then some (newBlock m n al ty vol kind owner rl) else m.blocks b :=
  rfl

@[simp] theorem alloc_id (m : Mem) (n al : Nat) (ty : DeclTy) (vol : List (Nat × Nat)) (kind : BlockKind) (owner : Owner) {rl : Bool} :
    (m.alloc n al ty vol kind owner rl).2 = m.next := rfl
@[simp] theorem alloc_next (m : Mem) (n al : Nat) (ty : DeclTy) (vol : List (Nat × Nat)) (kind : BlockKind) (owner : Owner) {rl : Bool} :
    (m.alloc n al ty vol kind owner rl).1.next = m.next + 1 := rfl
@[simp] theorem alloc_clock (m : Mem) (n al : Nat) (ty : DeclTy) (vol : List (Nat × Nat)) (kind : BlockKind) (owner : Owner) {rl : Bool} :
    (m.alloc n al ty vol kind owner rl).1.clock = m.clock + 1 := rfl
@[simp] theorem alloc_constraints (m : Mem) (n al : Nat) (ty : DeclTy) (vol : List (Nat × Nat)) (kind : BlockKind) (owner : Owner) {rl : Bool} :
    (m.alloc n al ty vol kind owner rl).1.constraints = m.constraints := rfl

/-- Extend the target addresses with block `b` at `a`. -/
def extTa (ta : TA) (b : BlockId) (a : Nat) : TA := fun b' => if b' = b then some a else ta b'

namespace MemInv

theorem memExt_alloc (hI : MemInv ta m f) (x n al : Nat) (ty : DeclTy) (vol : List (Nat × Nat)) (kind : BlockKind) (owner : Owner) {rl : Bool} :
    MemExt ta (extTa ta m.next x) m (m.alloc n al ty vol kind owner rl).1 where
  ta_eq b hb := by
    obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.1 hb
    simp [extTa, hI.ne_next hblk]
  blk b blk h := ⟨blk, by simp [alloc_blocks, hI.ne_next h, h], rfl, id⟩

/-- Allocating a block of positive size at a target address `x` that is a
positive multiple of its alignment, does not wrap, is mapped, and that no
live block meets. -/
theorem allocAt (hI : MemInv ta m f) {n al x : Nat} {ty : DeclTy} {vol : List (Nat × Nat)} {kind : BlockKind} {owner : Owner} {rl : Bool}
    (hn : 0 < n) (hx : x % al = 0) (hpos : 0 < x) (hlt : x + n ≤ Mem.addrBound)
    (hclear : Clear ta m x (x + n)) (hmap : ∀ i, i < n → (f (x + i)).isSome) :
    MemInv (extTa ta m.next x) (m.alloc n al ty vol kind owner rl).1 f := by
  have hle := hI.memExt_alloc x n al ty vol kind owner (rl := rl)
  have hblk : ∀ b' blk', (m.alloc n al ty vol kind owner rl).1.blocks b' = some blk' →
      (b' = m.next ∧ blk' = newBlock m n al ty vol kind owner rl) ∨ (b' ≠ m.next ∧ m.blocks b' = some blk') := by
    intro b' blk' h
    rw [alloc_blocks] at h
    by_cases hbb : b' = m.next
    · subst hbb; simp at h; exact Or.inl ⟨rfl, h.symm⟩
    · simp [hbb] at h; exact Or.inr ⟨hbb, h⟩
  have hta : ∀ b', b' ≠ m.next → extTa ta m.next x b' = ta b' := by
    intro b' h; simp [extTa, h]
  -- A block that overlaps the new one in time is alive.
  have hlive : ∀ b' blk', m.blocks b' = some blk' →
      (Overlap (newBlock m n al ty vol kind owner rl) blk' ∨ Overlap blk' (newBlock m n al ty vol kind owner rl)) →
      blk'.alive = true := by
    intro b' blk' h hov
    rw [hI.aliveIff b' blk' h]
    cases hd : blk'.died with
    | none => rfl
    | some d =>
      have := hI.died b' blk' d h hd
      rcases hov with hov | hov <;> simp [Overlap, Mem.lifetimesOverlap, hd, newBlock] at hov <;> omega
  constructor
  · intro b'; rw [alloc_blocks]; by_cases hbb : b' = m.next
    · simp [hbb]
    · simp only [hbb, ite_false, hI.alloc b', alloc_next]
      exact ⟨fun h => Nat.lt_succ_of_lt h, fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hbb⟩
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · exact ⟨x, by simp [extTa], hx, hpos, hlt⟩
    · rw [hta b' hne]; exact hI.placed b' blk' h
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · exact hn
    · exact hI.pos b' blk' h
  · intro b' blk' a' h hadd
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · simp [newBlock] at hadd
    · rw [hta b' hne]; exact hI.revealed b' blk' a' h hadd
  · intro b' blk' h he
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · simp [newBlock] at he
    · exact hI.exposed b' blk' h he
  · intro b₁ b₂ blk₁ blk₂ a₁ a₂ hne h₁ h₂ hta₁ hta₂ hov
    rcases hblk b₁ blk₁ h₁ with ⟨rfl, rfl⟩ | ⟨hne₁, h₁⟩ <;>
      rcases hblk b₂ blk₂ h₂ with ⟨rfl, rfl⟩ | ⟨hne₂, h₂⟩
    · exact absurd rfl hne
    · simp [extTa] at hta₁; subst hta₁
      rw [hta b₂ hne₂] at hta₂
      have := hclear b₂ blk₂ a₂ h₂ (hlive b₂ blk₂ h₂ (Or.inl hov)) hta₂
      simp [newBlock]; omega
    · simp [extTa] at hta₂; subst hta₂
      rw [hta b₁ hne₁] at hta₁
      have := hclear b₁ blk₁ a₁ h₁ (hlive b₁ blk₁ h₁ (Or.inr hov)) hta₁
      simp [newBlock]; omega
    · rw [hta b₁ hne₁] at hta₁; rw [hta b₂ hne₂] at hta₂
      exact hI.disjoint b₁ b₂ blk₁ blk₂ a₁ a₂ hne h₁ h₂ hta₁ hta₂ hov
  · intro b' blk' a' i h hal' ho' hta' hi
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · simp [extTa] at hta'; subst hta'
      simp [newBlock] at hi
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hmap i hi)
      exact ⟨w, hw, trivial⟩
    · rw [hta b' hne] at hta'
      obtain ⟨w, hw, hr⟩ := hI.contents b' blk' a' i h hal' ho' hta' hi
      exact ⟨w, hw, hle.byteRel hr⟩
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · simp [newBlock]
    · have := hI.born b' blk' h; simp; omega
  · intro b' blk' d h hd
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · simp [newBlock] at hd
    · have := hI.died b' blk' d h hd; simp; omega
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · simp [newBlock]
    · exact hI.aliveIff b' blk' h
  · exact hle.cons rfl hI.cons

end MemInv

/-! ### Deallocation -/

theorem free_blocks (m : Mem) (b : BlockId) (blk : Block) (b' : BlockId) :
    (m.free b blk).blocks b' =
      if b' = b then some { blk with alive := false, died := some m.clock } else m.blocks b' := rfl

@[simp] theorem free_next (m : Mem) (b : BlockId) (blk : Block) : (m.free b blk).next = m.next := rfl
@[simp] theorem free_clock (m : Mem) (b : BlockId) (blk : Block) : (m.free b blk).clock = m.clock + 1 := rfl
@[simp] theorem free_constraints (m : Mem) (b : BlockId) (blk : Block) :
    (m.free b blk).constraints = m.constraints := rfl

theorem memExt_free {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    MemExt ta ta m (m.free b blk) where
  ta_eq _ _ := rfl
  blk b' blk' h := by
    by_cases hbb : b' = b
    · subst hbb; rw [hb] at h; cases h
      exact ⟨{ blk with alive := false, died := some m.clock }, by simp [free_blocks], rfl, id⟩
    · exact ⟨blk', by simp [free_blocks, hbb, h], rfl, id⟩

/-- Ending the lifetime of a block (live or not: `Mem.free` of a dead
block only moves its death, and `MemInv` holds either way). -/
theorem MemInv.free (hI : MemInv ta m f) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk)
    (hal : blk.alive = true) : MemInv ta (m.free b blk) f := by
  have hle := memExt_free (ta := ta) hb
  have hd := (hI.aliveIff b blk hb).1 hal
  have hblk : ∀ b' blk', (m.free b blk).blocks b' = some blk' →
      (b' = b ∧ blk' = { blk with alive := false, died := some m.clock }) ∨
        (b' ≠ b ∧ m.blocks b' = some blk') := by
    intro b' blk' h
    rw [free_blocks] at h
    by_cases hbb : b' = b
    · subst hbb; simp at h; exact Or.inl ⟨rfl, h.symm⟩
    · simp [hbb] at h; exact Or.inr ⟨hbb, h⟩
  have hov' : ∀ c, Overlap { blk with alive := false, died := some m.clock } c → Overlap blk c := by
    intro c h; simp only [Overlap, Mem.lifetimesOverlap, hd] at h ⊢; exact ⟨h.1, trivial⟩
  have hov'' : ∀ c, Overlap c { blk with alive := false, died := some m.clock } → Overlap c blk := by
    intro c h; simp only [Overlap, Mem.lifetimesOverlap, hd] at h ⊢; exact ⟨trivial, h.2⟩
  constructor
  · intro b'; rw [free_blocks]; by_cases hbb : b' = b
    · subst hbb; simp [← hI.alloc b', hb]
    · simp [hbb, hI.alloc b']
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.placed b' blk hb
    · exact hI.placed b' blk' h
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.pos b' blk hb
    · exact hI.pos b' blk' h
  · intro b' blk' a' h hadd
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.revealed b' blk a' hb hadd
    · exact hI.revealed b' blk' a' h hadd
  · intro b' blk' h he
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.exposed b' blk hb he
    · exact hI.exposed b' blk' h he
  · intro b₁ b₂ blk₁ blk₂ a₁ a₂ hne h₁ h₂ hta₁ hta₂ hov
    rcases hblk b₁ blk₁ h₁ with ⟨rfl, rfl⟩ | ⟨-, h₁'⟩ <;> rcases hblk b₂ blk₂ h₂ with ⟨rfl, rfl⟩ | ⟨-, h₂'⟩
    · exact absurd rfl hne
    · exact hI.disjoint _ _ blk blk₂ a₁ a₂ hne hb h₂' hta₁ hta₂ (hov' _ hov)
    · exact hI.disjoint _ _ blk₁ blk a₁ a₂ hne h₁' hb hta₁ hta₂ (hov'' _ hov)
    · exact hI.disjoint _ _ blk₁ blk₂ a₁ a₂ hne h₁' h₂' hta₁ hta₂ hov
  · intro b' blk' a' i h hal' ho' hta' hi
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · simp at hal'
    · obtain ⟨w, hw, hr⟩ := hI.contents b' blk' a' i h hal' ho' hta' hi
      exact ⟨w, hw, hle.byteRel hr⟩
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · have := hI.born b' blk hb; simp; omega
    · have := hI.born b' blk' h; simp; omega
  · intro b' blk' d h hd'
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · simp at hd'; simp; omega
    · have := hI.died b' blk' d h hd'; simp; omega
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · simp
    · exact hI.aliveIff b' blk' h
  · exact hle.cons rfl hI.cons

theorem freeAll_cons_some {m : Mem} {b : BlockId} {blk : Block} (bs : List BlockId) (h : m.blocks b = some blk) :
    m.freeAll (b :: bs) = (m.free b blk).freeAll bs := by
  simp [Mem.freeAll, h]

/-- Freeing a list of live blocks (`Mem.freeAll`). -/
theorem MemInv.freeAll : ∀ (bs : List BlockId) {m : Mem}, MemInv ta m f →
    (∀ b ∈ bs, m.isAlive b) → bs.Nodup → MemInv ta (m.freeAll bs) f ∧ MemExt ta ta m (m.freeAll bs)
  | [], m, hI, _, _ => ⟨hI, MemExt.refl ta m⟩
  | b :: bs, m, hI, hal, hnd => by
    obtain ⟨blk, hb, ha⟩ := hal b (by simp)
    rw [freeAll_cons_some bs hb]
    have hnd' := List.nodup_cons.1 hnd
    have h := MemInv.freeAll bs (hI.free hb ha) (fun b' hb' => by
      obtain ⟨blk', h', ha'⟩ := hal b' (by simp [hb'])
      have hne : b' ≠ b := fun e => hnd'.1 (e ▸ hb')
      exact ⟨blk', by simp [free_blocks, hne, h'], ha'⟩) hnd'.2
    exact ⟨h.1, (memExt_free hb).trans h.2⟩

end VerifiedCC.Bridge
