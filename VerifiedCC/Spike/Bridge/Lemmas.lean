/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.Bridge.Invariant

/-!
# The memory bridge: the invariant under memory operations

Allocation, deallocation, stores, environment writes and exposure preserve
`Inv`; the source's nondeterministic choices (addresses revealed by casts
and exposure, integer-to-pointer provenance) can always be made to agree
with the flat machine.
-/

namespace VerifiedCC.Spike.Bridge

open VerifiedCC.Sem Flat

/-! ### Updates -/

@[simp] theorem update_self (m : Mem) (b : BlockId) (blk : Block) : (m.update b blk).blocks b = some blk := by
  simp [Mem.update]

@[simp] theorem update_ne (m : Mem) {b b' : BlockId} (blk : Block) (h : b' ≠ b) :
    (m.update b blk).blocks b' = m.blocks b' := by
  simp [Mem.update, h]

theorem update_blocks (m : Mem) (b b' : BlockId) (blk : Block) :
    (m.update b blk).blocks b' = if b' = b then some blk else m.blocks b' := rfl

@[simp] theorem update_next (m : Mem) (b : BlockId) (blk : Block) : (m.update b blk).next = m.next := rfl
@[simp] theorem update_clock (m : Mem) (b : BlockId) (blk : Block) : (m.update b blk).clock = m.clock := rfl

theorem overlap_of_alive {blk blk' : Block} (h : blk.died = none) (h' : blk'.died = none) :
    Overlap blk blk' := by
  simp [Overlap, h, h']

variable {ta : TA} {lo top sp : Nat} {m : Mem} {f : FMem}

namespace Inv

theorem lt_of_ptrTgt (hI : Inv ta lo top sp m f) {p : Ptr} {t : Nat} (h : PtrTgt ta m p t) : t < 2 ^ 64 := by
  cases p with
  | blk b off =>
    obtain ⟨blk, a, hb, hta, hoff, rfl⟩ := h
    obtain ⟨a', hta', -, -, hlt⟩ := hI.placed b blk hb
    rw [hta] at hta'; cases hta'; omega
  | addr a => rw [h]; exact a.isLt
  | amb b₁ b₂ =>
    obtain ⟨blk₁, blk₂, a₁, h₁, -, hta₁, -, rfl, -⟩ := h
    obtain ⟨a', hta', -, -, hlt⟩ := hI.placed b₁ blk₁ h₁
    rw [hta₁] at hta'; cases hta'; omega

theorem disjoint_alive (hI : Inv ta lo top sp m f) {b b' : BlockId} {blk blk' : Block} {a a' : Nat}
    (hne : b ≠ b') (hb : m.blocks b = some blk) (hb' : m.blocks b' = some blk')
    (ha : blk.alive = true) (ha' : blk'.alive = true) (hta : ta b = some a) (hta' : ta b' = some a') :
    a + blk.size ≤ a' ∨ a' + blk'.size ≤ a :=
  hI.disjoint b b' blk blk' a a' hne hb hb' hta hta'
    (overlap_of_alive ((hI.aliveIff b blk hb).1 ha) ((hI.aliveIff b' blk' hb').1 ha'))

theorem ta_of_blocks (hI : Inv ta lo top sp m f) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    ∃ a, ta b = some a := by
  obtain ⟨a, h, -⟩ := hI.placed b blk hb; exact ⟨a, h⟩

/-! ### Exposure -/

/-- Reveal (at its target address) and expose block `b`, and set its
sharing flag to `sh` (by default, unchanged). -/
def exposeM (m : Mem) (b : BlockId) (blk : Block) (a : Nat) (sh : Bool := blk.shared) : Mem :=
  m.update b { blk with addr := some a, exposed := true, shared := sh }

theorem memLe_expose {b : BlockId} {blk : Block} {a : Nat} {sh : Bool}
    (hb : m.blocks b = some blk) (lo' : Nat) : MemLe ta ta lo' m (exposeM m b blk a sh) where
  ta_eq _ _ := rfl
  blk b' blk' h := by
    by_cases hbb : b' = b
    · subst hbb; rw [hb] at h; cases h
      exact ⟨{ blk with addr := some a, exposed := true, shared := sh }, by simp [exposeM], rfl, fun _ => rfl⟩
    · exact ⟨blk', by simp [exposeM, hbb, h], rfl, id⟩
  alive b' blk' a' h ha _ _ := by
    by_cases hbb : b' = b
    · subst hbb; rw [hb] at h; cases h
      exact ⟨{ blk with addr := some a, exposed := true, shared := sh }, by simp [exposeM], ha⟩
    · exact ⟨blk', by simp [exposeM, hbb, h], ha⟩
  back b' blk' a' h ha _ := by
    by_cases hbb : b' = b
    · subst hbb; simp [exposeM] at h; subst h; exact Or.inl ⟨blk, hb, ha⟩
    · exact Or.inl ⟨blk', by simpa [exposeM, hbb] using h, ha⟩

theorem expose (hI : Inv ta lo top sp m f) {b : BlockId} {blk : Block} {a : Nat} {sh : Bool}
    (hb : m.blocks b = some blk) (ha : ta b = some a) : Inv ta lo top sp (exposeM m b blk a sh) f := by
  have hle := memLe_expose (ta := ta) (a := a) (sh := sh) hb 0
  have hblk : ∀ b' blk', (exposeM m b blk a sh).blocks b' = some blk' →
      (b' = b ∧ blk' = { blk with addr := some a, exposed := true, shared := sh }) ∨ (b' ≠ b ∧ m.blocks b' = some blk') := by
    intro b' blk' h
    by_cases hbb : b' = b
    · subst hbb; simp [exposeM] at h; exact Or.inl ⟨rfl, h.symm⟩
    · simp [exposeM, hbb] at h; exact Or.inr ⟨hbb, h⟩
  constructor
  · intro b'; by_cases hbb : b' = b
    · subst hbb; simp [exposeM, ← hI.alloc b', hb]
    · simp [exposeM, hbb, hI.alloc b']
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.placed b' blk hb
    · exact hI.placed b' blk' h
  · intro b' blk' a' h hadd
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · simp at hadd; subst hadd; exact ha
    · exact hI.revealed b' blk' a' h hadd
  · intro b' blk' h he
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · simp
    · exact hI.exposed b' blk' h he
  · intro b₁ b₂ blk₁ blk₂ a₁ a₂ hne h₁ h₂ hta₁ hta₂ hov
    have h₁' : ∃ c, m.blocks b₁ = some c ∧ c.size = blk₁.size ∧ c.born = blk₁.born ∧ c.died = blk₁.died := by
      rcases hblk b₁ blk₁ h₁ with ⟨e, rfl⟩ | ⟨-, h₁⟩
      · exact ⟨blk, e ▸ hb, rfl, rfl, rfl⟩
      · exact ⟨blk₁, h₁, rfl, rfl, rfl⟩
    have h₂' : ∃ c, m.blocks b₂ = some c ∧ c.size = blk₂.size ∧ c.born = blk₂.born ∧ c.died = blk₂.died := by
      rcases hblk b₂ blk₂ h₂ with ⟨e, rfl⟩ | ⟨-, h₂⟩
      · exact ⟨blk, e ▸ hb, rfl, rfl, rfl⟩
      · exact ⟨blk₂, h₂, rfl, rfl, rfl⟩
    obtain ⟨c₁, hc₁, hs₁, hb₁, hd₁⟩ := h₁'
    obtain ⟨c₂, hc₂, hs₂, hb₂, hd₂⟩ := h₂'
    have := hI.disjoint b₁ b₂ c₁ c₂ a₁ a₂ hne hc₁ hc₂ hta₁ hta₂ (by
      unfold Overlap at hov ⊢; rw [hb₁, hd₁, hb₂, hd₂]; exact hov)
    rwa [hs₁, hs₂] at this
  · intro b' blk' a' i h hal hta hi
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · obtain ⟨w, hw, hr⟩ := hI.contents b' blk a' i hb hal hta hi
      exact ⟨w, hw, hle.byteRel hr⟩
    · obtain ⟨w, hw, hr⟩ := hI.contents b' blk' a' i h hal hta hi
      exact ⟨w, hw, hle.byteRel hr⟩
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.born b' blk hb
    · exact hI.born b' blk' h
  · intro b' blk' d h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.died b' blk d hb
    · exact hI.died b' blk' d h
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.aliveIff b' blk hb
    · exact hI.aliveIff b' blk' h
  · exact hI.mapped
  · intro b' blk' a' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.stackFree b' blk a' hb
    · exact hI.stackFree b' blk' a' h
  · intro b' blk' a' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.zeroSize b' blk a' hb
    · exact hI.zeroSize b' blk' a' h
  · exact hI.loLe
  · exact hle.cons rfl hI.cons

/-! ### Writing bytes -/

theorem memLe_setBytes {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) (off : Nat) (bs : List AByte)
    (lo' : Nat) : MemLe ta ta lo' m (m.update b (Mem.setBytes blk off bs)) where
  ta_eq _ _ := rfl
  blk b' blk' h := by
    by_cases hbb : b' = b
    · subst hbb; rw [hb] at h; cases h
      exact ⟨Mem.setBytes blk off bs, by simp, rfl, id⟩
    · exact ⟨blk', by simp [hbb, h], rfl, id⟩
  alive b' blk' a' h ha _ _ := by
    by_cases hbb : b' = b
    · subst hbb; rw [hb] at h; cases h
      exact ⟨Mem.setBytes blk off bs, by simp, ha⟩
    · exact ⟨blk', by simp [hbb, h], ha⟩
  back b' blk' a' h ha _ := by
    by_cases hbb : b' = b
    · subst hbb; simp at h; subst h; exact Or.inl ⟨blk, hb, ha⟩
    · exact Or.inl ⟨blk', by simpa [hbb] using h, ha⟩

theorem setBytes (hI : Inv ta lo top sp m f) {b : BlockId} {blk : Block} {a : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ha : ta b = some a)
    {off : Nat} {bs : List AByte} {ws : List (BitVec 8)} (hlen : ws.length = bs.length)
    (hoff : off + bs.length ≤ blk.size)
    (hrel : ∀ i (h : i < bs.length), ByteRel ta m bs[i] (ws[i]'(hlen ▸ h)))
    {f' : FMem} (hf' : ∀ j, f' j = if a + off ≤ j ∧ j < a + off + ws.length then ws[j - (a + off)]? else f j) :
    Inv ta lo top sp (m.update b (Mem.setBytes blk off bs)) f' := by
  have hle := memLe_setBytes (ta := ta) hb off bs 0
  have hblk : ∀ b' blk', (m.update b (Mem.setBytes blk off bs)).blocks b' = some blk' →
      (b' = b ∧ blk' = Mem.setBytes blk off bs) ∨ (b' ≠ b ∧ m.blocks b' = some blk') := by
    intro b' blk' h
    by_cases hbb : b' = b
    · subst hbb; simp at h; exact Or.inl ⟨rfl, h.symm⟩
    · simp [hbb] at h; exact Or.inr ⟨hbb, h⟩
  have hmap : ∀ j, (f' j).isSome = (f j).isSome := by
    intro j; rw [hf']; split
    · rename_i h
      have : j - (a + off) < ws.length := by omega
      simp [this]
      obtain ⟨w, hw, -⟩ := hI.contents b blk a (j - a) hb hal ha (by omega)
      rw [show a + (j - a) = j by omega] at hw; simp [hw]
    · rfl
  constructor
  · intro b'; by_cases hbb : b' = b
    · subst hbb; simp [← hI.alloc b', hb]
    · simp [hbb, hI.alloc b']
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.placed b' blk hb
    · exact hI.placed b' blk' h
  · intro b' blk' a' h hadd
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.revealed b' blk a' hb hadd
    · exact hI.revealed b' blk' a' h hadd
  · intro b' blk' h he
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.exposed b' blk hb he
    · exact hI.exposed b' blk' h he
  · intro b₁ b₂ blk₁ blk₂ a₁ a₂ hne h₁ h₂ hta₁ hta₂ hov
    have h₁' : ∃ c, m.blocks b₁ = some c ∧ c.size = blk₁.size ∧ c.born = blk₁.born ∧ c.died = blk₁.died := by
      rcases hblk b₁ blk₁ h₁ with ⟨e, rfl⟩ | ⟨-, h₁⟩
      · exact ⟨blk, e ▸ hb, rfl, rfl, rfl⟩
      · exact ⟨blk₁, h₁, rfl, rfl, rfl⟩
    have h₂' : ∃ c, m.blocks b₂ = some c ∧ c.size = blk₂.size ∧ c.born = blk₂.born ∧ c.died = blk₂.died := by
      rcases hblk b₂ blk₂ h₂ with ⟨e, rfl⟩ | ⟨-, h₂⟩
      · exact ⟨blk, e ▸ hb, rfl, rfl, rfl⟩
      · exact ⟨blk₂, h₂, rfl, rfl, rfl⟩
    obtain ⟨c₁, hc₁, hs₁, hb₁, hd₁⟩ := h₁'
    obtain ⟨c₂, hc₂, hs₂, hb₂, hd₂⟩ := h₂'
    have := hI.disjoint b₁ b₂ c₁ c₂ a₁ a₂ hne hc₁ hc₂ hta₁ hta₂ (by
      unfold Overlap at hov ⊢; rw [hb₁, hd₁, hb₂, hd₂]; exact hov)
    rwa [hs₁, hs₂] at this
  · intro b' blk' a' i h hal' hta hi
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · rw [ha] at hta; cases hta
      simp only [Mem.setBytes] at hi ⊢
      rw [hf']
      by_cases hin : off ≤ i ∧ i < off + bs.length
      · have hj : i - off < bs.length := by omega
        refine ⟨ws[i - off]'(by omega), ?_, ?_⟩
        · rw [ite_eq_left (by omega), show a + i - (a + off) = i - off by omega]; simp
        · rw [ite_eq_left hin]
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some]
          exact hle.byteRel (hrel _ hj)
      · rw [ite_eq_right (by omega), ite_eq_right hin]
        obtain ⟨w, hw, hr⟩ := hI.contents b' blk a i hb hal ha hi
        exact ⟨w, hw, hle.byteRel hr⟩
    · obtain ⟨w, hw, hr⟩ := hI.contents b' blk' a' i h hal' hta hi
      refine ⟨w, ?_, hle.byteRel hr⟩
      rw [hf', ite_eq_right]; exact hw
      have := hI.disjoint_alive hne h hb hal' hal hta ha
      omega
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.born b' blk hb
    · exact hI.born b' blk' h
  · intro b' blk' d h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.died b' blk d hb
    · exact hI.died b' blk' d h
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.aliveIff b' blk hb
    · exact hI.aliveIff b' blk' h
  · intro j h1 h2; rw [hmap]; exact hI.mapped j h1 h2
  · intro b' blk' a' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.stackFree b' blk a' hb
    · exact hI.stackFree b' blk' a' h
  · intro b' blk' a' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.zeroSize b' blk a' hb
    · exact hI.zeroSize b' blk' a' h
  · exact hI.loLe
  · exact hle.cons rfl hI.cons

end Inv

/-! ### Allocation -/

/-- The block allocated by `Mem.alloc`. -/
def newBlock (m : Mem) (n : Nat) : Block :=
  { size := n, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := m.clock, died := none }

theorem alloc_blocks (m : Mem) (n : Nat) (b : BlockId) :
    (m.alloc n).1.blocks b = if b = m.next then some (newBlock m n) else m.blocks b := rfl

@[simp] theorem alloc_id (m : Mem) (n : Nat) : (m.alloc n).2 = m.next := rfl
@[simp] theorem alloc_next (m : Mem) (n : Nat) : (m.alloc n).1.next = m.next + 1 := rfl
@[simp] theorem alloc_clock (m : Mem) (n : Nat) : (m.alloc n).1.clock = m.clock + 1 := rfl

/-- Extend the target addresses with block `b` at `a`. -/
def extTa (ta : TA) (b : BlockId) (a : Nat) : TA := fun b' => if b' = b then some a else ta b'

theorem Inv.next_fresh (hI : Inv ta lo top sp m f) : m.blocks m.next = none := by
  cases h : m.blocks m.next with
  | none => rfl
  | some _ => exact absurd ((hI.alloc m.next).1 (by simp [h])) (Nat.lt_irrefl _)

theorem Inv.ne_next (hI : Inv ta lo top sp m f) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    b ≠ m.next := by
  intro h; subst h; rw [hI.next_fresh] at hb; cases hb

theorem Inv.memLe_alloc (hI : Inv ta lo top sp m f) (n x lo' : Nat) (hx : x + n ≤ lo') :
    MemLe ta (extTa ta m.next x) lo' m (m.alloc n).1 where
  ta_eq b hb := by
    obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.1 hb
    simp [extTa, hI.ne_next hblk]
  blk b blk h := ⟨blk, by simp [alloc_blocks, hI.ne_next h, h], rfl, id⟩
  alive b blk _ h ha _ _ := ⟨blk, by simp [alloc_blocks, hI.ne_next h, h], ha⟩
  back b blk' a h ha hta := by
    rw [alloc_blocks] at h
    by_cases hbb : b = m.next
    · subst hbb; simp at h; subst h; simp [extTa] at hta; subst hta
      exact Or.inr (by simpa [newBlock] using hx)
    · simp [hbb] at h; exact Or.inl ⟨blk', h, ha⟩

theorem Inv.alloc' (hI : Inv ta lo top sp m f) {n : Nat} (hlo : 0 < lo) (hn : 0 < n)
    (hsp : sp % 8 = 0) (hlo8 : lo % 8 = 0) (hfit : lo + alignUp n ≤ sp) (htop : sp ≤ top) (htop' : top < 2 ^ 64) :
    Inv (extTa ta m.next (sp - alignUp n)) lo top (sp - alignUp n) (m.alloc n).1 f := by
  have hle := hI.memLe_alloc n (sp - alignUp n) _ (Nat.le_refl _)
  have hal := le_alignUp n
  have ham := alignUp_mod n
  have hblk : ∀ b' blk', (m.alloc n).1.blocks b' = some blk' →
      (b' = m.next ∧ blk' = newBlock m n) ∨ (b' ≠ m.next ∧ m.blocks b' = some blk') := by
    intro b' blk' h
    rw [alloc_blocks] at h
    by_cases hbb : b' = m.next
    · subst hbb; simp at h; exact Or.inl ⟨rfl, h.symm⟩
    · simp [hbb] at h; exact Or.inr ⟨hbb, h⟩
  have hta : ∀ b', b' ≠ m.next → extTa ta m.next (sp - alignUp n) b' = ta b' := by
    intro b' h; simp [extTa, h]
  -- A block that overlaps the new one in time is alive.
  have hlive : ∀ b' blk', m.blocks b' = some blk' →
      (Overlap (newBlock m n) blk' ∨ Overlap blk' (newBlock m n)) → blk'.alive = true := by
    intro b' blk' h hov
    rw [hI.aliveIff b' blk' h]
    cases hd : blk'.died with
    | none => rfl
    | some d =>
      have := hI.died b' blk' d h hd
      rcases hov with hov | hov <;> simp [Overlap, hd, newBlock] at hov <;> omega
  constructor
  · intro b'; rw [alloc_blocks]; by_cases hbb : b' = m.next
    · simp [hbb]
    · simp only [hbb, ite_false, hI.alloc b', alloc_next]
      exact ⟨fun h => Nat.lt_succ_of_lt h, fun h => Nat.lt_of_le_of_ne (Nat.le_of_lt_succ h) hbb⟩
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · refine ⟨sp - alignUp n, by simp [extTa], by omega, by omega, ?_⟩
      have := htop; simp [newBlock]; omega
    · rw [hta b' hne]; exact hI.placed b' blk' h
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
      have := hI.stackFree b₂ blk₂ a₂ h₂ (hlive b₂ blk₂ h₂ (Or.inl hov)) hta₂
      simp [newBlock]; omega
    · simp [extTa] at hta₂; subst hta₂
      rw [hta b₁ hne₁] at hta₁
      have := hI.stackFree b₁ blk₁ a₁ h₁ (hlive b₁ blk₁ h₁ (Or.inr hov)) hta₁
      simp [newBlock]; omega
    · rw [hta b₁ hne₁] at hta₁; rw [hta b₂ hne₂] at hta₂
      exact hI.disjoint b₁ b₂ blk₁ blk₂ a₁ a₂ hne h₁ h₂ hta₁ hta₂ hov
  · intro b' blk' a' i h hal' hta' hi
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · simp [extTa] at hta'; subst hta'
      simp [newBlock] at hi
      obtain ⟨w, hw⟩ := Option.isSome_iff_exists.1 (hI.mapped (sp - alignUp n + i) (by omega) (by omega))
      exact ⟨w, hw, trivial⟩
    · rw [hta b' hne] at hta'
      obtain ⟨w, hw, hr⟩ := hI.contents b' blk' a' i h hal' hta' hi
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
  · exact hI.mapped
  · intro b' blk' a' h hal' hta'
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · simp [extTa] at hta'; omega
    · rw [hta b' hne] at hta'
      have := hI.stackFree b' blk' a' h hal' hta'; omega
  · intro b' blk' a' h hta' hz
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · simp [newBlock] at hz; omega
    · rw [hta b' hne] at hta'; exact hI.zeroSize b' blk' a' h hta' hz
  · omega
  · exact hle.cons rfl hI.cons

/-! ### Deallocation -/

theorem free_blocks (m : Mem) (b : BlockId) (blk : Block) (b' : BlockId) :
    (m.free b blk).blocks b' =
      if b' = b then some { blk with alive := false, died := some m.clock } else m.blocks b' := rfl

@[simp] theorem free_next (m : Mem) (b : BlockId) (blk : Block) : (m.free b blk).next = m.next := rfl
@[simp] theorem free_clock (m : Mem) (b : BlockId) (blk : Block) : (m.free b blk).clock = m.clock + 1 := rfl

theorem memLe_free {b : BlockId} {blk : Block} {a : Nat} (hb : m.blocks b = some blk)
    (ha : ta b = some a) : MemLe ta ta (a + 1) m (m.free b blk) where
  ta_eq _ _ := rfl
  blk b' blk' h := by
    by_cases hbb : b' = b
    · subst hbb; rw [hb] at h; cases h
      exact ⟨{ blk with alive := false, died := some m.clock }, by simp [free_blocks], rfl, id⟩
    · exact ⟨blk', by simp [free_blocks, hbb, h], rfl, id⟩
  alive b' blk' a' h hal hta hlo := by
    by_cases hbb : b' = b
    · subst hbb; rw [ha] at hta; cases hta; omega
    · exact ⟨blk', by simp [free_blocks, hbb, h], hal⟩
  back b' blk' a' h hal _ := by
    rw [free_blocks] at h
    by_cases hbb : b' = b
    · subst hbb; simp at h; subst h; simp at hal
    · simp [hbb] at h; exact Or.inl ⟨blk', h, hal⟩

theorem Inv.free (hI : Inv ta lo top sp m f) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ha : ta b = some sp)
    (hsp : sp % 8 = 0) (htop : sp + alignUp blk.size ≤ top) :
    Inv ta lo top (sp + alignUp blk.size) (m.free b blk) f := by
  have hle := memLe_free (ta := ta) hb ha
  have hd := (hI.aliveIff b blk hb).1 hal
  have hblk : ∀ b' blk', (m.free b blk).blocks b' = some blk' →
      (b' = b ∧ blk' = { blk with alive := false, died := some m.clock }) ∨
        (b' ≠ b ∧ m.blocks b' = some blk') := by
    intro b' blk' h
    rw [free_blocks] at h
    by_cases hbb : b' = b
    · subst hbb; simp at h; exact Or.inl ⟨rfl, h.symm⟩
    · simp [hbb] at h; exact Or.inr ⟨hbb, h⟩
  constructor
  · intro b'; rw [free_blocks]; by_cases hbb : b' = b
    · subst hbb; simp [← hI.alloc b', hb]
    · simp [hbb, hI.alloc b']
  · intro b' blk' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.placed b' blk hb
    · exact hI.placed b' blk' h
  · intro b' blk' a' h hadd
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.revealed b' blk a' hb hadd
    · exact hI.revealed b' blk' a' h hadd
  · intro b' blk' h he
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.exposed b' blk hb he
    · exact hI.exposed b' blk' h he
  · intro b₁ b₂ blk₁ blk₂ a₁ a₂ hne h₁ h₂ hta₁ hta₂ hov
    have h₁' : ∃ c, m.blocks b₁ = some c ∧ c.size = blk₁.size ∧ c.born = blk₁.born ∧
        (Overlap blk₁ blk₂ → Overlap c blk₂) ∧ (Overlap blk₂ blk₁ → Overlap blk₂ c) := by
      rcases hblk b₁ blk₁ h₁ with ⟨e, rfl⟩ | ⟨-, h₁⟩
      · refine ⟨blk, e ▸ hb, rfl, rfl, fun h => ?_, fun h => ?_⟩ <;> simp only [Overlap, hd] at h ⊢
        · exact ⟨h.1, trivial⟩
        · exact ⟨trivial, h.2⟩
      · exact ⟨blk₁, h₁, rfl, rfl, id, id⟩
    obtain ⟨c₁, hc₁, hs₁, hb₁, ho₁, -⟩ := h₁'
    have h₂' : ∃ c, m.blocks b₂ = some c ∧ c.size = blk₂.size ∧ (Overlap c₁ blk₂ → Overlap c₁ c) := by
      rcases hblk b₂ blk₂ h₂ with ⟨e, rfl⟩ | ⟨-, h₂⟩
      · refine ⟨blk, e ▸ hb, rfl, fun h => ?_⟩
        simp only [Overlap, hd] at h ⊢; exact ⟨trivial, h.2⟩
      · exact ⟨blk₂, h₂, rfl, id⟩
    obtain ⟨c₂, hc₂, hs₂, ho₂⟩ := h₂'
    have := hI.disjoint b₁ b₂ c₁ c₂ a₁ a₂ hne hc₁ hc₂ hta₁ hta₂ (ho₂ (ho₁ hov))
    rwa [hs₁, hs₂] at this
  · intro b' blk' a' i h hal' hta' hi
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · simp at hal'
    · obtain ⟨w, hw, hr⟩ := hI.contents b' blk' a' i h hal' hta' hi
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
  · exact hI.mapped
  · intro b' blk' a' h hal' hta'
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨hne, h⟩
    · simp at hal'
    · rcases hI.stackFree b' blk' a' h hal' hta' with h1 | h1
      · exact Or.inl h1
      · have ha8 : a' % 8 = 0 := by
          obtain ⟨x, hx, h8, -⟩ := hI.placed b' blk' h; rw [hta'] at hx; cases hx; exact h8
        rcases hI.disjoint_alive hne h hb hal' hal hta' ha with h2 | h2
        · -- `b'` has size zero and sits at `sp`.
          have hz : blk'.size = 0 := by omega
          rcases hI.zeroSize b' blk' a' h hta' hz with h3 | h3
          · exact Or.inl (by omega)
          · exact Or.inr (by omega)
        · exact Or.inr (le_add_alignUp hsp ha8 h2)
  · intro b' blk' a' h
    rcases hblk b' blk' h with ⟨rfl, rfl⟩ | ⟨-, h⟩
    · exact hI.zeroSize b' blk a' hb
    · exact hI.zeroSize b' blk' a' h
  · have := hI.loLe; omega
  · exact hle.cons rfl hI.cons

end VerifiedCC.Spike.Bridge

namespace VerifiedCC.Spike.Bridge
open VerifiedCC.Sem Flat
variable {ta : TA} {lo top sp : Nat} {m : Mem} {f : FMem}

theorem freeAll_cons_some {m : Mem} {b : BlockId} {blk : Block} (bs : List BlockId) (h : m.blocks b = some blk) :
    freeAll m (b :: bs) = freeAll (m.free b blk) bs := by
  simp [freeAll, h]

/-- Lower the stack pointer (the callee's frame is reserved below it). -/
theorem Inv.lower (hI : Inv ta lo top sp m f) {sp' : Nat} (h1 : lo ≤ sp') (h2 : sp' ≤ sp) :
    Inv ta lo top sp' m f :=
  { hI with
    stackFree := fun b blk a hb ha hta =>
      (hI.stackFree b blk a hb ha hta).imp_right fun h => Nat.le_trans h2 h
    loLe := h1 }

/-- Raise the stack pointer over a region holding no live block. -/
theorem Inv.raise (hI : Inv ta lo top sp m f) {base : Nat} (hc : Clear ta m sp base) (hle : sp ≤ base)
    (htop : base ≤ top) : Inv ta lo top base m f :=
  { hI with
    stackFree := fun b blk a hb ha hta => by
      rcases hI.stackFree b blk a hb ha hta with h | h
      · exact Or.inl h
      · rcases hc b blk a hb ha hta with h' | h'
        · have hz : blk.size = 0 := by omega
          rcases hI.zeroSize b blk a hb hta hz with h'' | h''
          · have := hI.loLe; omega
          · exact Or.inr (by omega)
        · exact Or.inr h'
    loLe := Nat.le_trans hI.loLe hle }

/-- Leaving the scopes of an activation frees their blocks and restores the
stack pointer to the activation's base. -/
theorem freeScopes : ∀ (k : Cont) {m : Mem} {sp base : Nat} {k' : FCont},
    ContRel ta m sp base k k' → Inv ta lo top sp m f → sp % 8 = 0 → base ≤ top →
    Inv ta lo top base (freeAll m k.scopes) f ∧ MemLe ta ta base m (freeAll m k.scopes)
  | .stop, m, sp, base, k', hk, hI, _, htop => by
    cases hk with
    | stop h₁ h₂ _ hc => exact ⟨hI.raise hc (by omega) htop, MemLe.refl _ _ _⟩
  | .seq s k, m, sp, base, k', hk, hI, hsp, htop => by
    cases hk with | seq hk => exact freeScopes k hk hI hsp htop
  | .loop c body k, m, sp, base, k', hk, hI, hsp, htop => by
    cases hk with | loop hk => exact freeScopes k hk hI hsp htop
  | .endScope b k, m, sp, base, k', hk, hI, hsp, htop => by
    cases hk with
    | @endScope _ _ _ blk _ k'' hb hal hpos hta hk =>
      have hle₀ := hk.le
      have hap := alignUp_pos hpos
      have hI₁ := hI.free hb hal hta hsp (by omega)
      have hle₁ := memLe_free (ta := ta) hb hta
      have hk₁ := hle₁.contRel hk (by omega)
      obtain ⟨hI₂, hle₂⟩ := freeScopes k hk₁ hI₁ (by have := alignUp_mod blk.size; omega) htop
      simp only [Cont.scopes]
      rw [freeAll_cons_some _ hb]
      exact ⟨hI₂, (hle₁.mono_lo (by omega)).trans hle₂⟩

end VerifiedCC.Spike.Bridge
