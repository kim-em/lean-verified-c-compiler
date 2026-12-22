/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Lemmas

/-!
# The memory bridge: pointer operations

The pointer operations of the C semantics agree with the flat machine's
64-bit arithmetic on target addresses: integer-to-pointer conversion
finds the object at the address (`intToPtr_tgt`) and always has a result
(`intToPtr_exists`); equality can return the comparison of target
addresses (`ptrEq`); pointer arithmetic is addition (`ptrAdd_tgt`);
relational comparisons within one object compare offsets, which the
target addresses (no object wraps) order the same way (`sameObj_tgt`);
a pointer's truth value is whether its target address is nonzero
(`ptrTruth_tgt`). Ported from `Spike/Bridge/Ptr.lean`.
-/

namespace VerifiedCC.Bridge

open C Flat

theorem ofNat_add_ofInt (x off : Nat) (k : Int) (h : 0 ≤ (off : Int) + k) :
    BitVec.ofNat 64 (x + off) + BitVec.ofInt 64 k = BitVec.ofNat 64 (x + ((off : Int) + k).toNat) := by
  rw [← BitVec.ofInt_natCast, ← BitVec.ofInt_natCast, ← BitVec.ofInt_add]
  congr 1
  omega

variable {ta : TA} {m : Mem} {f : FMem}

namespace MemInv

theorem cand_ta (hI : MemInv ta m f) {v : Nat} {b : BlockId} {blk : Block} {a : Nat}
    (h : Mem.Cand m v b blk a) : ta b = some a :=
  hI.revealed b blk a h.1 h.2.2.2.2.1

theorem intToPtr_tgt (hI : MemInv ta m f) {v : BitVec 64} {p : Ptr} (h : Mem.IntToPtr m v p) :
    PtrTgt ta m p v.toNat := by
  cases h with
  | none => rfl
  | one hc _ =>
    obtain ⟨hb, -, -, -, -, h1, h2⟩ := id hc
    exact ⟨_, _, hb, hI.cand_ta hc, by omega, by omega⟩
  | two _ hc₁ hc₂ he₁ he₂ =>
    refine ⟨_, _, _, hc₁.1, hc₂.1, hI.cand_ta hc₁, ?_, he₁, hc₁.2.2.2.1, hc₂.2.2.2.1⟩
    rw [he₂]; exact hI.cand_ta hc₂

theorem intToPtr_exists (hI : MemInv ta m f) (v : BitVec 64) : ∃ p, Mem.IntToPtr m v p := by
  by_cases h0 : ∃ b blk a, Mem.Cand m v.toNat b blk a
  · obtain ⟨b, blk, a, hc⟩ := h0
    by_cases h1 : ∀ b' blk' a', Mem.Cand m v.toNat b' blk' a' → b' = b
    · exact ⟨_, .one hc h1⟩
    · have : ∃ b' blk' a', Mem.Cand m v.toNat b' blk' a' ∧ b' ≠ b := by
        apply Classical.byContradiction; intro hne
        exact h1 fun b' blk' a' hc' => Classical.byContradiction fun hb => hne ⟨b', blk', a', hc', hb⟩
      obtain ⟨b', blk', a', hc', hne⟩ := this
      have := hI.disjoint_alive (Ne.symm hne) hc.1 hc'.1 hc.2.1 hc'.2.1 (hI.cand_ta hc) (hI.cand_ta hc')
      obtain ⟨-, -, -, -, -, h1, h2⟩ := id hc
      obtain ⟨-, -, -, -, -, h1', h2'⟩ := id hc'
      rcases this with h | h
      · exact ⟨_, .two (Ne.symm hne) hc hc' (by omega) (by omega)⟩
      · exact ⟨_, .two hne hc' hc (by omega) (by omega)⟩
  · exact ⟨_, .none fun b blk a hc => h0 ⟨b, blk, a, hc⟩⟩

theorem intToFunPtr_tgt (hI : MemInv ta m f) {v : BitVec 64} {p : Ptr} (h : Mem.IntToFunPtr m v p) :
    PtrTgt ta m p v.toNat := by
  cases h with
  | none => rfl
  | one hc _ =>
    obtain ⟨blk, hb, -, -, -, hadd⟩ := hc
    exact ⟨blk, _, hb, hI.revealed _ blk _ hb hadd, Nat.zero_le _, rfl⟩

theorem intToFunPtr_exists (hI : MemInv ta m f) (v : BitVec 64) : ∃ p, Mem.IntToFunPtr m v p := by
  by_cases h0 : ∃ b, Mem.FunCand m v.toNat b
  · obtain ⟨b, hc⟩ := h0
    refine ⟨_, .one hc fun b' hc' => Classical.byContradiction fun hne => ?_⟩
    obtain ⟨blk, hb, hal, -, -, hadd⟩ := hc
    obtain ⟨blk', hb', hal', -, -, hadd'⟩ := hc'
    have := hI.disjoint_alive hne hb' hb hal' hal (hI.revealed _ _ _ hb' hadd') (hI.revealed _ _ _ hb hadd)
    have := hI.pos _ _ hb; have := hI.pos _ _ hb'
    omega
  · exact ⟨_, .none fun b hc => h0 ⟨b, hc⟩⟩

theorem tgt_pos (hI : MemInv ta m f) {b : BlockId} {off t : Nat} (hp : PtrTgt ta m (.blk b off .whole) t) :
    0 < t := by
  obtain ⟨blk, a, hb, hta, -, rfl⟩ := hp
  obtain ⟨a', hta', -, hpos, -⟩ := hI.placed b blk hb
  rw [hta] at hta'; cases hta'; omega

/-- The target placement gives `p == q` the outcome of comparing target addresses. -/
theorem placeWith (hI : MemInv ta m f) {p q : Ptr} {t₁ t₂ : Nat}
    (hp : PtrTgt ta m p t₁) (hq : PtrTgt ta m q t₂) : Mem.PlaceWith m p q (decide (t₁ = t₂)) :=
  ⟨taTot ta, hI.placement, by rw [hp.locOf, hq.locOf]⟩

theorem tgt_ne_of_not_mayAlias (hI : MemInv ta m f) {p q : Ptr} {t₁ t₂ : Nat}
    (hp : PtrTgt ta m p t₁) (hq : PtrTgt ta m q t₂) (hna : ¬ Mem.MayAlias m p q) : t₁ ≠ t₂ := by
  intro heq
  have := hI.placeWith hp hq
  subst heq
  simp only [decide_true] at this
  exact hna this

theorem beq_eq_decide' (a b : Nat) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

/-- Pointer equality: whenever the source can compare, it can return the
result of comparing target addresses. -/
theorem ptrEq (hI : MemInv ta m f) {p q : Ptr} {t₁ t₂ : Nat} {r : Bool}
    (hp : PtrTgt ta m p t₁) (hq : PtrTgt ta m q t₂) (h : Mem.PtrEq m p q r) :
    Mem.PtrEq m p q (decide (t₁ = t₂)) := by
  cases h with
  | @sameBlock b o₁ o₂ _ _ hal =>
    obtain ⟨blk, a, hb, hta, -, rfl⟩ := hp
    obtain ⟨blk', a', hb', hta', -, rfl⟩ := hq
    rw [hta] at hta'; cases hta'
    have : decide (a + o₁ = a + o₂) = (o₁ == o₂) := by
      rw [beq_eq_decide']; by_cases h : o₁ = o₂ <;> simp [h]
    rw [this]; exact .sameBlock hal
  | known hlp hlq hns ha hb =>
    rename_i a₁ a₂
    have e₁ := hI.ptrAddr_eq hp ha
    have e₂ := hI.ptrAddr_eq hq hb
    subst e₁ e₂
    rw [← beq_eq_decide']; exact .known hlp hlq hns ha hb
  | unknownNe hlp hlq hns hun hna =>
    have := hI.tgt_ne_of_not_mayAlias hp hq hna
    simp only [this, decide_false]; exact .unknownNe hlp hlq hns hun hna
  | unknownMay hlp hlq hns hun hma _ => exact .unknownMay hlp hlq hns hun hma (hI.placeWith hp hq)

/-- Pointer arithmetic by `k` bytes is 64-bit addition of target addresses. -/
theorem ptrAdd_tgt (_hI : MemInv ta m f) {p p' : Ptr} {t : Nat} {k : Int}
    (hp : PtrTgt ta m p t) (h : Mem.PtrAdd m p k p') :
    ∃ t', PtrTgt ta m p' t' ∧ BitVec.ofNat 64 t + BitVec.ofInt 64 k = BitVec.ofNat 64 t' := by
  cases h with
  | @blk b off _ _ blk hb _ _ _ h0 h1 =>
    obtain ⟨blk', a, hb', hta, -, rfl⟩ := hp
    rw [hb] at hb'; cases hb'
    exact ⟨a + ((off : Int) + k).toNat, ⟨blk, a, hb, hta, by omega, rfl⟩, ofNat_add_ofInt a off k h0⟩
  | ambZero =>
    exact ⟨t, hp, by simp⟩
  | @ambUp b₁ b₂ _ _ _ blk hb _ h0 h1 =>
    obtain ⟨-, blk₂, -, -, hb₂, -, hta, -⟩ := hp
    rw [hb] at hb₂; cases hb₂
    refine ⟨t + k.toNat, ⟨blk, t, hb, hta, by omega, rfl⟩, ?_⟩
    have := ofNat_add_ofInt t 0 k (by omega)
    simpa using this
  | @ambDown b₁ b₂ _ _ _ blk hb _ h0 h1 =>
    obtain ⟨blk₁, -, a₁, hb₁, -, hta₁, -, rfl, -⟩ := hp
    rw [hb] at hb₁; cases hb₁
    exact ⟨a₁ + ((blk.size : Int) + k).toNat, ⟨blk, a₁, hb, hta₁, by omega, rfl⟩, ofNat_add_ofInt a₁ blk.size k h1⟩

/-- Two pointers into one object: their target addresses are the object's
target address plus their offsets, within the address space. -/
theorem sameObj_tgt (hI : MemInv ta m f) {p q : Ptr} {t₁ t₂ : Nat} {m' : Mem} {b : BlockId} {o₁ o₂ : Nat}
    (hp : PtrTgt ta m p t₁) (hq : PtrTgt ta m q t₂) (h : Mem.SameObj m p q m' b o₁ o₂) :
    ∃ a, ta b = some a ∧ t₁ = a + o₁ ∧ t₂ = a + o₂ ∧ t₁ < 2 ^ 64 ∧ t₂ < 2 ^ 64 := by
  have l₁ := hI.lt_of_ptrTgt hp
  have l₂ := hI.lt_of_ptrTgt hq
  cases h with
  | blk _ =>
    obtain ⟨blk, a, hb, hta, -, rfl⟩ := hp
    obtain ⟨blk', a', hb', hta', -, rfl⟩ := hq
    rw [hta] at hta'; cases hta'
    exact ⟨a, hta, rfl, rfl, l₁, l₂⟩
  | ambFirst _ =>
    obtain ⟨blk₁, -, a₁, hb₁, -, hta₁, -, rfl, -⟩ := hp
    obtain ⟨blk', a', hb', hta', -, rfl⟩ := hq
    rw [hta₁] at hta'; cases hta'
    exact ⟨a₁, hta₁, by simp [Mem.blockSize, hb₁], rfl, l₁, l₂⟩
  | ambSecond _ =>
    obtain ⟨-, blk₂, -, -, hb₂, -, hta₂, -⟩ := hp
    obtain ⟨blk', a', hb', hta', -, rfl⟩ := hq
    rw [hta₂] at hta'; cases hta'
    exact ⟨_, hta₂, rfl, rfl, l₁, l₂⟩
  | firstAmb _ =>
    obtain ⟨blk₁, -, a₁, hb₁, -, hta₁, -, rfl, -⟩ := hq
    obtain ⟨blk', a', hb', hta', -, rfl⟩ := hp
    rw [hta₁] at hta'; cases hta'
    exact ⟨a₁, hta₁, rfl, by simp [Mem.blockSize, hb₁], l₁, l₂⟩
  | secondAmb _ =>
    obtain ⟨-, blk₂, -, -, hb₂, -, hta₂, -⟩ := hq
    obtain ⟨blk', a', hb', hta', -, rfl⟩ := hp
    rw [hta₂] at hta'; cases hta'
    exact ⟨_, hta₂, rfl, rfl, l₁, l₂⟩
  | ambSame _ =>
    have := PtrTgt.unique hp hq
    subst this
    obtain ⟨-, blk₂, -, -, hb₂, -, hta₂, -⟩ := hp
    exact ⟨_, hta₂, rfl, rfl, l₁, l₂⟩
  | ambLink _ _ _ _ =>
    obtain ⟨-, -, -, -, -, -, hta₂, -⟩ := hp
    obtain ⟨-, -, -, -, -, -, hta₂', -⟩ := hq
    rw [hta₂] at hta₂'; cases hta₂'
    exact ⟨_, hta₂, rfl, rfl, l₁, l₂⟩
  | ambUpLow _ _ _ _ _ =>
    obtain ⟨-, -, -, -, -, -, hta₂, -⟩ := hp
    obtain ⟨blk₁, -, a₁, hb₁, -, hta₁, -, rfl, -⟩ := hq
    rw [hta₂] at hta₁; cases hta₁
    exact ⟨_, hta₂, rfl, by simp [Mem.blockSize, hb₁], l₁, l₂⟩
  | ambLowUp _ _ _ _ _ =>
    obtain ⟨-, -, -, -, -, -, hta₂, -⟩ := hq
    obtain ⟨blk₁, -, a₁, hb₁, -, hta₁, -, rfl, -⟩ := hp
    rw [hta₂] at hta₁; cases hta₁
    exact ⟨_, hta₂, by simp [Mem.blockSize, hb₁], rfl, l₁, l₂⟩

/-- `SameObj` only records choices (one ambiguous pointer's, or both of two that share one candidate) or links two identifiers, and keeps the blocks. -/
theorem sameObj_mem (hI : MemInv ta m f) {p q : Ptr} {m' : Mem} {b : BlockId} {o₁ o₂ : Nat}
    (h : Mem.SameObj m p q m' b o₁ o₂) : MemInv ta m' f ∧ m'.blocks = m.blocks := by
  cases h <;> first
    | exact ⟨hI, rfl⟩
    | exact ⟨hI.commit _ _, Mem.commit_blocks _ _ _⟩
    | exact ⟨(hI.commit _ _).commit _ _, by rw [Mem.commit_blocks, Mem.commit_blocks]⟩
    | exact ⟨hI.congr (by simp [Mem.link]) (by simp [Mem.link]) (by simp [Mem.link]) (by simp [Mem.link]), rfl⟩

/-- The truth value of a pointer is whether its target address is nonzero. -/
theorem ptrTruth_tgt (hI : MemInv ta m f) {p : Ptr} {t : Nat} {r : Bool} (hp : PtrTgt ta m p t)
    (h : m.ptrTruth p = some r) : r = decide (t ≠ 0) := by
  cases p with
  | addr a =>
    have hp : t = a.toNat := hp
    simp only [Mem.ptrTruth, Option.some.injEq] at h
    subst h hp
    by_cases h0 : a = 0
    · subst h0; simp
    · have : a.toNat ≠ 0 := fun e => h0 (BitVec.eq_of_toNat_eq (by simpa using e))
      simp only [this, ne_eq, not_false_eq_true, decide_true, bne_iff_ne]; exact h0
  | blk b off =>
    have := hI.tgt_pos hp
    simp only [Mem.ptrTruth] at h
    split at h
    · cases h; simp; omega
    · cases h
  | amb b₁ b₂ i =>
    obtain ⟨-, blk₂, -, -, hb₂, -, hta, -⟩ := hp
    obtain ⟨a', hta', -, hpos, -⟩ := hI.placed b₂ blk₂ hb₂
    rw [hta] at hta'; cases hta'
    simp only [Mem.ptrTruth] at h
    split at h
    · cases h; simp; omega
    · cases h

end MemInv

end VerifiedCC.Bridge
