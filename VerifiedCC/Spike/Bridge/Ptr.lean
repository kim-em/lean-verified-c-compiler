/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.Bridge.Ops

/-!
# The memory bridge: integer-to-pointer casts, comparison, arithmetic

* `IntToPtr` always has a result, and every result points at the integer:
  live blocks are disjoint in the target, so at most two exposed live blocks
  contain an address (with one-past-the-end), and then it is the end of one
  and the start of the other.
* `PtrEq` results agree with comparing target addresses: in the
  deterministic cases, pointers into different live blocks that are not in
  the one-past/start shapes have different target addresses.
* `PtrAdd` is 64-bit addition on target addresses.
-/

namespace VerifiedCC.Spike.Bridge

open VerifiedCC.Sem Flat

variable {ta : TA} {lo top sp : Nat} {m : Mem} {f : FMem}

namespace Inv

theorem cand_ta (hI : Inv ta lo top sp m f) {v : Nat} {b : BlockId} {blk : Block} {a : Nat}
    (h : Mem.Cand m v b blk a) : ta b = some a :=
  hI.revealed b blk a h.1 h.2.2.2.1

theorem intToPtr_tgt (hI : Inv ta lo top sp m f) {v : BitVec 64} {p : Ptr} (h : Mem.IntToPtr m v p) :
    PtrTgt ta m p v.toNat := by
  cases h with
  | none => rfl
  | one hc _ =>
    obtain ⟨hb, -, -, -, h1, h2⟩ := id hc
    exact ⟨_, _, hb, hI.cand_ta hc, by omega, by omega⟩
  | two hc₁ hc₂ he₁ he₂ =>
    refine ⟨_, _, _, hc₁.1, hc₂.1, hI.cand_ta hc₁, ?_, he₁, hc₁.2.2.1, hc₂.2.2.1⟩
    rw [he₂]; exact hI.cand_ta hc₂

theorem intToPtr_exists (hI : Inv ta lo top sp m f) (v : BitVec 64) : ∃ p, Mem.IntToPtr m v p := by
  by_cases h0 : ∃ b blk a, Mem.Cand m v.toNat b blk a
  · obtain ⟨b, blk, a, hc⟩ := h0
    by_cases h1 : ∀ b' blk' a', Mem.Cand m v.toNat b' blk' a' → b' = b
    · exact ⟨_, .one hc h1⟩
    · have : ∃ b' blk' a', Mem.Cand m v.toNat b' blk' a' ∧ b' ≠ b := by
        apply Classical.byContradiction; intro hne
        exact h1 fun b' blk' a' hc' => Classical.byContradiction fun hb => hne ⟨b', blk', a', hc', hb⟩
      obtain ⟨b', blk', a', hc', hne⟩ := this
      have := hI.disjoint_alive (Ne.symm hne) hc.1 hc'.1 hc.2.1 hc'.2.1 (hI.cand_ta hc) (hI.cand_ta hc')
      obtain ⟨-, -, -, -, h1, h2⟩ := id hc
      obtain ⟨-, -, -, -, h1', h2'⟩ := id hc'
      rcases this with h | h
      · exact ⟨_, .two hc hc' (by omega) (by omega)⟩
      · exact ⟨_, .two hc' hc (by omega) (by omega)⟩
  · exact ⟨_, .none fun b blk a hc => h0 ⟨b, blk, a, hc⟩⟩

theorem tgt_pos (hI : Inv ta lo top sp m f) {b : BlockId} {off t : Nat} (hp : PtrTgt ta m (.blk b off) t) :
    0 < t := by
  obtain ⟨blk, a, hb, hta, -, rfl⟩ := hp
  obtain ⟨a', hta', -, hpos, -⟩ := hI.placed b blk hb
  rw [hta] at hta'; cases hta'; omega

/-- The target address of a live block is a possible placement. -/
theorem canPlace (hI : Inv ta lo top sp m f) {b : BlockId} {blk : Block} {a : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ha : ta b = some a) : Mem.CanPlace m b a := by
  refine ⟨blk, hb, ?_⟩
  cases hadd : blk.addr with
  | none => exact Or.inr ⟨rfl, hI.validAddr hb hal ha⟩
  | some a' =>
    have := hI.revealed b blk a' hb hadd
    rw [ha] at this; cases this; exact Or.inl rfl

/-- The key fact for `PtrEq.unknownNe`: the target placement is one of the
placements `MayAlias` considers. -/
theorem tgt_ne_of_not_mayAlias (hI : Inv ta lo top sp m f) {p q : Ptr} {t₁ t₂ : Nat}
    (hp : PtrTgt ta m p t₁) (hq : PtrTgt ta m q t₂) (hlp : Mem.LivePtr m p) (hlq : Mem.LivePtr m q)
    (hns : ∀ b o₁ o₂, ¬ (p = .blk b o₁ ∧ q = .blk b o₂))
    (hun : m.ptrAddr p = none ∨ m.ptrAddr q = none) (hna : ¬ Mem.MayAlias m p q) : t₁ ≠ t₂ := by
  intro heq
  subst heq
  -- The address of a pointer that is not a `blk` pointer is known.
  have known : ∀ r t, PtrTgt ta m r t → Mem.LivePtr m r → (∀ b o, r ≠ .blk b o) → m.ptrAddr r = some t := by
    intro r t hr hl hnb
    cases r with
    | blk b o => exact absurd rfl (hnb b o)
    | addr a => simp [Mem.ptrAddr, show t = a.toNat from hr]
    | amb b₁ b₂ => exact hI.ptrAddr_amb hr hl
  cases p with
  | blk b o =>
    obtain ⟨blk, a, hb, hta, ho, h1⟩ := hp
    obtain ⟨c, hc, hal⟩ := hlp; rw [hb] at hc; cases hc
    cases q with
    | blk b' o' =>
      have hne : b ≠ b' := fun h => hns b o o' ⟨rfl, by rw [h]⟩
      obtain ⟨blk', a', hb', hta', ho', h2⟩ := hq
      obtain ⟨c', hc', hal'⟩ := hlq; rw [hb'] at hc'; cases hc'
      refine hna (Or.inl ⟨b, o, b', o', a, a', rfl, rfl, hI.canPlace hb hal hta, hI.canPlace hb' hal' hta',
        fun x y hx hy => ?_, by omega⟩)
      rw [hb] at hx; cases hx; rw [hb'] at hy; cases hy
      exact hI.disjoint_alive hne hb hb' hal hal' hta hta'
    | _ =>
      exact hna (Or.inr (Or.inl ⟨b, o, a, _, rfl, known _ _ hq hlq (by simp), hI.canPlace hb hal hta, h1.symm⟩))
  | _ =>
    cases q with
    | blk b o =>
      obtain ⟨blk, a, hb, hta, ho, h1⟩ := hq
      obtain ⟨c, hc, hal⟩ := hlq; rw [hb] at hc; cases hc
      exact hna (Or.inr (Or.inr ⟨b, o, a, _, rfl, known _ _ hp hlp (by simp), hI.canPlace hb hal hta, h1.symm⟩))
    | _ =>
      rw [known _ _ hp hlp (by simp), known _ _ hq hlq (by simp)] at hun
      simp at hun

theorem beq_eq_decide' (a b : Nat) : (a == b) = decide (a = b) := by
  by_cases h : a = b <;> simp [h]

/-- Pointer comparison: whenever the source can compare, it can return the
result of comparing target addresses. -/
theorem ptrEq (hI : Inv ta lo top sp m f) {p q : Ptr} {t₁ t₂ : Nat} {r : Bool}
    (hp : PtrTgt ta m p t₁) (hq : PtrTgt ta m q t₂) (h : Mem.PtrEq m p q r) :
    Mem.PtrEq m p q (decide (t₁ = t₂)) := by
  cases h with
  | @sameBlock b o₁ o₂ hal =>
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
    have := hI.tgt_ne_of_not_mayAlias hp hq hlp hlq hns hun hna
    simp only [this, decide_false]; exact .unknownNe hlp hlq hns hun hna
  | unknownMay hlp hlq hns hun hma => exact .unknownMay hlp hlq hns hun hma

/-- Pointer arithmetic is 64-bit addition of target addresses. -/
theorem ptrAdd_tgt (_hI : Inv ta lo top sp m f) {p p' : Ptr} {t : Nat} {n : BitVec 64}
    (hp : PtrTgt ta m p t) (h : Mem.PtrAdd m p n.toInt p') :
    ∃ t', PtrTgt ta m p' t' ∧ BitVec.ofNat 64 t + n = BitVec.ofNat 64 t' := by
  generalize hk : n.toInt = k at h
  cases h with
  | @blk b off _ blk hb _ h0 h1 =>
    obtain ⟨blk', a, hb', hta, -, rfl⟩ := hp
    rw [hb] at hb'; cases hb'
    refine ⟨a + ((off : Int) + k).toNat, ⟨blk, a, hb, hta, by omega, rfl⟩, ?_⟩
    subst hk; exact ofNat_add_toInt a off n h0
  | ambZero =>
    rw [toInt_eq_zero hk]; exact ⟨t, hp, by simp⟩
  | @ambUp b₁ b₂ _ _ blk hb _ h0 h1 =>
    obtain ⟨-, blk₂, -, -, hb₂, -, hta, -⟩ := hp
    rw [hb] at hb₂; cases hb₂
    refine ⟨t + k.toNat, ⟨blk, t, hb, hta, by omega, rfl⟩, ?_⟩
    subst hk
    have := ofNat_add_toInt t 0 n (by simp; omega)
    simpa using this
  | @ambDown b₁ b₂ _ _ blk hb _ h0 h1 =>
    obtain ⟨blk₁, -, a₁, hb₁, -, hta₁, -, rfl, -⟩ := hp
    rw [hb] at hb₁; cases hb₁
    refine ⟨a₁ + ((blk.size : Int) + k).toNat, ⟨blk, a₁, hb, hta₁, by omega, rfl⟩, ?_⟩
    subst hk; exact ofNat_add_toInt a₁ blk.size n h1
  | addrZero =>
    rw [toInt_eq_zero hk]; exact ⟨t, hp, by simp⟩

end Inv

end VerifiedCC.Spike.Bridge
