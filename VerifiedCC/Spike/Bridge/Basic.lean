/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.Flat

/-!
# The memory bridge: bytes, bit vectors and lists

Elementary facts used by the bridge proof: the little-endian encoding
round-trips, pointer arithmetic on target addresses agrees with 64-bit
addition, and `mapM` over lists.
-/

namespace VerifiedCC.Spike.Bridge

open Flat

theorem ofBytes_bytesOf (v : BitVec 64) : Mem.ofBytes (Mem.bytesOf v) = v := by
  simp [Mem.ofBytes, Mem.bytesOf, List.range, List.range.loop, List.zipIdx]
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  by_cases h1 : i < 8 <;> by_cases h2 : i < 16 <;> by_cases h3 : i < 24 <;> by_cases h4 : i < 32 <;>
    by_cases h5 : i < 40 <;> by_cases h6 : i < 48 <;> by_cases h7 : i < 56 <;>
    simp (disch := omega) [h1, h2, h3, h4, h5, h6, h7, hi, decide_eq_true, decide_eq_false]

/-- Eight bytes round-trip through their 64-bit value. -/
theorem bytesOf_ofBytes {ws : List (BitVec 8)} (h : ws.length = 8) : Mem.bytesOf (Mem.ofBytes ws) = ws := by
  match ws, h with
  | [b0, b1, b2, b3, b4, b5, b6, b7], _ =>
    simp only [Mem.bytesOf, Mem.ofBytes, List.zipIdx, List.range, List.range.loop, List.map, List.foldl,
      List.cons.injEq, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    · apply BitVec.eq_of_getLsbD_eq
      intro i hi
      simp [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
      simp (disch := omega) [hi, decide_eq_true, decide_eq_false]

/-- The low byte of a word is its truncation. -/
theorem bytesOf_getD_zero (w : BitVec 64) : (Mem.bytesOf w).getD 0 0 = w.truncate 8 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp [Mem.bytesOf, List.range, List.range.loop, hi]

theorem ofBytes_single (b : BitVec 8) : Mem.ofBytes [b] = b.zeroExtend 64 := by
  simp [Mem.ofBytes, List.zipIdx]

theorem length_bytesOf (v : BitVec 64) : (Mem.bytesOf v).length = 8 := by simp [Mem.bytesOf]

theorem ofNat_toNat {t : Nat} (h : t < 2 ^ 64) : (BitVec.ofNat 64 t).toNat = t := by
  simp [BitVec.toNat_ofNat]; omega

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [ofNat_toNat ha, ofNat_toNat hb] at this

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨ofNat_inj ha hb, fun h => h ▸ rfl⟩

theorem ofNat_toNat_bv (a : BitVec 64) : BitVec.ofNat 64 a.toNat = a := by simp

/-- Pointer arithmetic on target addresses is 64-bit addition. -/
theorem ofNat_add_toInt (x off : Nat) (n : BitVec 64) (h : 0 ≤ (off : Int) + n.toInt) :
    BitVec.ofNat 64 (x + off) + n = BitVec.ofNat 64 (x + ((off : Int) + n.toInt).toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  have hn := n.isLt
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  split <;> rename_i hc <;> simp at hc ⊢ <;> omega

theorem toInt_eq_zero {n : BitVec 64} (h : n.toInt = 0) : n = 0 := by
  have := BitVec.toInt_inj (x := n) (y := 0)
  exact this.1 (by simpa using h)

/-! ### `mapM` over lists -/

/-- Two lists related elementwise. -/
inductive LRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop
  | nil : LRel R [] []
  | cons {a b as bs} : R a b → LRel R as bs → LRel R (a :: as) (b :: bs)

theorem LRel.imp {α β : Type} {R S : α → β → Prop} (h : ∀ a b, R a b → S a b) {as : List α} {bs : List β}
    (hr : LRel R as bs) : LRel S as bs := by
  induction hr with
  | nil => exact .nil
  | cons hab _ ih => exact .cons (h _ _ hab) ih

theorem LRel.length_eq {α β : Type} {R : α → β → Prop} {as : List α} {bs : List β} (hr : LRel R as bs) :
    as.length = bs.length := by
  induction hr with
  | nil => rfl
  | cons _ _ ih => simp [ih]

/-- Counting: removing an element from a filter shortens it. -/
theorem filter_length_le {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, q x = true → p x = true) → (l.filter q).length ≤ (l.filter p).length
  | [], _ => Nat.le_refl _
  | y :: l, h => by
    have ih := filter_length_le p q l fun x hx => h x (by simp [hx])
    cases hq : q y <;> cases hp : p y <;> simp [hq, hp]
    · exact ih
    · omega
    · simp [h y (by simp) hq] at hp
    · exact ih

theorem filter_length_lt {α : Type} (p q : α → Bool) :
    ∀ l : List α, (∀ x ∈ l, q x = true → p x = true) → ∀ x₀ ∈ l, p x₀ = true → q x₀ = false →
      (l.filter q).length < (l.filter p).length
  | [], _, _, hx, _, _ => by simp at hx
  | y :: l, h, x₀, hx, hpx, hqx => by
    have hle := filter_length_le p q l fun x hx => h x (by simp [hx])
    rcases List.mem_cons.1 hx with rfl | hx
    · simp [hpx, hqx]; omega
    · have ih := filter_length_lt p q l (fun x hx => h x (by simp [hx])) x₀ hx hpx hqx
      cases hq : q y <;> cases hp : p y <;> simp [hq, hp]
      · omega
      · omega
      · simp [h y (by simp) hq] at hp
      · omega

theorem mapM_eq_some_iff {α β : Type} (g : α → Option β) :
    ∀ (l : List α) (bs : List β), l.mapM g = some bs ↔
      ∃ h : bs.length = l.length, ∀ i (hi : i < l.length), g l[i] = some (bs[i]'(h ▸ hi))
  | [], bs => by
    cases bs <;> simp
  | a :: l, bs => by
    rw [List.mapM_cons]
    cases hga : g a with
    | none =>
      simp only [Option.bind_eq_bind, Option.bind_none, reduceCtorEq, false_iff, not_exists]
      intro h hall
      have := hall 0 (by simp)
      simp [hga] at this
    | some b =>
      cases hl : l.mapM g with
      | none =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.bind_none, reduceCtorEq, false_iff,
          not_exists]
        intro h hall
        cases bs with
        | nil => simp at h
        | cons b' bs =>
          have := (mapM_eq_some_iff g l bs).2 ⟨by simpa using h, fun i hi => by
            have := hall (i + 1) (by simp; omega)
            simp only [List.getElem_cons_succ] at this
            exact this⟩
          rw [hl] at this; cases this
      | some bs' =>
        simp only [Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq]
        have ih := (mapM_eq_some_iff g l bs').1 hl
        constructor
        · rintro rfl
          obtain ⟨h, hall⟩ := ih
          refine ⟨by simp [h], fun i hi => ?_⟩
          cases i with
          | zero => simpa using hga
          | succ i => simpa using hall i (by simp at hi; omega)
        · rintro ⟨h, hall⟩
          cases bs with
          | nil => simp at h
          | cons b' bs =>
            have h0 := hall 0 (by simp)
            simp [hga] at h0
            subst h0
            have := (mapM_eq_some_iff g l bs).2 ⟨by simpa using h, fun i hi => by
              have := hall (i + 1) (by simp; omega)
              simp only [List.getElem_cons_succ] at this
              exact this⟩
            rw [hl] at this; cases this; rfl

theorem mapM_some_of {α β : Type} (g : α → Option β) :
    ∀ l : List α, (∀ a ∈ l, (g a).isSome) → ∃ bs, l.mapM g = some bs
  | [], _ => ⟨[], rfl⟩
  | a :: l, h => by
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.1 (h a (by simp))
    obtain ⟨bs, hbs⟩ := mapM_some_of g l fun x hx => h x (by simp [hx])
    exact ⟨b :: bs, by simp [List.mapM_cons, hb, hbs]⟩

theorem mapM_none_of {α β : Type} (g : α → Option β) :
    ∀ l : List α, (∃ a ∈ l, g a = none) → l.mapM g = none
  | [], h => by simp at h
  | a :: l, h => by
    rw [List.mapM_cons]
    cases hga : g a with
    | none => rfl
    | some b =>
      have : l.mapM g = none := mapM_none_of g l (by
        obtain ⟨x, hx, hgx⟩ := h
        rcases List.mem_cons.1 hx with rfl | hx
        · rw [hga] at hgx; cases hgx
        · exact ⟨x, hx, hgx⟩)
      simp [this]

end VerifiedCC.Spike.Bridge
