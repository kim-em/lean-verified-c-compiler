/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.FlatMem

/-!
# The memory bridge: bytes, bit vectors and lists

Elementary facts used by the bridge: the little-endian encodings of the C
semantics (`C.bytesOfInt`, `C.natOfBytes`, `C.intOfBytes`) and of flat
memory (`Flat.bytesOf`, `Flat.ofBytes`) agree and round-trip, and
`mapM` over lists. The list lemmas are the spike's
(`Spike/Bridge/Basic.lean`), copied so that this development does not
depend on the spike.
-/

namespace VerifiedCC.Bridge

open Flat

/-! ### Little-endian bytes -/

theorem natOfBytes_lt : ∀ bs : List (BitVec 8), C.natOfBytes bs < 2 ^ (8 * bs.length)
  | [] => by simp [C.natOfBytes]
  | b :: bs => by
    have ih := natOfBytes_lt bs
    have hb := b.isLt
    simp only [C.natOfBytes, List.length_cons]
    rw [show 8 * (bs.length + 1) = 8 * bs.length + 8 by omega, Nat.pow_add]
    have e : (2 : Nat) ^ 8 = 256 := rfl
    rw [e]
    have : 256 * (C.natOfBytes bs + 1) ≤ 2 ^ (8 * bs.length) * 256 := by
      rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ ih
    omega

theorem natOfBytes_byte : ∀ (bs : List (BitVec 8)) (i : Nat) (hi : i < bs.length),
    C.natOfBytes bs / 2 ^ (8 * i) % 256 = (bs[i]).toNat
  | b :: bs, 0, _ => by
    simp only [C.natOfBytes, Nat.mul_zero, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]
    have := b.isLt; omega
  | b :: bs, i + 1, hi => by
    simp only [C.natOfBytes, List.getElem_cons_succ]
    have hb := b.isLt
    rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    have : (b.toNat + 256 * C.natOfBytes bs) / 2 ^ 8 = C.natOfBytes bs := by
      have : (2 : Nat) ^ 8 = 256 := rfl
      rw [this]; omega
    rw [this]
    exact natOfBytes_byte bs i (by simp at hi; omega)

/-- Byte `i` of a bit vector, as `extractLsb'` gives it. -/
theorem extractLsb'_toNat {w : Nat} (x : BitVec w) (i : Nat) :
    (x.extractLsb' (8 * i) 8).toNat = x.toNat / 2 ^ (8 * i) % 256 := by
  simp [BitVec.extractLsb', Nat.shiftRight_eq_div_pow]

/-- Flat bytes round-trip: the bytes of the vector spelled by `ws` are `ws`. -/
theorem bytesOf_ofBytes {ws : List (BitVec 8)} {n : Nat} (hn : ws.length = n) :
    bytesOf (ofBytes (8 * n) ws) n = ws := by
  subst hn
  apply List.ext_getElem (by simp [bytesOf])
  intro i h1 h2
  apply BitVec.eq_of_toNat_eq
  simp only [bytesOf, List.getElem_map, List.getElem_range]
  rw [extractLsb'_toNat]
  simp only [ofBytes, BitVec.toNat_ofNat]
  rw [Nat.mod_eq_of_lt (natOfBytes_lt ws)]
  exact natOfBytes_byte ws i h2

theorem length_bytesOf {w : Nat} (x : BitVec w) (n : Nat) : (bytesOf x n).length = n := by simp [bytesOf]

/-- The C semantics' bytes of an integer are the flat bytes of its bit vector. -/
theorem bytesOfInt_eq (n : Nat) (v : Int) : C.bytesOfInt n v = bytesOf (BitVec.ofInt (8 * n) v) n := rfl

theorem pow_succ_bytes (n : Nat) : 2 ^ (8 * (n + 1)) = 2 ^ (8 * n) * 256 := by
  rw [show 8 * (n + 1) = 8 * n + 8 by omega, Nat.pow_add]

theorem natOfBytes_bytesOf {w : Nat} (x : BitVec w) (n : Nat) (hn : w = 8 * n) :
    C.natOfBytes (bytesOf x n) = x.toNat := by
  subst hn
  induction n with
  | zero => have := x.isLt; simp [bytesOf, C.natOfBytes] at this ⊢; omega
  | succ n ih =>
    have key : bytesOf x (n + 1) = x.extractLsb' 0 8 :: bytesOf (BitVec.ofNat (8 * n) (x.toNat / 256)) n := by
      simp only [bytesOf, List.range_succ_eq_map, List.map_cons, List.map_map, Nat.mul_zero, List.cons.injEq,
        true_and]
      apply List.map_congr_left
      intro i _
      apply BitVec.eq_of_toNat_eq
      simp only [Function.comp, extractLsb'_toNat]
      rw [show 8 * (i + 1) = 8 + 8 * i by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul, BitVec.toNat_ofNat]
      have hx := x.isLt
      have := pow_succ_bytes n
      have : x.toNat / 256 < 2 ^ (8 * n) := by omega
      rw [Nat.mod_eq_of_lt this]
    rw [key]
    simp only [C.natOfBytes]
    rw [ih]
    have h0 := extractLsb'_toNat x 0
    simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one] at h0
    rw [h0, BitVec.toNat_ofNat]
    have hx := x.isLt
    have := pow_succ_bytes n
    have : x.toNat / 256 < 2 ^ (8 * n) := by omega
    rw [Nat.mod_eq_of_lt this]; omega

/-- The vector spelled by the flat bytes of `x` is `x`. -/
theorem ofBytes_bytesOf {n : Nat} (x : BitVec (8 * n)) : ofBytes (8 * n) (bytesOf x n) = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [ofBytes, BitVec.toNat_ofNat, natOfBytes_bytesOf x n rfl]
  exact Nat.mod_eq_of_lt x.isLt

/-- The C semantics' integer reading of bytes, as a bit vector, is the
flat reading. -/
theorem ofInt_intOfBytes (s : Bool) (bs : List (BitVec 8)) :
    BitVec.ofInt (8 * bs.length) (C.intOfBytes s bs) = ofBytes (8 * bs.length) bs := by
  unfold C.intOfBytes ofBytes
  cases s
  · simp
  · simp

theorem ofNat_toNat {t : Nat} (h : t < 2 ^ 64) : (BitVec.ofNat 64 t).toNat = t := by
  simp [BitVec.toNat_ofNat]; omega

theorem ofNat_inj {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64)
    (h : BitVec.ofNat 64 a = BitVec.ofNat 64 b) : a = b := by
  have := congrArg BitVec.toNat h
  rwa [ofNat_toNat ha, ofNat_toNat hb] at this

theorem ofNat_eq_iff {a b : Nat} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    BitVec.ofNat 64 a = BitVec.ofNat 64 b ↔ a = b :=
  ⟨ofNat_inj ha hb, fun h => h ▸ rfl⟩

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

end VerifiedCC.Bridge
