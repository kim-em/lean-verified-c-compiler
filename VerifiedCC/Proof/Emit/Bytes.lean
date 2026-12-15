/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Machine

/-!
# Emission proof toolkit: bytes and words

Generalised from the spike's `CodegenProof/Bytes.lean` (a copy; the
spike's file is unchanged). Kraken's memory (`Mem.loadInt`,
`Mem.storeInt`, over `UInt8` and wrapping `BitVec 64` addresses), the open
process's `byte` and `load64`, and the byte lists `readBytes`, `ofBytes`
and `bytesOf` defined here all describe the same little-endian words;
this file proves them equal.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Target.X64

/-- Read `n` mapped bytes. -/
def readBytes (m : Nat → Option (BitVec 8)) (a n : Nat) : Option (List (BitVec 8)) :=
  (List.range n).mapM fun i => m (a + i)

/-- Little-endian bytes of a 64-bit value. -/
def bytesOf (v : BitVec 64) : List (BitVec 8) := (List.range 8).map fun i => v.extractLsb' (8 * i) 8

/-- The 64-bit value of little-endian bytes. -/
def ofBytes (bs : List (BitVec 8)) : BitVec 64 :=
  (bs.zipIdx.map fun (b, i) => b.zeroExtend 64 <<< (8 * i)).foldl (· ||| ·) 0

theorem ite_t {α : Sort _} {c : Prop} [Decidable c] (h : c) (a b : α) : (if c then a else b) = a := by
  simp [h]
theorem ite_f {α : Sort _} {c : Prop} [Decidable c] (h : ¬ c) (a b : α) : (if c then a else b) = b := by
  simp [h]

theorem zero_getLsbD (i : Nat) : (0 : BitVec 64).getLsbD i = false := by simp

/-- Eight bytes, little-endian. -/
def cat8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) : BitVec 64 := b7 ++ b6 ++ b5 ++ b4 ++ b3 ++ b2 ++ b1 ++ b0

theorem ofBytes_eq (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    ofBytes [b0, b1, b2, b3, b4, b5, b6, b7] = cat8 b0 b1 b2 b3 b4 b5 b6 b7 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ofBytes, cat8, List.zipIdx, List.map, List.foldl, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_append, BitVec.getLsbD_setWidth]
  have : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨
    (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases this with h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [decide_eq_true, decide_eq_false, ite_t, ite_f, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Nat.sub_zero, zero_getLsbD,
    BitVec.getLsbD_of_ge, Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, Nat.sub_sub, Nat.reduceSub]

theorem ofBytes_bytesOf (v : BitVec 64) : ofBytes (bytesOf v) = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  simp only [ofBytes, bytesOf, List.range, List.range.loop, List.zipIdx, List.map, List.foldl,
    BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth, BitVec.getLsbD_extractLsb']
  have : i < 8 ∨ (8 ≤ i ∧ i < 16) ∨ (16 ≤ i ∧ i < 24) ∨ (24 ≤ i ∧ i < 32) ∨ (32 ≤ i ∧ i < 40) ∨
    (40 ≤ i ∧ i < 48) ∨ (48 ≤ i ∧ i < 56) ∨ (56 ≤ i ∧ i < 64) := by omega
  rcases this with h | h | h | h | h | h | h | h <;>
  simp (disch := omega) only [decide_eq_true, decide_eq_false, ite_t, ite_f, Bool.not_true, Bool.not_false,
    Bool.false_and, Bool.true_and, Bool.or_false, Bool.false_or, Nat.sub_zero, zero_getLsbD,
    BitVec.getLsbD_of_ge, Nat.mul_zero, Nat.zero_add, Nat.reduceMul, Nat.reduceAdd, Nat.sub_sub, Nat.reduceSub,
    Nat.add_sub_cancel']

theorem toNat_app {m n : Nat} (x : BitVec m) (y : BitVec n) : (x ++ y).toNat = x.toNat * 2 ^ n + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem cat8_toNat (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    (cat8 b0 b1 b2 b3 b4 b5 b6 b7).toNat = b0.toNat + 256 * (b1.toNat + 256 * (b2.toNat + 256 * (b3.toNat +
      256 * (b4.toNat + 256 * (b5.toNat + 256 * (b6.toNat + 256 * b7.toNat)))))) := by
  simp only [cat8, toNat_app]
  omega

theorem bytesOf_cat8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    bytesOf (cat8 b0 b1 b2 b3 b4 b5 b6 b7) = [b0, b1, b2, b3, b4, b5, b6, b7] := by
  simp only [bytesOf, List.range, List.range.loop, List.map, List.cons.injEq, and_true]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.extractLsb'_toNat, cat8_toNat, Nat.shiftRight_eq_div_pow]
    omega

theorem ofInt_ofBytes8 (b0 b1 b2 b3 b4 b5 b6 b7 : BitVec 8) :
    BitVec.ofInt 64 (Int.ofBytes [UInt8.ofBitVec b0, UInt8.ofBitVec b1, UInt8.ofBitVec b2, UInt8.ofBitVec b3,
      UInt8.ofBitVec b4, UInt8.ofBitVec b5, UInt8.ofBitVec b6, UInt8.ofBitVec b7]) = cat8 b0 b1 b2 b3 b4 b5 b6 b7 := by
  apply BitVec.eq_of_toNat_eq
  rw [cat8_toNat, BitVec.toNat_ofInt]
  simp only [Int.ofBytes, List.foldr, UInt8.toNat_ofBitVec]
  have := b0.isLt; have := b1.isLt; have := b2.isLt; have := b3.isLt
  have := b4.isLt; have := b5.isLt; have := b6.isLt; have := b7.isLt
  omega

theorem ofInt_ofBytes1 (b : BitVec 8) : BitVec.ofInt 8 (Int.ofBytes [UInt8.ofBitVec b]) = b := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt]
  simp only [Int.ofBytes, List.foldr, UInt8.toNat_ofBitVec]
  have := b.isLt
  omega

/-- The bytes Kraken stores for a 64-bit value are the flat machine's. -/
theorem toBytes8 (v : BitVec 64) : (Int.toBytes 8 v.toInt).map (·.toBitVec) = bytesOf v := by
  have h := BitVec.ofInt_ofBytes_toBytes 64 8 rfl v
  simp only [Int.toBytes] at h ⊢
  generalize v.toInt = x at h ⊢
  have h2 := ofInt_ofBytes8 (Int.toNat (x.take 8)).toUInt8.toBitVec (Int.toNat ((x / 256).take 8)).toUInt8.toBitVec
    (Int.toNat ((x / 256 / 256).take 8)).toUInt8.toBitVec (Int.toNat ((x / 256 / 256 / 256).take 8)).toUInt8.toBitVec
    (Int.toNat ((x / 256 / 256 / 256 / 256).take 8)).toUInt8.toBitVec
    (Int.toNat ((x / 256 / 256 / 256 / 256 / 256).take 8)).toUInt8.toBitVec
    (Int.toNat ((x / 256 / 256 / 256 / 256 / 256 / 256).take 8)).toUInt8.toBitVec
    (Int.toNat ((x / 256 / 256 / 256 / 256 / 256 / 256 / 256).take 8)).toUInt8.toBitVec
  simp only [UInt8.ofBitVec_toBitVec] at h2
  rw [h2] at h
  rw [← h, bytesOf_cat8]
  rfl

theorem toBytes1 (v : BitVec 8) : (Int.toBytes 1 v.toInt).map (·.toBitVec) = [v] := by
  have h := BitVec.ofInt_ofBytes_toBytes 8 1 rfl v
  simp only [Int.toBytes] at h ⊢
  generalize v.toInt = x at h ⊢
  have h2 := ofInt_ofBytes1 (Int.toNat (x.take 8)).toUInt8.toBitVec
  simp only [UInt8.ofBitVec_toBitVec] at h2
  rw [h2] at h
  simp [h]

theorem load64_cat8 (m : DataMem) (a : Nat) :
    load64 m a = (readBytes (byte m) a 8).map ofBytes := by
  have : readBytes (byte m) a 8 = (do
      let b0 ← byte m a; let b1 ← byte m (a+1); let b2 ← byte m (a+2); let b3 ← byte m (a+3)
      let b4 ← byte m (a+4); let b5 ← byte m (a+5); let b6 ← byte m (a+6); let b7 ← byte m (a+7)
      pure [b0, b1, b2, b3, b4, b5, b6, b7]) := by
    simp [readBytes, List.range, List.range.loop, List.mapM, List.mapM.loop]
  rw [this, load64]
  cases byte m a <;> cases byte m (a+1) <;> cases byte m (a+2) <;> cases byte m (a+3) <;>
    cases byte m (a+4) <;> cases byte m (a+5) <;> cases byte m (a+6) <;> cases byte m (a+7) <;>
    simp [ofBytes_eq, cat8]

/-! ### Kraken's loads and stores through `byte` -/

theorem mapM_range_none {β : Type} {f : Nat → Option β} : ∀ n, (List.range n).mapM f = none → ∃ k < n, f k = none := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    intro h
    rw [List.range_succ, List.mapM_append] at h
    cases h1 : (List.range n).mapM f with
    | none => obtain ⟨k, hk, h⟩ := ih h1; exact ⟨k, by omega, h⟩
    | some l =>
      rw [h1] at h
      cases h2 : f n with
      | none => exact ⟨n, by omega, h2⟩
      | some b => simp [h2] at h

theorem mapM_range_some {β : Type} {f : Nat → Option β} : ∀ n l, (List.range n).mapM f = some l →
    l.length = n ∧ ∀ k, k < n → f k = l[k]? := by
  intro n
  induction n with
  | zero => intro l h; simp at h; subst h; simp
  | succ n ih =>
    intro l h
    rw [List.range_succ, List.mapM_append] at h
    cases h1 : (List.range n).mapM f with
    | none => simp [h1] at h
    | some l₁ =>
      cases h2 : f n with
      | none => simp [h1, h2] at h
      | some b =>
        simp [h1, h2] at h
        subst h
        obtain ⟨hl, hk⟩ := ih l₁ h1
        refine ⟨by simp [hl], fun k hk' => ?_⟩
        by_cases hkn : k < n
        · rw [hk k hkn, List.getElem?_append_left (by omega)]
        · have : k = n := by omega
          subst this; rw [h2, List.getElem?_append_right (by omega)]; simp [hl]

theorem mapM_range_of {β : Type} {f : Nat → Option β} : ∀ n (l : List β), l.length = n →
    (∀ k, k < n → f k = l[k]?) → (List.range n).mapM f = some l := by
  intro n
  induction n with
  | zero => intro l hl _; cases l <;> simp_all
  | succ n ih =>
    intro l hl hk
    rw [List.range_succ, List.mapM_append]
    have hl' : (l.take n).length = n := by simp; omega
    rw [ih (l.take n) hl' (fun k hkn => by rw [hk k (by omega), List.getElem?_take_of_lt hkn])]
    have hn : f n = some l[n] := by rw [hk n (by omega), List.getElem?_eq_getElem]
    simp only [List.mapM_cons, List.mapM_nil, hn]
    simp
    conv => rhs; rw [← List.take_append_drop n l]
    congr
    rw [List.drop_eq_getElem_cons (by omega)]
    simp [List.drop_eq_nil_of_le (show l.length ≤ n + 1 by omega)]

theorem byte_lt {m : DataMem} {a : Nat} {b : BitVec 8} (h : byte m a = some b) : a < 2 ^ 64 := by
  unfold byte at h; split at h
  · assumption
  · cases h

theorem get_of_byte {m : DataMem} {a : Nat} {b : BitVec 8} (h : byte m a = some b) :
    m.get? (BitVec.ofNat 64 a) = some (UInt8.ofBitVec b) := by
  have ha := byte_lt h
  unfold byte at h; rw [ite_t ha] at h
  cases hg : m.get? (BitVec.ofNat 64 a) with
  | none => rw [hg] at h; cases h
  | some u => rw [hg] at h; simp at h; subst h; simp

theorem get_none_of_byte {m : DataMem} {a : Nat} (h : byte m a = none) (ha : a < 2 ^ 64) :
    m.get? (BitVec.ofNat 64 a) = none := by
  unfold byte at h; rw [ite_t ha] at h
  cases hg : m.get? (BitVec.ofNat 64 a) with
  | none => rfl
  | some u => rw [hg] at h; cases h

theorem loadBytes_eq (m : DataMem) (A n : Nat) :
    Mem.loadBytes m (BitVec.ofNat 64 A) n = (List.range n).mapM fun i => m.get? (BitVec.ofNat 64 (A + i)) := by
  unfold Mem.loadBytes
  rw [List.mapM_map]
  congr 1
  funext i
  simp [BitVec.ofNat_add]

/-- A load of `n` mapped bytes. -/
theorem loadInt_some {m : DataMem} {A n : Nat} {bs : List (BitVec 8)}
    (h : readBytes (byte m) A n = some bs) :
    Mem.loadInt m (BitVec.ofNat 64 A) n = some (Int.ofBytes (bs.map UInt8.ofBitVec)) := by
  obtain ⟨hl, hk⟩ := mapM_range_some n bs h
  unfold Mem.loadInt
  rw [loadBytes_eq]
  have : (List.range n).mapM (fun i => m.get? (BitVec.ofNat 64 (A + i))) = some (bs.map UInt8.ofBitVec) := by
    apply mapM_range_of n _ (by simp [hl])
    intro k hkn
    have := hk k hkn
    obtain ⟨b, hb⟩ : ∃ b, bs[k]? = some b := ⟨bs[k], List.getElem?_eq_getElem (by omega)⟩
    rw [hb] at this
    rw [get_of_byte this, List.getElem?_map, hb]; rfl
  rw [this]; rfl

theorem loadInt_some' {m : DataMem} {a : BitVec 64} {n : Nat} {bs : List (BitVec 8)}
    (h : readBytes (byte m) a.toNat n = some bs) :
    Mem.loadInt m a n = some (Int.ofBytes (bs.map UInt8.ofBitVec)) := by
  have := loadInt_some h
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem mapM_none_of {β : Type} {f : Nat → Option β} {n k : Nat} (hk : k < n) (h : f k = none) :
    (List.range n).mapM f = none := by
  cases hm : (List.range n).mapM f with
  | none => rfl
  | some l =>
    obtain ⟨hl, hk'⟩ := mapM_range_some n l hm
    rw [hk' k hk, List.getElem?_eq_getElem (by omega)] at h; cases h

/-- A load that reaches an unmapped byte finds none (the last byte of the
address space is unmapped, so a wrapping access does too). -/
theorem loadInt_none {m : DataMem} {A n : Nat} (hr : readBytes (byte m) A n = none)
    (htop : byte m (2 ^ 64 - 1) = none) (hA : A < 2 ^ 64) :
    Mem.loadInt m (BitVec.ofNat 64 A) n = none := by
  obtain ⟨k, hk, hb⟩ := mapM_range_none n hr
  unfold Mem.loadInt; rw [loadBytes_eq]
  by_cases hw : A + k < 2 ^ 64
  · rw [mapM_none_of hk (get_none_of_byte hb hw)]; rfl
  · have : A + (2 ^ 64 - 1 - A) = 2 ^ 64 - 1 := by omega
    rw [mapM_none_of (k := 2 ^ 64 - 1 - A) (by omega) (by rw [this]; exact get_none_of_byte htop (by omega))]
    rfl

theorem loadInt_none' {m : DataMem} {a : BitVec 64} {n : Nat} (hr : readBytes (byte m) a.toNat n = none)
    (htop : byte m (2 ^ 64 - 1) = none) : Mem.loadInt m a n = none := by
  have := loadInt_none hr htop a.isLt
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this

theorem sub_toNat_eq (a A : Nat) (ha : a < 2 ^ 64) (hA : A < 2 ^ 64) :
    (BitVec.ofNat 64 a - BitVec.ofNat 64 A).toNat = if A ≤ a then a - A else 2 ^ 64 + a - A := by
  rw [BitVec.toNat_sub, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hA]
  split
  · rw [show 2 ^ 64 - A + a = (a - A) + 2 ^ 64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem byte_storeInt (m : DataMem) (A n : Nat) (x : Int) (hA : A + n ≤ 2 ^ 64) (a : Nat) :
    byte (Mem.storeInt m (BitVec.ofNat 64 A) n x) a =
      if A ≤ a ∧ a < A + n then ((Int.toBytes n x)[a - A]?).map (·.toBitVec) else byte m a := by
  unfold byte Mem.storeInt Mem.storeBytes
  by_cases ha : a < 2 ^ 64
  · simp only [ha, ite_true]
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.union_eq, Std.ExtHashMap.getElem?_union,
      get?_At _ _ _ (by rw [Int.toBytes_length]; omega), Std.ExtHashMap.get?_eq_getElem?]
    by_cases hn : n = 0
    · subst hn; simp [Int.toBytes]; intros; omega
    rw [sub_toNat_eq a A ha (by omega)]
    by_cases h : A ≤ a ∧ a < A + n
    · rw [ite_t h, ite_t h.1]
      have : a - A < (Int.toBytes n x).length := by rw [Int.toBytes_length]; omega
      rw [List.getElem?_eq_getElem this]; simp
    · rw [ite_f h, List.getElem?_eq_none]
      · simp
      · rw [Int.toBytes_length]; split <;> omega
  · simp only [ha, ite_false]
    split <;> first | rfl | omega

theorem byte_storeInt8 (m : DataMem) (A : Nat) (v : BitVec 64) (hA : A + 8 ≤ 2 ^ 64) (a : Nat) :
    byte (Mem.storeInt m (BitVec.ofNat 64 A) 8 v.toInt) a =
      if A ≤ a ∧ a < A + 8 then (bytesOf v)[a - A]? else byte m a := by
  rw [byte_storeInt m A 8 _ hA, ← toBytes8, List.getElem?_map]

theorem byte_storeInt1 (m : DataMem) (A : Nat) (v : BitVec 8) (hA : A < 2 ^ 64) (a : Nat) :
    byte (Mem.storeInt m (BitVec.ofNat 64 A) 1 v.toInt) a = if a = A then some v else byte m a := by
  rw [byte_storeInt m A 1 _ (by omega), ← List.getElem?_map, toBytes1]
  by_cases h : a = A
  · subst h; simp
  · rw [ite_f (by omega), ite_f h]

end VerifiedCC.Proof.Emit
