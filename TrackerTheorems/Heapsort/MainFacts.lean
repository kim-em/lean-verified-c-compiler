/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Heapsort.MainBody
import TrackerTheorems.Heapsort.HeapRead
import TrackerTheorems.Logic.Frame
import TrackerTheorems.Logic.CallCond
import VerifiedCCLogic.Cond

/-!
# Facts of `main`'s body

`main`'s locals `seed`, `serials`, `sum` (`unsigned long`), `i` and `n`
(`int`), in the blocks `b`, ..., `b + 4` of the activation `mA u b`, the
heap's context there (`mA_heapCtx`), and the values of `main`'s pure
expressions from their cells (`mpv_*`):

* the reads of the locals, the loops' tests (`cmpI`);
* the generator's step `(seed * 1103515245 + 12345) & 0x7fffffff`, which
  is `lcgNext seed` (C17 6.5.10p4 on the unsigned representation, 6.2.6.2p1:
  `&` with `2 ^ 31 - 1` is the remainder modulo `2 ^ 31`; the unsigned
  `*` and `+` reduce modulo `2 ^ 64`, 6.2.5p9, a multiple of `2 ^ 31`);
* the key `(unsigned)(seed >> 16) % 1000u` and the serial `(unsigned)i`;
* the check `i > 0 && heap[i - 1].key > heap[i].key` (`mcv_chkE`), the
  fingerprint step `(sum * 31u + heap[i].key) & 0xffffffff` (`fpStep`),
  and the printed key `heap[i * (N / 10)].key`.
-/

namespace TrackerTheorems.Heapsort

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The locals and the activation -/

/-- `main`'s locals, in their blocks' order. -/
abbrev mNames : List String := ["seed", "serials", "sum", "i", "n"]

/-- `main`'s local `x`. -/
def mLV (x : String) : LocalVar := ((Act.start 0 mainDecl mainBody).localVar x).get!

/-- `main`'s activation, its locals in the blocks `b`, ..., `b + 4`. -/
abbrev mA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mainDecl mainBody) mNames b

/-- Its context. -/
abbrev mX (L : Linked) (u : Nat) (b : BlockId) : Ctx := ⟨L, mA u b⟩

/-- `x` is one of `main`'s `unsigned long` locals. -/
abbrev IsUL (x : String) : Prop := x = "seed" ∨ x = "serials" ∨ x = "sum"

/-- `x` is one of `main`'s `int` locals. -/
abbrev IsI (x : String) : Prop := x = "i" ∨ x = "n"

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mLV_eq (u : Nat) {x : String} (hx : x ∈ mNames) :
    (Act.start u mainDecl mainBody).localVar x = some (mLV x) := by
  simp only [mNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem mA_localVar (u : Nat) (b : BlockId) {x : String} (hx : x ∈ mNames) :
    (mA u b).localVar x = some (mLV x) := mLV_eq u hx

theorem mLV_ul {x : String} (hx : IsUL x) : (mLV x).type = tULong := by
  rcases hx with rfl | rfl | rfl <;> rfl
theorem mLV_i {x : String} (hx : IsI x) : (mLV x).type = tInt := by
  rcases hx with rfl | rfl <;> rfl

theorem mLV_ul_int (hT : L.target = Target.x86_64_linux) {x : String} (hx : IsUL x) :
    IntVar L.target (mLV x) 8 false := by
  rw [hT]; rcases hx with rfl | rfl | rfl <;> exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mLV_i_int (hT : L.target = Target.x86_64_linux) {x : String} (hx : IsI x) :
    IntVar L.target (mLV x) 4 true := by
  rw [hT]; rcases hx with rfl | rfl <;> exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mA_seed (u : Nat) (b : BlockId) : (mA u b).locals "seed" = some b :=
  bindFrom_locals (xs := mNames) b 0 (by decide) (by decide)
theorem mA_serials (u : Nat) (b : BlockId) : (mA u b).locals "serials" = some (b + 1) :=
  bindFrom_locals (xs := mNames) b 1 (by decide) (by decide)
theorem mA_sum (u : Nat) (b : BlockId) : (mA u b).locals "sum" = some (b + 2) :=
  bindFrom_locals (xs := mNames) b 2 (by decide) (by decide)
theorem mA_i (u : Nat) (b : BlockId) : (mA u b).locals "i" = some (b + 3) :=
  bindFrom_locals (xs := mNames) b 3 (by decide) (by decide)
theorem mA_n (u : Nat) (b : BlockId) : (mA u b).locals "n" = some (b + 4) :=
  bindFrom_locals (xs := mNames) b 4 (by decide) (by decide)

theorem mA_unit (u : Nat) (b : BlockId) : (mA u b).unit = u := rfl

theorem mA_fn (u : Nat) (b : BlockId) : (mA u b).fn = mainDecl := rfl

theorem refBlock_global_m {s : String} {b' : BlockId} (h : L.resolve u s = some b') :
    refBlock (mX L u b) (.global s none) = some b' := h

theorem declVol_m {x : String} (hx : x ∈ mNames) : declVol (mX L u b) (.local x) = false := by
  simp only [mNames, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl

theorem isUL_mem {x : String} (hx : IsUL x) : x ∈ mNames := by
  rcases hx with rfl | rfl | rfl <;> simp
theorem isI_mem {x : String} (hx : IsI x) : x ∈ mNames := by
  rcases hx with rfl | rfl <;> simp

/-- **The heap's context in `main`'s activation.** -/
theorem mA_heapCtx {bs bh : Nat} (hL : SiftLink L u bs bh) : HeapCtx (mX L u b) bh where
  target := hL.target
  unit := hL.unit
  comps := hL.comps
  resolve := hL.resolveHeap
end

/-! ### Values -/

/-- `&` with `2 ^ k - 1`, `unsigned long`, is the remainder modulo
`2 ^ k`. -/
theorem intArith_bitAnd_mask {x : Nat} (hx : x < 2 ^ 64) {k : Nat} (hk : k ≤ 64) :
    intArith .bitAnd false 64 (x : Int) ((2 ^ k - 1 : Nat) : Int) = some ((x % 2 ^ k : Nat) : Int) := by
  simp only [intArith, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  have e1 : BitVec.ofInt 64 (x : Int) = BitVec.ofNat 64 x := by simp
  have e2 : BitVec.ofInt 64 ((2 ^ k - 1 : Nat) : Int) = BitVec.ofNat 64 (2 ^ k - 1) := by simp
  have hk' : 2 ^ k - 1 < 2 ^ 64 := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hk; omega
  rw [e1, e2, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hx,
    Nat.mod_eq_of_lt hk', Nat.and_two_pow_sub_one_eq_mod]

theorem intArith_mul_u64 (x y : Nat) :
    intArith .mul false 64 (x : Int) (y : Int) = some (((x * y) % 2 ^ 64 : Nat) : Int) := by
  simp [intArith, wrapU]

theorem intArith_add_u64 (x y : Nat) :
    intArith .add false 64 (x : Int) (y : Int) = some (((x + y) % 2 ^ 64 : Nat) : Int) := by
  simp [intArith, wrapU]

theorem intArith_shr_u64 (x : Nat) {r : Nat} (hr : r < 64) :
    intArith .shr false 64 (x : Int) (r : Int) = some ((x / 2 ^ r : Nat) : Int) := by
  simp only [intArith]
  split
  · omega
  rw [Int.toNat_natCast]; push_cast; rfl

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

omit hT in
theorem mpv_cI (k : Int) (l : SrcPos) : pureVal (mX L u b) M (cI k l) = some k := rfl

theorem mpv_cUL0 (l₁ l₂ : SrcPos) : pureVal (mX L u b) M (cUL0 l₁ l₂) = some 0 := by
  simp [pureVal, intConvKind, intTy, Expr.ty, QualType.ty, convInt, hT, QualType.quals]
  rfl

/-- The value of an `unsigned long` local, read from its cell. -/
theorem mpv_rdUL {x : String} (hx : IsUL x) {bx : BlockId} (hb : (mA u b).locals x = some bx) {v : Int}
    (hc : cellVal M bx 8 false 8 = some v) (l₁ l₂ : SrcPos) : pureVal (mX L u b) M (rdUL x l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq rfl (declVol_m (isUL_mem hx)) (show refBlock (mX L u b) (.local x) = some bx from hb)
    (access_ulong hT), hc]

/-- The value of an `int` local, read from its cell. -/
theorem mpv_rdI {x : String} (hx : IsI x) {bx : BlockId} (hb : (mA u b).locals x = some bx) {v : Int}
    (hc : cellVal M bx 4 true 4 = some v) (l₁ l₂ : SrcPos) : pureVal (mX L u b) M (rdI x l₁ l₂) = some v := by
  simp only [pureVal]
  rw [readVal_eq rfl (declVol_m (isI_mem hx)) (show refBlock (mX L u b) (.local x) = some bx from hb)
    (access_int hT), hc]

/-- **A loop's test** `x op k`. -/
theorem mpv_cmpI (op : CmpOp) {x : String} (hx : IsI x) {bx : BlockId} (hb : (mA u b).locals x = some bx) {v : Int}
    (hc : cellVal M bx 4 true 4 = some v) (k : Int) (l : List SrcPos) :
    pureVal (mX L u b) M (cmpI op x k l) = some (if cmpNum op v k then 1 else 0) := by
  rw [cmpI, pureVal, mpv_rdI hT hx hb hc]
  simp [cmpIsInt, intTy_tInt, Ast.Expr.ty, pureVal]

/-- **The generator's step**: `lcgNext seed`. -/
theorem mpv_seedRhs {x : Nat} (hc : cellVal M b 8 false 8 = some (x : Int)) (l : List SrcPos) :
    pureVal (mX L u b) M (seedRhs l) = some (lcgNext x : Int) := by
  have hr := mpv_rdUL hT (.inl rfl) (mA_seed u b) hc l[1]! l[2]!
  have hm : pureVal (mX L u b) M (.mk (.arith .mul (.unsigned 64) (rdUL "seed" l[1]! l[2]!) (cUL 1103515245 l[3]!)
      false) tULong .rvalue l[4]!) = some ((x * 1103515245 % 2 ^ 64 : Nat) : Int) := by
    rw [pureVal, hr]
    simp (config := { decide := true }) only [pureVal, intTy, arithIntOf, Ast.Expr.ty, QualType.ty,
      QualType.quals, ↓reduceIte]
    exact intArith_mul_u64 x 1103515245
  have ha : pureVal (mX L u b) M (.mk (.arith .add (.unsigned 64)
      (.mk (.arith .mul (.unsigned 64) (rdUL "seed" l[1]! l[2]!) (cUL 1103515245 l[3]!) false) tULong .rvalue l[4]!)
      (cUL 12345 l[5]!) false) tULong .rvalue l[6]!) =
      some (((x * 1103515245 % 2 ^ 64 + 12345) % 2 ^ 64 : Nat) : Int) := by
    rw [pureVal, hm]
    simp (config := { decide := true }) only [pureVal, intTy, arithIntOf, Ast.Expr.ty, QualType.ty,
      QualType.quals, ↓reduceIte]
    exact intArith_add_u64 _ 12345
  rw [seedRhs, pureVal, ha]
  simp (config := { decide := true }) only [pureVal, intTy, arithIntOf, Ast.Expr.ty, QualType.ty,
    QualType.quals, ↓reduceIte]
  have e : (x * 1103515245 % 2 ^ 64 + 12345) % 2 ^ 64 % 2 ^ 31 = lcgNext x := by
    unfold lcgNext
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 31 ∣ 2 ^ 64), Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 31 ∣ 2 ^ 64),
      ← Nat.add_mod]
  rw [show (2147483647 : Int) = ((2 ^ 31 - 1 : Nat) : Int) by rfl,
    intArith_bitAnd_mask (Nat.mod_lt _ (by decide)) (by decide), e]

/-- **The key** `(unsigned)(seed >> 16) % 1000u`, for `seed < 2 ^ 31`. -/
theorem mpv_keyRhs {x : Nat} (hx : x < 2 ^ 31) (hc : cellVal M b 8 false 8 = some (x : Int)) (l : List SrcPos) :
    pureVal (mX L u b) M (keyRhs l) = some ((x / 65536 % 1000 : Nat) : Int) := by
  have hr := mpv_rdUL hT (.inl rfl) (mA_seed u b) hc l[3]! l[4]!
  have hs : pureVal (mX L u b) M (.mk (.arith .shr (.unsigned 64) (rdUL "seed" l[3]! l[4]!) (cI 16 l[5]!) false)
      tULong .rvalue l[6]!) = some ((x / 2 ^ 16 : Nat) : Int) := by
    rw [pureVal, hr]
    simp (config := { decide := true }) only [pureVal, intTy, arithIntOf, Ast.Expr.ty, QualType.ty,
      QualType.quals, ↓reduceIte]
    exact intArith_shr_u64 x (r := 16) (by decide)
  have hcv : pureVal (mX L u b) M (.mk (.conv .cast (.mk (.arith .shr (.unsigned 64) (rdUL "seed" l[3]! l[4]!)
      (cI 16 l[5]!) false) tULong .rvalue l[6]!) true false) tUInt .rvalue l[7]!) = some ((x / 2 ^ 16 : Nat) : Int) := by
    rw [pureVal]
    all_goals try (simp; done)
    rw [hs]
    simp (config := { decide := true }) only [intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals,
      ↓reduceIte, Option.map_some]
    rw [convInt_uint hT (by omega) (by omega)]
  rw [keyRhs, pureVal, hcv]
  simp (config := { decide := true }) only [pureVal, intTy, arithIntOf, Ast.Expr.ty, QualType.ty,
    QualType.quals, ↓reduceIte, intArith]
  exact congrArg some (Int.natCast_emod (x / 65536) 1000).symm

/-- **The serial** `(unsigned)i`, for `0 ≤ i < 2 ^ 31`. -/
theorem mpv_serRhs {j : Nat} (hj : j < 2 ^ 31) (hc : cellVal M (b + 3) 4 true 4 = some (j : Int)) (l : List SrcPos) :
    pureVal (mX L u b) M (serRhs l) = some (j : Int) := by
  rw [serRhs, pureVal]
  all_goals try (simp; done)
  rw [mpv_rdI hT (.inl rfl) (mA_i u b) hc]
  simp (config := { decide := true }) only [intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals,
    ↓reduceIte, Option.map_some]
  rw [convInt_uint hT (by omega) (by omega)]
end

section
variable {L : Linked} {u bs bh : Nat} {b : BlockId} {M : Mem} {a : Arr} (hL : SiftLink L u bs bh)
  (hH : HeapHolds bh M a) (hF : Fits a)
include hL hH hF

omit hH hF in
/-- `i - 1`, for `i` holding `0 < j < 2 ^ 31`. -/
theorem mpv_iMinus1 {j : Nat} (hc : cellVal M (b + 3) 4 true 4 = some (j : Int)) (h0 : 0 < j) (h1 : j < 2 ^ 31)
    (l₁ l₂ l₃ l₄ : SrcPos) :
    pureVal (mX L u b) M (.mk (.arith .sub (.signed 32) (rdI "i" l₁ l₂) (cI 1 l₃) false) tInt .rvalue l₄) =
      some ((j - 1 : Nat) : Int) := by
  rw [pureVal, mpv_rdI hL.target (.inl rfl) (mA_i u b) hc]
  simp (config := { decide := true }) only [pureVal, intTy, arithIntOf, Ast.Expr.ty, QualType.ty,
    QualType.quals, ↓reduceIte]
  rw [intArith_sub_signed (w := 32) ⟨by omega, by omega⟩]
  congr 1; omega

/-- **The check** `i > 0 && heap[i - 1].key > heap[i].key`, for `i`
holding `j < 5000`: whether `j > 0` and the record before `j` has the
larger key; the right operand is not read when `j = 0`. -/
theorem mcv_chkE {j : Nat} (hc : cellVal M (b + 3) 4 true 4 = some (j : Int)) (hj : j < 5000)
    (l lh₁ lh₂ : List SrcPos) :
    condVal (mX L u b) M (chkE l lh₁ lh₂) = some (if 0 < j ∧ (a j).1 < (a (j - 1)).1 then 1 else 0) := by
  have hT := hL.target
  have hX : HeapCtx (mX L u b) bh := mA_heapCtx hL
  have hgt0 : pureVal (mX L u b) M (cmpI .gt "i" 0 [l[0]!, l[1]!, l[2]!, l[3]!]) = some (if 0 < j then 1 else 0) := by
    rw [mpv_cmpI hT .gt (.inl rfl) (mA_i u b) hc]
    by_cases h : 0 < j <;> simp [cmpNum, h] <;> omega
  simp only [condVal]
  rw [hgt0]
  by_cases h : 0 < j
  · simp only [h, ↓reduceIte, true_and]
    have hgt : pureVal (mX L u b) M (.mk (.cmp .gt (.unsigned 32)
        (keyE (.mk (.arith .sub (.signed 32) (rdI "i" l[4]! l[5]!) (cI 1 l[6]!) false) tInt .rvalue l[7]!) lh₁)
        (keyE (rdI "i" l[8]! l[9]!) lh₂) false) tInt .rvalue l[10]!) =
        some (if (a j).1 < (a (j - 1)).1 then 1 else 0) := by
      rw [pureVal, pureVal_keyE hX hH (mpv_iMinus1 hL hc h (by omega) _ _ _ _) (by omega) (hF (j - 1) (by omega)).1,
        pureVal_keyE hX hH (mpv_rdI hT (.inl rfl) (mA_i u b) hc _ _) hj (hF j hj).1]
      simp (config := { decide := true }) only [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals,
        ↓reduceIte]
      by_cases h' : (a j).1 < (a (j - 1)).1 <;> simp [h'] <;> omega
    rw [hgt]
    by_cases h' : (a j).1 < (a (j - 1)).1 <;> simp [h']
  · simp [h]

/-- **The fingerprint step** `(sum * 31u + heap[i].key) & 0xffffffff`,
for `sum` holding `s` and `i` holding `j < 5000`. -/
theorem mpv_sumRhs {s j : Nat} (hs : cellVal M (b + 2) 8 false 8 = some (s : Int))
    (hc : cellVal M (b + 3) 4 true 4 = some (j : Int)) (hj : j < 5000) (l lh : List SrcPos) :
    pureVal (mX L u b) M (sumRhs l lh) = some (fpStep s (a j).1 : Int) := by
  have hT := hL.target
  have hX : HeapCtx (mX L u b) bh := mA_heapCtx hL
  have hk := (hF j hj).1
  have h31 : pureVal (mX L u b) M (toUL (cU 31 l[3]!) l[4]!) = some ((31 : Nat) : Int) := by
    rw [pureVal]
    all_goals try (simp; done)
    simp (config := { decide := true }) only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals,
      ↓reduceIte, Option.map_some]
    rw [convInt_ulong hT (by omega) (by omega)]; rfl
  have hkey : pureVal (mX L u b) M (toUL (keyE (rdI "i" l[6]! l[7]!) lh) l[8]!) = some ((a j).1 : Int) := by
    rw [pureVal]
    all_goals try (simp; done)
    rw [pureVal_keyE hX hH (mpv_rdI hT (.inl rfl) (mA_i u b) hc _ _) hj hk]
    simp (config := { decide := true }) only [intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals,
      ↓reduceIte, Option.map_some]
    rw [convInt_ulong hT (by omega) (by omega)]
  have hm : pureVal (mX L u b) M (.mk (.arith .mul (.unsigned 64) (rdUL "sum" l[1]! l[2]!) (toUL (cU 31 l[3]!) l[4]!)
      false) tULong .rvalue l[5]!) = some ((s * 31 % 2 ^ 64 : Nat) : Int) := by
    rw [pureVal, mpv_rdUL hT (.inr (.inr rfl)) (mA_sum u b) hs, h31]
    simp (config := { decide := true }) only [intTy, arithIntOf, Ast.Expr.ty, QualType.ty, QualType.quals,
      ↓reduceIte]
    exact intArith_mul_u64 s 31
  have ha : pureVal (mX L u b) M (.mk (.arith .add (.unsigned 64)
      (.mk (.arith .mul (.unsigned 64) (rdUL "sum" l[1]! l[2]!) (toUL (cU 31 l[3]!) l[4]!) false) tULong .rvalue l[5]!)
      (toUL (keyE (rdI "i" l[6]! l[7]!) lh) l[8]!) false) tULong .rvalue l[9]!) =
      some (((s * 31 % 2 ^ 64 + (a j).1) % 2 ^ 64 : Nat) : Int) := by
    rw [pureVal, hm, hkey]
    simp (config := { decide := true }) only [intTy, arithIntOf, Ast.Expr.ty, QualType.ty, QualType.quals,
      ↓reduceIte]
    exact intArith_add_u64 _ _
  rw [sumRhs, pureVal, ha]
  simp (config := { decide := true }) only [pureVal, intTy, arithIntOf, Ast.Expr.ty, QualType.ty,
    QualType.quals, ↓reduceIte]
  have e : (s * 31 % 2 ^ 64 + (a j).1) % 2 ^ 64 % 2 ^ 32 = fpStep s (a j).1 := by
    unfold fpStep
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64), Nat.add_mod, Nat.mod_mod_of_dvd _ (by decide : 2 ^ 32 ∣ 2 ^ 64),
      ← Nat.add_mod]
  rw [show (4294967295 : Int) = ((2 ^ 32 - 1 : Nat) : Int) by rfl,
    intArith_bitAnd_mask (Nat.mod_lt _ (by decide)) (by decide), e]

/-- **The printed key** `heap[i * (N / 10)].key`, converted to
`unsigned long`, for `i` holding `j < 10`: the key of record `500 j`. -/
theorem mpv_printArg {j : Nat} (hc : cellVal M (b + 3) 4 true 4 = some (j : Int)) (hj : j < 10)
    (lx lh : List SrcPos) (lv : SrcPos) :
    pureVal (mX L u b) M (.mk (.conv .assign (keyE (idxP lx) lh) false false) tULong .rvalue lv) =
      some ((a (j * 500)).1 : Int) := by
  have hT := hL.target
  have hX : HeapCtx (mX L u b) bh := mA_heapCtx hL
  have hk := (hF (j * 500) (by omega)).1
  have hd : pureVal (mX L u b) M (arC .div 5000 10 lx[2]! lx[3]! lx[4]!) = some 500 := by
    simp (config := { decide := true }) only [pureVal, intTy, arithIntOf, Ast.Expr.ty, QualType.ty,
      QualType.quals, ↓reduceIte, intArith]
  have hi : pureVal (mX L u b) M (idxP lx) = some ((j * 500 : Nat) : Int) := by
    rw [idxP, pureVal, mpv_rdI hT (.inl rfl) (mA_i u b) hc, hd]
    simp (config := { decide := true }) only [intTy, arithIntOf, Ast.Expr.ty, QualType.ty, QualType.quals,
      ↓reduceIte]
    rw [intArith_mul_signed (w := 32) ⟨by omega, by omega⟩, Int.natCast_mul]; rfl
  rw [pureVal]
  all_goals try (simp; done)
  rw [pureVal_keyE hX hH hi (by omega) hk]
  simp (config := { decide := true }) only [intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals,
    ↓reduceIte, Option.map_some]
  rw [convInt_ulong hT (by omega) (by omega)]
end

end TrackerTheorems.Heapsort
