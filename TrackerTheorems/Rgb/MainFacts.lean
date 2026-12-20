/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.MainBody
import TrackerTheorems.Rgb.MainCall
import TrackerTheorems.Rgb.PrintFacts
import TrackerTheorems.Logic.CallCond

/-!
# Facts of `main`'s body

`main`'s locals `a` and `sum`, their blocks `b` and `b + 1` in the
activation `mA u b`. The values of `main`'s pure expressions from the
cells of `a` and `sum` (`pv_*`), and the arithmetic of the second
loop's statement against `sumStep`.
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The locals and the activation -/

/-- `main`'s local `x`. -/
def mLV (x : String) : LocalVar := ((Act.start 0 mainDecl mainBody).localVar x).get!

/-- `main`'s activation, `a` in the block `b`, `sum` in `b + 1`. -/
abbrev mA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mainDecl mainBody) ["a", "sum"] b

/-- Its context. -/
abbrev mX (L : Linked) (u : Nat) (b : BlockId) : Ctx := ⟨L, mA u b⟩

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mLV_eq (u : Nat) {x : String} (hx : x = "a" ∨ x = "sum") :
    (Act.start u mainDecl mainBody).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl <;> rfl

theorem mA_localVar (u : Nat) (b : BlockId) {x : String} (hx : x = "a" ∨ x = "sum") :
    (mA u b).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl <;> rfl

theorem mLV_type {x : String} (hx : x = "a" ∨ x = "sum") : (mLV x).type = tU := by
  rcases hx with rfl | rfl <;> rfl

theorem mLV_int (hT : L.target = Target.x86_64_linux) {x : String} (hx : x = "a" ∨ x = "sum") :
    IntVar L.target (mLV x) 4 false := by
  rw [hT]; rcases hx with rfl | rfl <;> exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mA_a (u : Nat) (b : BlockId) : (mA u b).locals "a" = some b :=
  bindFrom_locals (xs := ["a", "sum"]) b 0 (by decide) (by decide)

theorem mA_sum (u : Nat) (b : BlockId) : (mA u b).locals "sum" = some (b + 1) :=
  bindFrom_locals (xs := ["a", "sum"]) b 1 (by decide) (by decide)

theorem mA_unit (u : Nat) (b : BlockId) : (mA u b).unit = u := rfl

theorem mA_fn (u : Nat) (b : BlockId) : (mA u b).fn = mainDecl := rfl

theorem refBlock_global_m {s : String} {b' : BlockId} (h : L.resolve u s = some b') :
    refBlock (mX L u b) (.global s none) = some b' := h

/-- The blocks `main`'s variables name: its locals' and the globals'. -/
theorem refBlock_mA {x : VarRef} {b' : BlockId} (h : refBlock (mX L u b) x = some b') :
    b' = b ∨ b' = b + 1 ∨ ∃ s, L.resolve u s = some b' := by
  match x with
  | .local y =>
    simp only [refBlock] at h
    by_cases ha : y = "a"
    · subst ha; rw [mA_a] at h; cases h; exact .inl rfl
    by_cases hs : y = "sum"
    · subst hs; rw [mA_sum] at h; cases h; exact .inr (.inl rfl)
    rw [bindFrom_locals_not _ (by simp [ha, hs])] at h
    simp [Act.start] at h
  | .global s none => exact .inr (.inr ⟨s, h⟩)
  | .global _ (some _) => simp [refBlock] at h

theorem declVol_mA {x : String} (hx : x = "a" ∨ x = "sum") : declVol (mX L u b) (.local x) = false := by
  rcases hx with rfl | rfl <;> rfl
end

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

theorem pv_rdA {x : Int} (hc : cellVal M b 4 false 4 = some x) (l₁ l₂ : SrcPos) :
    pureVal (mX L u b) M (rdU "a" l₁ l₂) = some x := by
  simp only [pureVal]
  rw [readVal_eq rfl rfl (show refBlock (mX L u b) (.local "a") = some b from mA_a u b) (access_tU hT), hc]

theorem pv_rdS {x : Int} (hc : cellVal M (b + 1) 4 false 4 = some x) (l₁ l₂ : SrcPos) :
    pureVal (mX L u b) M (rdU "sum" l₁ l₂) = some x := by
  simp only [pureVal]
  rw [readVal_eq rfl rfl (show refBlock (mX L u b) (.local "sum") = some (b + 1) from mA_sum u b)
    (access_tU hT), hc]

theorem pv_cvI {k : ConvKind} {v : Int} (hk : intConvKind k = true) (h0 : 0 ≤ v) (h1 : v < 2 ^ 32)
    (l₁ l₂ : SrcPos) : pureVal (mX L u b) M (cvI k v l₁ l₂) = some v := by
  simp [pureVal, hk, Expr.ty, QualType.ty, intTy, convInt, hT, wrapU, QualType.quals]
  refine ⟨rfl, ?_⟩
  show v % 2 ^ 32 = v
  omega

variable {x : Nat} (hc : cellVal M b 4 false 4 = some (x : Int))
include hc

/-- `a <= 255`. -/
theorem pv_cond1 (l : List SrcPos) : pureVal (mX L u b) M (cond1 l) = some (if x ≤ 255 then 1 else 0) := by
  rw [pureVal, pv_rdA hT hc, pv_cvI hT (k := .usualArith) rfl (by decide) (by decide)]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]
  split <;> split <;> omega

set_option maxRecDepth 4000 in
/-- `a < 256`. -/
theorem pv_cond2 (l : List SrcPos) : pureVal (mX L u b) M (cond2 l) = some (if x < 256 then 1 else 0) := by
  rw [pureVal, pv_rdA hT hc, pv_cvI hT (k := .usualArith) rfl (by decide) (by decide)]
  simp [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]
  refine ⟨rfl, ?_⟩
  split <;> split <;> omega

/-- `a == 255`. -/
theorem pv_sepC (l : List SrcPos) :
    pureVal (mX L u b) M (.mk (.cmp .eq (.unsigned 32) (rdU "a" l[0]! l[1]!) (cvI .usualArith 255 l[2]! l[3]!) false)
      tI .rvalue l[4]!) = some (if x = 255 then 1 else 0) := by
  rw [pureVal, pv_rdA hT hc, pv_cvI hT (k := .usualArith) rfl (by decide) (by decide)]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]
  split <;> split <;> omega

/-- The first loop's arguments of `blend`. -/
theorem pv_blend1 (l : List SrcPos) :
    argVals (mX L u b) M (blend1Args l).toList = some ((bArgs 255 128 0 0 64 255 x).map .int) := by
  simp only [argVals, argVal, pv_cvI hT (k := .assign) rfl (by decide : (0 : Int) ≤ 255) (by decide),
    pv_cvI hT (k := .assign) rfl (by decide : (0 : Int) ≤ 128) (by decide), pv_cvI hT (k := .assign) rfl (by decide : (0 : Int) ≤ 0) (by decide),
    pv_cvI hT (k := .assign) rfl (by decide : (0 : Int) ≤ 64) (by decide), pv_rdA hT hc]
  rfl

/-- The second loop's arguments of `blend`. -/
theorem pv_blend2 (hx : x ≤ 255) (l : List SrcPos) :
    argVals (mX L u b) M (blend2Args l).toList = some ((bArgs x (u32 (255 + 2 ^ 32 - x)) (x / 2) 17 34 51 x).map .int) := by
  have hsub : pureVal (mX L u b) M (opU .sub (constU 255 l[2]!) (rdU "a" l[3]! l[4]!) l[5]!) =
      some ((u32 (255 + 2 ^ 32 - x) : Nat) : Int) := by
    rw [pureVal, pv_rdA hT hc]
    simp [pureVal, intTy, arithIntOf, intArith, Expr.ty, QualType.ty, QualType.quals, wrapU, uint_ne_bool]
    omega
  have hdiv : pureVal (mX L u b) M (opU .div (rdU "a" l[6]! l[7]!) (constU 2 l[8]!) l[9]!) =
      some ((x / 2 : Nat) : Int) := by
    rw [pureVal, pv_rdA hT hc]
    simp [pureVal, intTy, arithIntOf, intArith, Expr.ty, QualType.ty, QualType.quals, uint_ne_bool]
  simp only [argVals, argVal, pv_cvI hT (k := .assign) rfl (by decide : (0 : Int) ≤ 17) (by decide),
    pv_cvI hT (k := .assign) rfl (by decide : (0 : Int) ≤ 34) (by decide),
    pv_cvI hT (k := .assign) rfl (by decide : (0 : Int) ≤ 51) (by decide),
    pv_rdA hT hc, hsub, hdiv]
  rfl

end

/-! ### `sum` -/

/-- An `unsigned` bitwise and with a constant below `2 ^ 32`. -/
theorem bitAnd_const (x c : Nat) (hc : c < 2 ^ 32) :
    (BitVec.ofInt 32 (x : Int) &&& BitVec.ofInt 32 (c : Int)).toNat = x &&& c := by
  have e : ∀ y : Nat, BitVec.ofInt 32 (y : Int) = BitVec.ofNat 32 y := by simp
  rw [e, e, BitVec.toNat_and, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hc]
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow]
  by_cases hj : j < 32
  · simp [hj]
  · have : c < 2 ^ j := Nat.lt_of_lt_of_le hc (Nat.pow_le_pow_right (by decide) (by omega))
    simp [hj, Nat.testBit_lt_two_pow this]

/-- `sum * 33u + blend(…)`, against `sumStep`. -/
theorem intArith_sumStep (s a : Nat) :
    intArith .add false 32 ((u32 (s * 33) : Nat) : Int) ((blend a (u32 (255 + 2 ^ 32 - a)) (a / 2) 17 34 51 a : Nat) : Int) =
      some ((sumStep s a : Nat) : Int) := by
  rw [show ∀ x y : Int, intArith .add false 32 x y = some (wrapU 32 (x + y)) from fun _ _ => rfl]
  congr 1

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux) {s : Nat}
  (hs : cellVal M (b + 1) 4 false 4 = some (s : Int))
include hT hs

/-- `sum * 33u`. -/
theorem pv_sum33 (l : List SrcPos) : pureVal (mX L u b) M (sum33 l) = some ((u32 (s * 33) : Nat) : Int) := by
  rw [pureVal, pv_rdS hT hs]
  simp [pureVal, intTy, arithIntOf, intArith, Expr.ty, QualType.ty, QualType.quals, wrapU, uint_ne_bool, u32]

/-- `sum & 0xffffffu`. -/
theorem pv_low (l : List SrcPos) : pureVal (mX L u b) M (lowE l) = some ((s &&& 16777215 : Nat) : Int) := by
  rw [pureVal, pv_rdS hT hs]
  have hty : (intTy (rdU "sum" l[0]! l[1]!).ty && intTy (constU 16777215 l[2]!).ty) = true := rfl
  simp only [hty, ↓reduceIte]
  show intArith .bitAnd false 32 (s : Int) 16777215 = _
  rw [show ∀ x y : Int, intArith .bitAnd false 32 x y = some ((BitVec.ofInt 32 x &&& BitVec.ofInt 32 y).toNat : Int)
    from fun _ _ => rfl]
  have := bitAnd_const s 16777215 (by decide)
  rw [show ((16777215 : Nat) : Int) = 16777215 from rfl] at this
  rw [this]
end

end TrackerTheorems.Rgb
