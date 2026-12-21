/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Call

/-!
# The values of `hanoi`'s expressions

The pure expressions of `hanoi`'s body, evaluated (`pureVal`): the test
`n == 0`, the arguments of the recursive calls, and the new value of
`check`, from the cells of the parameters and of the statics.
-/

namespace TrackerTheorems.Hanoi

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

section
variable {X : Ctx} {m : Mem}

theorem pv_const {v : Int} {t : QualType} {cat : ValueCat} {l : SrcPos} :
    pureVal X m (.mk (.intConst v) t cat l) = some v := by
  simp [pureVal]

theorem pv_load {r : VarRef} {t : QualType} {l₁ : SrcPos} {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat}
    {l₂ : SrcPos} : pureVal X m (.mk (.conv .lvalue (.mk (.var r) t .lvalue l₁) cst fe rp) ty cat l₂) = readVal X m r t := by
  simp [pureVal]

theorem pv_arith {o : ArithOp} {k : ArithKind} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {l : SrcPos} {s : Bool} {w : Nat} {x y : Int} (ha : intTy a.ty = true) (hb : intTy b.ty = true)
    (hk : arithIntOf k = some (s, w)) (hx : pureVal X m a = some x) (hy : pureVal X m b = some y) :
    pureVal X m (.mk (.arith o k a b fe) ty cat l) = intArith o s w x y := by
  simp [pureVal, ha, hb, hk, hx, hy]

theorem pv_cmp {o : CmpOp} {k : CmpKind} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat}
    {l : SrcPos} {x y : Int} (hk : cmpIsInt k = true) (ha : intTy a.ty = true) (hb : intTy b.ty = true)
    (hx : pureVal X m a = some x) (hy : pureVal X m b = some y) :
    pureVal X m (.mk (.cmp o k a b fe) ty cat l) = some (if cmpNum o x y then 1 else 0) := by
  simp [pureVal, hk, ha, hb, hx, hy]

theorem pv_conv {k : ConvKind} {e : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {cat : ValueCat} {l : SrcPos}
    {k₂ : IntKind} {x : Int} (hk : intConvKind k = true) (he : intTy e.ty = true) (hty : ty.ty = .int k₂)
    (hk' : k ≠ .lvalue) (hx : pureVal X m e = some x) :
    pureVal X m (.mk (.conv k e cst fe rp) ty cat l) = some (convInt X.L.target k₂ x) := by
  cases k <;> simp_all [pureVal, intConvKind]
end

/-! ### `hanoi`'s expressions -/

theorem bitAnd_ones {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ 64) :
    intArith .bitAnd false 64 x 18446744073709551615 = some x := by
  simp only [intArith, Bool.false_eq_true, ↓reduceIte, Option.some.injEq]
  rw [show BitVec.ofInt 64 18446744073709551615 = BitVec.allOnes 64 by decide, BitVec.and_allOnes,
    BitVec.toNat_ofInt]
  rw [Int.emod_eq_of_lt h0 (by simpa using h1), Int.toNat_of_nonneg h0]

section
variable {L : Linked} {u bh bm bk N : Nat} {b : BlockId} {m : Mem} (hT : L.target = Target.x86_64_linux)
include hT

theorem pv_par {x : String} (hx : x = "n" ∨ x = "from" ∨ x = "to" ∨ x = "via") {b' : BlockId}
    (hr : refBlock ⟨L, hAct u b⟩ (.local x) = some b') {w : Int} (hc : cellVal m b' 4 true 4 = some w)
    {l₁ l₂ : SrcPos} : pureVal ⟨L, hAct u b⟩ m (lvP x l₁ l₂) = some w := by
  rw [pv_load, readVal_eq intTy_tInt (vol_local hx) hr (access_int hT)]; exact hc

theorem pv_static (hL : Link L u bh bm bk N) {a : Act} (ha : a.unit = u) {s : String} (hs : s = "moves" ∨ s = "check")
    {b' : BlockId} (hr : refBlock ⟨L, a⟩ (.global s none) = some b') {w : Int} (hc : cellVal m b' 8 false 8 = some w)
    {l₁ l₂ : SrcPos} : pureVal ⟨L, a⟩ m (lvS s l₁ l₂) = some w := by
  rw [pv_load, readVal_eq intTy_tULL (hL.vol_static ha hs) hr (access_ull hT)]; exact hc

/-- `n == 0`. -/
theorem pv_condN {n : Int} (hc : cellVal m b 4 true 4 = some n) (l : List SrcPos) :
    pureVal ⟨L, hAct u b⟩ m (condN l) = some (if n = 0 then 1 else 0) := by
  rw [pv_cmp rfl rfl rfl (pv_par hT (.inl rfl) ref_n hc) pv_const]
  simp [cmpNum]

/-- The arguments of a recursive call, `n - 1, x, y, z`. -/
theorem pv_recArgs {k : Nat} (hk : k + 1 < 2 ^ 31) {x y z : String} {bx by' bz : BlockId} {vx vy vz : Int}
    (hcn : cellVal m b 4 true 4 = some ((k + 1 : Nat) : Int))
    (hx : x = "n" ∨ x = "from" ∨ x = "to" ∨ x = "via") (hrx : refBlock ⟨L, hAct u b⟩ (.local x) = some bx)
    (hcx : cellVal m bx 4 true 4 = some vx)
    (hy : y = "n" ∨ y = "from" ∨ y = "to" ∨ y = "via") (hry : refBlock ⟨L, hAct u b⟩ (.local y) = some by')
    (hcy : cellVal m by' 4 true 4 = some vy)
    (hz : z = "n" ∨ z = "from" ∨ z = "to" ∨ z = "via") (hrz : refBlock ⟨L, hAct u b⟩ (.local z) = some bz)
    (hcz : cellVal m bz 4 true 4 = some vz) (l : List SrcPos) :
    argVals ⟨L, hAct u b⟩ m (recArgs x y z l).toList = some [.int (k : Int), .int vx, .int vy, .int vz] := by
  have h0 : pureVal ⟨L, hAct u b⟩ m (.mk (.arith .sub (.signed 32) (lvP "n" l[0]! l[1]!) (cI 1 l[2]!) false) tInt
      .rvalue l[3]!) = some (k : Int) := by
    rw [pv_arith rfl rfl rfl (pv_par hT (.inl rfl) ref_n hcn) pv_const,
      intArith_sub_signed (by simp only [FitsSigned]; omega)]
    simp
  rw [show (recArgs x y z l).toList = [_, lvP x l[4]! l[5]!, lvP y l[6]! l[7]!, lvP z l[8]! l[9]!] from rfl]
  simp only [argVals, argVal, h0, pv_par hT hx hrx hcx, pv_par hT hy hry hcy, pv_par hT hz hrz hcz]

/-- The new value of `check`: one move folded in. -/
theorem pv_checkRhs (hL : Link L u bh bm bk N) {C f t : Nat} (hf : f < 3) (ht : t < 3)
    (hck : cellVal m bk 8 false 8 = some (C : Int)) (hcf : cellVal m (b + 1) 4 true 4 = some (f : Int))
    (hct : cellVal m (b + 2) 4 true 4 = some (t : Int)) (l lm : List SrcPos) :
    pureVal ⟨L, hAct u b⟩ m (checkRhs l lm) = some ((step C (f, t) : Nat) : Int) := by
  have h31 : pureVal ⟨L, hAct u b⟩ m (.mk (.conv .usualArith (cI 31 l[2]!) false false []) tULL .rvalue l[3]!) =
      some 31 := by
    rw [pv_conv rfl rfl rfl (by decide) pv_const, convInt_ull hT (by decide) (by decide)]
  have hmul := pv_arith (o := .mul) (k := .unsigned 64) (fe := false) (ty := tULL) (cat := .rvalue) (l := l[4]!) rfl rfl rfl
    (pv_static hT hL rfl (.inr rfl) hL.ref_check hck (l₁ := l[0]!) (l₂ := l[1]!)) h31
  rw [intArith_mul_unsigned] at hmul
  have hf3 := pv_arith (o := .mul) (k := .signed 32) (fe := false) (ty := tInt) (cat := .rvalue) (l := lm[3]!) rfl rfl rfl
    (pv_par (u := u) hT (.inr (.inl rfl)) ref_from hcf (l₁ := lm[0]!) (l₂ := lm[1]!)) (pv_const (v := 3) (t := tInt) (cat := .rvalue) (l := lm[2]!))
  rw [intArith_mul_signed (by simp only [FitsSigned]; omega)] at hf3
  have hft := pv_arith (o := .add) (k := .signed 32) (fe := false) (ty := tInt) (cat := .rvalue) (l := lm[6]!) rfl rfl rfl hf3
    (pv_par (u := u) hT (.inr (.inr (.inl rfl))) ref_to hct (l₁ := lm[4]!) (l₂ := lm[5]!))
  rw [intArith_add_signed (by simp only [FitsSigned]; omega)] at hft
  have hmv : pureVal ⟨L, hAct u b⟩ m (moveE lm) = some ((f : Int) * 3 + t) := by
    rw [moveE, pv_conv rfl rfl rfl (by decide) hft, convInt_ull hT (by omega) (by omega)]
  have hadd := pv_arith (o := .add) (k := .unsigned 64) (fe := false) (ty := tULL) (cat := .rvalue) (l := l[5]!) rfl rfl rfl hmul hmv
  rw [intArith_add_unsigned] at hadd
  rw [checkRhs, pv_arith rfl rfl rfl hadd pv_const, bitAnd_ones (by omega) (by omega)]
  congr 1
  have e : ((step C (f, t) : Nat) : Int) = ((C : Int) * 31 + ((f : Int) * 3 + t)) % 2 ^ 64 := by
    show (((C * 31 + (f * 3 + t)) % 2 ^ 64 : Nat) : Int) = _
    omega
  rw [e, Int.emod_add_emod]

/-- `moves++`. -/
theorem inc_moves (hL : Link L u bh bm bk N) {a : Act} (ha : a.unit = u) {x : Nat} (hx : x < 2 ^ 64)
    (hc : cellVal m bm 8 false 8 = some (x : Int)) {l : SrcPos} :
    Inc ⟨L, a⟩ m (.mk (.var (.global "moves" none)) tULL .lvalue l) true (.unsigned 64) tULL bm 8 false 8 x
      (((x : Int) + 1) % 2 ^ 64) .ullong :=
  ⟨⟨_, _, _, rfl, by simp only [refBlock, ha]; exact hL.rMoves, intTy_tULL, hL.vol_static ha (.inl rfl), access_ull hT, rfl⟩, hc,
    ⟨.ullong, false, 64, rfl, rfl, by rw [convInt_ull hT (by omega) (by omega)]; exact intArith_add_unsigned⟩⟩

/-- The update of `check`. -/
theorem asg_check (hL : Link L u bh bm bk N) {C f t : Nat} (hf : f < 3) (ht : t < 3)
    (hck : cellVal m bk 8 false 8 = some (C : Int)) (hcf : cellVal m (b + 1) 4 true 4 = some (f : Int))
    (hct : cellVal m (b + 2) 4 true 4 = some (t : Int)) (l lm : List SrcPos) {p : SrcPos} :
    Asg ⟨L, hAct u b⟩ m (.mk (.var (.global "check" none)) tULL .lvalue p) (checkRhs l lm) bk 8 false 8
      ((step C (f, t) : Nat) : Int) :=
  ⟨⟨_, _, _, rfl, hL.ref_check, intTy_tULL, hL.vol_static rfl (.inr rfl), access_ull hT⟩, cellAt_of_cellVal hck,
    pv_checkRhs hT hL hf ht hck hcf hct l lm⟩
end

end TrackerTheorems.Hanoi
