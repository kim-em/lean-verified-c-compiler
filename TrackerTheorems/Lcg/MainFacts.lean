/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.MainBody
import TrackerTheorems.Lcg.PrintFacts
import TrackerTheorems.Logic.Frame
import TrackerTheorems.Logic.CallCond

/-!
# Facts of `main`'s body

`main`'s locals `sum` and `i`, their blocks `b` and `b + 1` in the
activation `mA u b`, and the values of `main`'s pure expressions from
their cells (`pv_*`): the loops' tests, the separator's test `i == 9`,
the arguments of `rand_seeded` (`0` and `0` converted to `unsigned
int`; `1` and `7u`), and `sum`'s value.
-/

namespace TrackerTheorems.Lcg

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-! ### The locals and the activation -/

/-- `main`'s local `x`. -/
def mLV (x : String) : LocalVar := ((Act.start 0 mainDecl mainBody).localVar x).get!

/-- `main`'s activation, `sum` in the block `b`, `i` in `b + 1`. -/
abbrev mA (u : Nat) (b : BlockId) : Act := bindFrom (Act.start u mainDecl mainBody) ["sum", "i"] b

/-- Its context. -/
abbrev mX (L : Linked) (u : Nat) (b : BlockId) : Ctx := ⟨L, mA u b⟩

section
variable {L : Linked} {u : Nat} {b : BlockId}

theorem mLV_eq (u : Nat) {x : String} (hx : x = "sum" ∨ x = "i") :
    (Act.start u mainDecl mainBody).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl <;> rfl

theorem mA_localVar (u : Nat) (b : BlockId) {x : String} (hx : x = "sum" ∨ x = "i") :
    (mA u b).localVar x = some (mLV x) := by
  rcases hx with rfl | rfl <;> rfl

theorem mLV_sum : (mLV "sum").type = tULong := by rfl
theorem mLV_i : (mLV "i").type = tInt := by rfl

theorem mLV_sum_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "sum") 8 false := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mLV_i_int (hT : L.target = Target.x86_64_linux) : IntVar L.target (mLV "i") 4 true := by
  rw [hT]; exact IntVar.x86 rfl rfl (by simp [x86Ints])

theorem mA_sum (u : Nat) (b : BlockId) : (mA u b).locals "sum" = some b :=
  bindFrom_locals (xs := ["sum", "i"]) b 0 (by decide) (by decide)

theorem mA_i (u : Nat) (b : BlockId) : (mA u b).locals "i" = some (b + 1) :=
  bindFrom_locals (xs := ["sum", "i"]) b 1 (by decide) (by decide)

theorem mA_unit (u : Nat) (b : BlockId) : (mA u b).unit = u := rfl

theorem mA_fn (u : Nat) (b : BlockId) : (mA u b).fn = mainDecl := rfl

theorem refBlock_global_m {s : String} {b' : BlockId} (h : L.resolve u s = some b') :
    refBlock (mX L u b) (.global s none) = some b' := h

theorem refBlock_sum : refBlock (mX L u b) (.local "sum") = some b := mA_sum u b

theorem refBlock_i : refBlock (mX L u b) (.local "i") = some (b + 1) := mA_i u b

theorem declVol_sum : declVol (mX L u b) (.local "sum") = false := by rfl

theorem declVol_i : declVol (mX L u b) (.local "i") = false := by rfl
end

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} (hT : L.target = Target.x86_64_linux)
include hT

omit hT in
theorem pv_cI (k : Int) (l : SrcPos) : pureVal (mX L u b) M (cI k l) = some k := rfl

theorem pv_cU0 (l₁ l₂ : SrcPos) : pureVal (mX L u b) M (cU0 l₁ l₂) = some 0 := by
  simp [pureVal, intConvKind, intTy, Expr.ty, QualType.ty, convInt, hT, QualType.quals]
  rfl

theorem pv_rdS {x : Int} (hc : cellVal M b 8 false 8 = some x) (l₁ l₂ : SrcPos) :
    pureVal (mX L u b) M (lvSum l₁ l₂) = some x := by
  simp only [pureVal]
  rw [readVal_eq rfl declVol_sum refBlock_sum (access_ulong hT), hc]

theorem pv_rdI {x : Int} (hc : cellVal M (b + 1) 4 true 4 = some x) (l₁ l₂ : SrcPos) :
    pureVal (mX L u b) M (lvI l₁ l₂) = some x := by
  simp only [pureVal]
  rw [readVal_eq rfl declVol_i refBlock_i (access_int hT), hc]

/-- `i < n`. -/
theorem pv_condI {j : Nat} (hc : cellVal M (b + 1) 4 true 4 = some (j : Int)) (n : Int) (l₁ l₂ l₃ l₄ : SrcPos) :
    pureVal (mX L u b) M (condI n l₁ l₂ l₃ l₄) = some (if (j : Int) < n then 1 else 0) := by
  rw [pureVal, pv_rdI hT hc]
  simp [cmpNum, cmpIsInt, intTy_tInt, Ast.Expr.ty, pureVal]

/-- `i == 9`. -/
theorem pv_eq9 {j : Nat} (hc : cellVal M (b + 1) 4 true 4 = some (j : Int)) (l₁ l₂ l₃ l₄ : SrcPos) :
    pureVal (mX L u b) M (.mk (.cmp .eq (.signed 32) (lvI l₁ l₂) (cI 9 l₃) false) tInt .rvalue l₄) =
      some (if j = 9 then 1 else 0) := by
  rw [pureVal, pv_rdI hT hc]
  simp [cmpNum, cmpIsInt, intTy_tInt, Ast.Expr.ty, pureVal]
  by_cases h : j = 9 <;> simp [h] <;> omega

/-- The arguments `(0, 0)` of `rand_seeded`. -/
theorem pv_args0 (l₁ l₂ l₃ : SrcPos) :
    argVals (mX L u b) M (#[cI 0 l₁, cU0 l₂ l₃] : Array Expr).toList = some [.int 0, .int ((0 : Nat) : Int)] := by
  simp only [argVals, argVal, pv_cI, pv_cU0 hT]
  rfl

omit hT in
/-- The arguments `(1, 7u)` of `rand_seeded`. -/
theorem pv_args1 (l₁ l₂ : SrcPos) :
    argVals (mX L u b) M (#[cI 1 l₁, cU 7 l₂] : Array Expr).toList = some [.int 1, .int ((7 : Nat) : Int)] := by
  rfl
end

theorem args0_ty (l₁ l₂ l₃ : SrcPos) :
    (#[cI 0 l₁, cU0 l₂ l₃] : Array Expr).toList.map (·.ty.ty) = [.int .int, .int .uint] := rfl

theorem args1_ty (l₁ l₂ : SrcPos) :
    (#[cI 1 l₁, cU 7 l₂] : Array Expr).toList.map (·.ty.ty) = [.int .int, .int .uint] := rfl

end TrackerTheorems.Lcg
