/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.PrintBody

/-!
# Facts about `print_long`'s body

Its activation, the x86-64 layout of `long`, and the values of the
body's pure expressions with the parameter's cell holding `x`: the
conditions `v < 0` and `v >= 10`, the negation `-v` of a `v` other than
`LONG_MIN`, and, for `x = n` non-negative, the
argument `v / 10` of the recursive call and the argument
`'0' + (int)(v % 10)` of the call of `putchar`, the code of `n`'s last
decimal digit (signed division and remainder truncate, C17 6.5.5p6,
which for a non-negative `n` is `Nat`'s).
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `print_long`'s context, its parameter in the block `b`. -/
abbrev plCtx (L : Linked) (u : Nat) (b : BlockId) : Ctx := ⟨L, plAct u b⟩

theorem plAct_fn (u : Nat) (b : BlockId) : (plAct u b).fn = plDecl := by rfl
theorem plAct_unit (u : Nat) (b : BlockId) : (plAct u b).unit = u := by rfl
theorem plAct_v (u : Nat) (b : BlockId) : (plAct u b).locals "v" = some b := by
  simp [Act.bind, bindFrom]

section
variable {L : Linked} (hT : L.target = Target.x86_64_linux)
include hT

theorem access_tL {es : Array LeanCFrontend.Ast.EnumInfo} : accessOf L.target es tL = some (.int 8 true, 8) := by rw [hT]; rfl
theorem width_long : L.target.intWidth .long = 64 := by rw [hT]; rfl
theorem width_int : L.target.intWidth .int = 32 := by rw [hT]; rfl

theorem convInt_long {x : Int} (h0 : -2 ^ 63 ≤ x) (h1 : x < 2 ^ 63) : convInt L.target .long x = x :=
  convInt_signed (by decide) (by rw [hT]; rfl) (by rw [width_long hT]; decide) (by rw [width_long hT]; simpa using h0)
    (by rw [width_long hT]; simpa using h1)

theorem convInt_int {x : Int} (h0 : -2 ^ 31 ≤ x) (h1 : x < 2 ^ 31) : convInt L.target .int x = x :=
  convInt_signed (by decide) (by rw [hT]; rfl) (by rw [width_int hT]; decide) (by rw [width_int hT]; simpa using h0)
    (by rw [width_int hT]; simpa using h1)
end

/-! ### Values -/

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} {x : Int} (hT : L.target = Target.x86_64_linux)
  (hc : cellVal M b 8 true 8 = some x)
include hT

theorem readVal_v (hc : cellVal M b 8 true 8 = some x) : readVal (plCtx L u b) M (.local "v") tL = some x := by
  rw [readVal_eq rfl rfl (show refBlock (plCtx L u b) (.local "v") = some b from plAct_v u b) (access_tL hT), hc]

theorem pureVal_rdL (hc : cellVal M b 8 true 8 = some x) (l₁ l₂ : SrcPos) :
    pureVal (plCtx L u b) M (rdL l₁ l₂) = some x := by
  simp only [pureVal]; exact readVal_v hT hc

theorem pureVal_cL {k : Int} (h0 : -2 ^ 31 ≤ k) (h1 : k < 2 ^ 31) (l₁ l₂ : SrcPos) :
    pureVal (plCtx L u b) M (cL k l₁ l₂) = some k := by
  simp only [pureVal, intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals, Option.map_some]
  simp (config := { decide := true }) only [↓reduceIte]
  rw [convInt_long hT (by omega) (by omega)]

include hc

/-- `v < 0`. -/
theorem pureVal_condNeg (l : List SrcPos) :
    pureVal (plCtx L u b) M (condNeg l) = some (if x < 0 then 1 else 0) := by
  rw [pureVal, pureVal_rdL hT hc, pureVal_cL hT (by decide) (by decide)]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]

/-- `-v`, for `v` not `LONG_MIN`. -/
theorem pureVal_negL (h0 : -2 ^ 63 < x) (h1 : x < 2 ^ 63) (l : List SrcPos) :
    pureVal (plCtx L u b) M (negL l) = some (-x) := by
  rw [pureVal, pureVal_rdL hT hc]
  simp (config := { decide := true }) only [intTy, Ast.Expr.ty, QualType.ty, QualType.quals, arithIntOf, ↓reduceIte,
    intUnary, checkS]
  rw [ite_eq_left (show FitsSigned 64 (-x) from ⟨by omega, by omega⟩)]

/-- `v >= 10`. -/
theorem pureVal_condGe (l : List SrcPos) :
    pureVal (plCtx L u b) M (condGe l) = some (if 10 ≤ x then 1 else 0) := by
  rw [pureVal, pureVal_rdL hT hc, pureVal_cL hT (by decide) (by decide)]
  simp (config := { decide := true }) [cmpNum, cmpIsInt, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]
end

section
variable {L : Linked} {u : Nat} {b : BlockId} {M : Mem} {n : Nat} (hT : L.target = Target.x86_64_linux)
  (hc : cellVal M b 8 true 8 = some (n : Int)) (hn : n < 2 ^ 63)
include hT hc hn

/-- `v / 10`, for `v = n ≥ 0`. -/
theorem pureVal_divL (l : List SrcPos) : pureVal (plCtx L u b) M (divL l) = some ((n / 10 : Nat) : Int) := by
  rw [pureVal, pureVal_rdL hT hc, pureVal_cL hT (by decide) (by decide)]
  simp only [intTy, Ast.Expr.ty, QualType.ty, QualType.quals, arithIntOf]
  simp (config := { decide := true }) only [↓reduceIte]
  have e : (n : Int).tdiv 10 = ((n / 10 : Nat) : Int) := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  rw [intArith_div_signed (by decide) (by rw [e]; exact ⟨by omega, by omega⟩), e]

/-- `v % 10`, for `v = n ≥ 0`. -/
theorem pureVal_remL (l : List SrcPos) : pureVal (plCtx L u b) M (remL l) = some ((n % 10 : Nat) : Int) := by
  rw [pureVal, pureVal_rdL hT hc, pureVal_cL hT (by decide) (by decide)]
  simp only [intTy, Ast.Expr.ty, QualType.ty, QualType.quals, arithIntOf]
  simp (config := { decide := true }) only [↓reduceIte]
  have e : (n : Int).tdiv 10 = ((n / 10 : Nat) : Int) := by rw [Int.tdiv_eq_ediv_of_nonneg (by omega)]; omega
  rw [intArith_rem_signed (by decide) (by rw [e]; exact ⟨by omega, by omega⟩), Int.tmod_eq_emod_of_nonneg (by omega)]
  exact congrArg some (by omega)

/-- **The argument of the call of `putchar`**, `'0' + (int)(v % 10)`, for
`v = n ≥ 0`: the code of `n`'s last digit. -/
theorem pureVal_digitL (l : List SrcPos) :
    pureVal (plCtx L u b) M (digitL l) = some (48 + ((n % 10 : Nat) : Int)) := by
  have hcast : pureVal (plCtx L u b) M (.mk (.conv .cast (remL (l.drop 1)) true false []) tI .rvalue l[6]!) =
      some ((n % 10 : Nat) : Int) := by
    rw [pureVal]
    · rw [pureVal_remL hT hc hn]
      simp only [intConvKind, intTy, Ast.Expr.ty, QualType.ty, QualType.quals]
      simp (config := { decide := true }) only [↓reduceIte]
      rw [Option.map_some, convInt_int hT (by omega) (by omega)]
    · intro _ _ _ h; cases h
    · intro _ _ _ _ h; cases h
    · intro _ _ _ _ _ h; cases h
  rw [pureVal, hcast]
  simp (config := { decide := true }) [intTy, arithIntOf, Ast.Expr.ty, pureVal, QualType.ty, QualType.quals]
  exact intArith_add_signed ⟨by omega, by omega⟩
end

end TrackerTheorems.Ptrdiff
