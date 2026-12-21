/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.PrintSpec
import TrackerTheorems.Logic.Call1

/-!
# The parts of `print_long`'s definition

The body of `print_long` in the frozen AST (`program`), and its parts,
named, with their shapes, proved by evaluation (`plBody_body`): the
statement `if (v < 0) { putchar('-'); v = -v; }`, whose condition is
`condNeg` and whose assignment is `asgNeg`; the statement
`if (v >= 10) print_long(v / 10);` (`condGe`, `divL`); and the call
`putchar('0' + (int)(v % 10))` (`digitL`). The constants `0` and `10`,
operands of operations on `long`, are `int`s converted to `long` by the
usual arithmetic conversions (`cL`); `'0'` is an operand of an `int`
addition, and `'-'` an `int` argument of `putchar`.
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The rvalue of the parameter `v`. -/
abbrev rdL (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "v")) tL .lvalue l₁) false false []) tL .rvalue l₂

/-- The `int` constant `k`, converted to `long`. -/
abbrev cL (k : Int) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .usualArith (.mk (.intConst k) tI .rvalue l₁) false false []) tL .rvalue l₂

/-- `v < 0`. -/
abbrev condNeg (l : List SrcPos) : Expr :=
  .mk (.cmp .lt (.signed 64) (rdL l[0]! l[1]!) (cL 0 l[2]! l[3]!) false) tI .rvalue l[4]!

/-- `-v`. -/
abbrev negL (l : List SrcPos) : Expr := .mk (.unary .neg (.signed 64) (rdL l[0]! l[1]!)) tL .rvalue l[2]!

/-- `v = -v`. -/
abbrev asgNeg (l : List SrcPos) (a b : SrcPos) : Expr :=
  .mk (.assign (.mk (.var (.local "v")) tL .lvalue a) (negL l)) tL .rvalue b

/-- `v >= 10`. -/
abbrev condGe (l : List SrcPos) : Expr :=
  .mk (.cmp .ge (.signed 64) (rdL l[0]! l[1]!) (cL 10 l[2]! l[3]!) false) tI .rvalue l[4]!

/-- `v / 10`. -/
abbrev divL (l : List SrcPos) : Expr :=
  .mk (.arith .div (.signed 64) (rdL l[0]! l[1]!) (cL 10 l[2]! l[3]!) false) tL .rvalue l[4]!

/-- `v % 10`. -/
abbrev remL (l : List SrcPos) : Expr :=
  .mk (.arith .rem (.signed 64) (rdL l[0]! l[1]!) (cL 10 l[2]! l[3]!) false) tL .rvalue l[4]!

/-- `'0' + (int)(v % 10)`. -/
abbrev digitL (l : List SrcPos) : Expr :=
  .mk (.arith .add (.signed 32) (.mk (.intConst 48) tI .rvalue l[0]!)
    (.mk (.conv .cast (remL (l.drop 1)) true false []) tI .rvalue l[6]!) false) tI .rvalue l[7]!

/-- The statement `if (v < 0) { putchar('-'); v = -v; }`. -/
abbrev negS (fnT pT : QualType) (l₀ l₁ : List SrcPos) (a b c p q r : SrcPos) : Stmt :=
  .ite (condNeg l₀) (.block #[] #[
    .expr (call1E (.global "putchar" none) fnT a pT b (.mk (.intConst 45) tI .rvalue c) pcFty false tI .rvalue p),
    .expr (asgNeg l₁ q r)]) .null

/-- The statement `if (v >= 10) print_long(v / 10);`. -/
abbrev recS (gnT gT : QualType) (l₂ l₃ : List SrcPos) (d e f : SrcPos) : Stmt :=
  .ite (condGe l₂) (.expr (call1E (.global "print_long" none) gnT d gT e (divL l₃) plFty false tVoid .rvalue f)) .null

/-- The statement `putchar('0' + (int)(v % 10));`. -/
abbrev digS (hnT hT : QualType) (l₄ : List SrcPos) (g h i : SrcPos) : Stmt :=
  .expr (call1E (.global "putchar" none) hnT g hT h (digitL l₄) pcFty false tI .rvalue i)

/-- **`print_long`'s body**: the three statements, in a block with no
declarations. -/
theorem plBody_body : ∃ (fnT pT gnT gT hnT hT : QualType) (l₀ l₁ l₂ l₃ l₄ : List SrcPos)
    (a b c p q r d e f g h i : SrcPos),
    plBody.body = .block #[] #[negS fnT pT l₀ l₁ a b c p q r, recS gnT gT l₂ l₃ d e f, digS hnT hT l₄ g h i] :=
  ⟨_, _, _, _, _, _, [_, _, _, _, _], [_, _, _], [_, _, _, _, _], [_, _, _, _, _], [_, _, _, _, _, _, _, _],
    _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

end TrackerTheorems.Ptrdiff
