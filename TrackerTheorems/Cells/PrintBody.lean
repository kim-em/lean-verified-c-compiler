/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Cells.PrintSpec
import TrackerTheorems.Logic.Call1

/-!
# The parts of `print_long`'s definition

The body of `print_long` in the frozen AST (`program`), and its parts,
named, with their shapes, proved by evaluation (`plBody_body`): the
statement `if (v >= 10) print_long(v / 10);` (`condGe`, `divL`) and the
call `putchar('0' + (int)(v % 10))` (`digitL`). The constant `10`, an
operand of operations on `long`, is an `int` converted to `long` by the
usual arithmetic conversions (`cL`); `'0'` is an operand of an `int`
addition.
-/

namespace TrackerTheorems.Cells

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- The rvalue of the parameter `v`. -/
abbrev rdL (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "v")) tL .lvalue l₁) false false []) tL .rvalue l₂

/-- The `int` constant `k`, converted to `long` by the usual arithmetic
conversions (C17 6.3.1.8p1), for `k` in `int`'s range (`-2 ^ 31 ≤ k < 2 ^ 31`
on this target, as `pv_cvL` asks). -/
abbrev cL (k : Int) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .usualArith (.mk (.intConst k) tI .rvalue l₁) false false []) tL .rvalue l₂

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

/-- The statement `if (v >= 10) print_long(v / 10);`. -/
abbrev recS (gnT gT : QualType) (l₂ l₃ : List SrcPos) (d e f : SrcPos) : Stmt :=
  .ite (condGe l₂) (.expr (call1E (.global "print_long" none) gnT d gT e (divL l₃) plFty false tVoid .rvalue f)) .null

/-- The statement `putchar('0' + (int)(v % 10));`. -/
abbrev digS (hnT hT : QualType) (l₄ : List SrcPos) (g h i : SrcPos) : Stmt :=
  .expr (call1E (.global "putchar" none) hnT g hT h (digitL l₄) pcFty false tI .rvalue i)

/-- **`print_long`'s body**: the two statements, in a block with no
declarations. -/
theorem plBody_body : ∃ (gnT gT hnT hT : QualType) (l₂ l₃ l₄ : List SrcPos) (d e f g h i : SrcPos),
    plBody.body = .block #[] #[recS gnT gT l₂ l₃ d e f, digS hnT hT l₄ g h i] :=
  ⟨_, _, _, _, [_, _, _, _, _], [_, _, _, _, _], [_, _, _, _, _, _, _, _], _, _, _, _, _, _, rfl⟩

end TrackerTheorems.Cells
