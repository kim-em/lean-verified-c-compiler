/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.Program
import TrackerTheorems.Logic.Call1

/-!
# The parts of `print_ulong`'s definition

The definition of `print_ulong` in the frozen AST (`program`),

    static void print_ulong(v)
      unsigned long v;
    {
      if (v >= 10)
        print_ulong(v / 10);
      putchar('0' + (int)(v % 10));
    }

and its parts, named, with their shapes, proved by evaluation
(`puBody_body`). The definition is old-style (C17 6.9.1p6, its body
`knr`), so its type has no prototype (6.7.6.3p14: `void ()`, `puFty`),
which is the type of the calls of it; its one parameter is an
`unsigned long`, which the default argument promotions leave as it is
(6.5.2.2p6). The constant `10`, an operand of operations on
`unsigned long`, is an `int` converted by the usual arithmetic
conversions (`c10`, C17 6.3.1.8p1). Also the types the unit's
definitions use.
-/

namespace TrackerTheorems.Gcdkr

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Logic

/-- `int`. -/
abbrev tInt : QualType := .mk (.int .int) {} none
/-- `unsigned int`. -/
abbrev tUInt : QualType := .mk (.int .uint) {} none
/-- `unsigned long`. -/
abbrev tULong : QualType := .mk (.int .ulong) {} none
/-- `void`. -/
abbrev tVoid : QualType := .mk .void {} none

/-- `print_ulong`'s declaration. -/
def puDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "print_ulong")).get!

/-- `print_ulong`'s body. -/
def puBody : FunctionBody := puDecl.body.get!

theorem puDecl_body : puDecl.body = some puBody := by rfl

/-- The rvalue of the parameter `v`. -/
abbrev lvV (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "v")) tULong .lvalue l₁) false false []) tULong .rvalue l₂
/-- `10`, converted to `unsigned long`. -/
abbrev c10 (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .usualArith (.mk (.intConst 10) tInt .rvalue l₁) false false []) tULong .rvalue l₂
/-- `v >= 10`. -/
abbrev condV (l : List SrcPos) : Expr :=
  .mk (.cmp .ge (.unsigned 64) (lvV l[0]! l[1]!) (c10 l[2]! l[3]!) false) tInt .rvalue l[4]!
/-- `v / 10`. -/
abbrev divV (l : List SrcPos) : Expr :=
  .mk (.arith .div (.unsigned 64) (lvV l[0]! l[1]!) (c10 l[2]! l[3]!) false) tULong .rvalue l[4]!
/-- `'0' + (int)(v % 10)`. -/
abbrev digitV (l : List SrcPos) : Expr :=
  .mk (.arith .add (.signed 32) (.mk (.intConst 48) tInt .rvalue l[0]!)
    (.mk (.conv .cast (.mk (.arith .rem (.unsigned 64) (lvV l[1]! l[2]!) (c10 l[3]! l[4]!) false) tULong .rvalue l[5]!)
      true false []) tInt .rvalue l[6]!) false) tInt .rvalue l[7]!
/-- `print_ulong`'s type, `void ()`: an old-style definition's, with no
prototype. -/
abbrev puFty : FunType := .mk tVoid [] false false
/-- `putchar`'s type. -/
abbrev pcFty : FunType := .mk tInt [tInt] false true

/-- **`print_ulong`'s body**: the two statements, in a block with no
declarations. -/
theorem puBody_body : ∃ (fnT pT gnT gT : QualType) (l₁ l₂ l₃ : List SrcPos) (a b c d e f : SrcPos),
    puBody.body = .block #[] #[.ite (condV l₁)
      (.expr (call1E (.global "print_ulong" none) fnT a pT b (divV l₂) puFty false tVoid .rvalue c)) .null,
      .expr (call1E (.global "putchar" none) gnT d gT e (digitV l₃) pcFty false tInt .rvalue f)] :=
  ⟨_, _, _, _, [_, _, _, _, _], [_, _, _, _, _], [_, _, _, _, _, _, _, _], _, _, _, _, _, _, rfl⟩

end TrackerTheorems.Gcdkr
