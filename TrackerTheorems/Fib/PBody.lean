/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Fib.Body
import TrackerTheorems.Logic.Call1

/-!
# The parts of `print_ulong` and `main`

The definitions of `print_ulong` and `main` in the frozen AST
(`program`), and their parts, named, with their shapes, proved by
evaluation.
-/

namespace TrackerTheorems.Fib

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Logic

/-- `print_ulong`'s declaration. -/
def puDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "print_ulong")).get!

/-- `print_ulong`'s body. -/
def puBody : FunctionBody := puDecl.body.get!

/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!

/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem puDecl_body : puDecl.body = some puBody := by rfl
theorem mainDecl_body : mainDecl.body = some mainBody := by rfl

/-- `unsigned long`. -/
abbrev tULong : QualType := .mk (.int .ulong) {} none
/-- `void`. -/
abbrev tVoid : QualType := .mk .void {} none

/-- The rvalue of the parameter `v`. -/
abbrev lvV (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (.mk (.var (.local "v")) tULong .lvalue l₁) false false []) tULong .rvalue l₂
/-- `10`, converted to `unsigned long`. -/
abbrev c10 (l₁ l₂ : SrcPos) : Expr := .mk (.conv .usualArith (.mk (.intConst 10) tInt .rvalue l₁) false false []) tULong .rvalue l₂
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
/-- `print_ulong`'s type. -/
abbrev puFty : FunType := .mk tVoid [tULong] false true
/-- `putchar`'s type. -/
abbrev pcFty : FunType := .mk tInt [tInt] false true

theorem puBody_body : ∃ (fnT pT gnT gT : QualType) (l₁ l₂ l₃ : List SrcPos) (a b c d e f : SrcPos),
    puBody.body = .block #[] #[.ite (condV l₁)
      (.expr (call1E (.global "print_ulong" none) fnT a pT b (divV l₂) puFty false tVoid .rvalue c)) .null,
      .expr (call1E (.global "putchar" none) gnT d gT e (digitV l₃) pcFty false tInt .rvalue f)] :=
  ⟨_, _, _, _, [_, _, _, _, _], [_, _, _, _, _], [_, _, _, _, _, _, _, _], _, _, _, _, _, _, rfl⟩

/-- The rvalue of `main`'s `i`. -/
abbrev lvI (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (.mk (.var (.local "i")) tInt .lvalue l₁) false false []) tInt .rvalue l₂
/-- `i <= 38`. -/
abbrev condI (l : List SrcPos) : Expr :=
  .mk (.cmp .le (.signed 32) (lvI l[0]! l[1]!) (.mk (.intConst 38) tInt .rvalue l[2]!) false) tInt .rvalue l[3]!
/-- `i++`. -/
abbrev stepI (l₁ l₂ : SrcPos) : Expr :=
  .mk (.incDec false true (.mk (.var (.local "i")) tInt .lvalue l₁) (.signed 32) tInt false) tInt .rvalue l₂
/-- `fib`'s type. -/
abbrev fibFty : FunType := .mk tLong [tInt] false true
/-- `(unsigned long)fib(i)`. -/
abbrev argF (fnT pT : QualType) (l : List SrcPos) : Expr :=
  .mk (.conv .cast (call1E (.global "fib" none) fnT l[0]! pT l[1]! (lvI l[2]! l[3]!) fibFty false tLong .rvalue l[4]!)
    true false []) tULong .rvalue l[5]!
/-- The loop's body. -/
abbrev loopBody (fnT pT gnT gT hnT hT : QualType) (l : List SrcPos) (a b c d e f g : SrcPos) : Stmt :=
  .block #[] #[.expr (call1E (.global "print_ulong" none) gnT a gT b (argF fnT pT l) puFty false tVoid .rvalue c),
    .expr (call1E (.global "putchar" none) hnT d hT e (.mk (.intConst 10) tInt .rvalue f) pcFty false tInt .rvalue g)]

theorem mainBody_body : ∃ (fnT pT gnT gT hnT hT : QualType) (l lc : List SrcPos) (a b c d e f g p q r s t u w : SrcPos),
    mainBody.body = .block #["i"] #[.init "i" #[],
      .block #[] #[.expr (.mk (.assign (.mk (.var (.local "i")) tInt .lvalue p) (.mk (.intConst 0) tInt .rvalue q)) tInt .rvalue r),
        .for (some (condI lc)) (some (stepI s t)) (loopBody fnT pT gnT gT hnT hT l a b c d e f g) .expr],
      .ret (some (.mk (.intConst 0) tInt .rvalue u)), .ret (some (.mk (.intConst 0) tInt .rvalue w))] :=
  ⟨_, _, _, _, _, _, [_, _, _, _, _, _], [_, _, _, _], _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩

end TrackerTheorems.Fib
