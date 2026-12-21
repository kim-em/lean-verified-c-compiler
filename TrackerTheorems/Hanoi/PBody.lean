/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Hanoi.Body
import TrackerTheorems.Logic.CallN

/-!
# The parts of `hanoi`'s body, `print_ull` and `main`

The statements of `hanoi`'s body (its recursive calls' arguments and the
update of `check`, `hanoiBody_body'`), and the definitions of
`print_ull` and `main` in the frozen AST (`program`), and their parts, named, with their shapes, proved by
evaluation.
-/

namespace TrackerTheorems.Hanoi

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Logic

/-- `print_ull`'s declaration. -/
def puDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "print_ull")).get!

/-- `print_ull`'s body. -/
def puBody : FunctionBody := puDecl.body.get!

/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!

/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem puDecl_body : puDecl.body = some puBody := by rfl
theorem mainDecl_body : mainDecl.body = some mainBody := by rfl

/-- `void`. -/
abbrev tVoid : QualType := .mk .void {} none

/-- The rvalue of the parameter `v`. -/
abbrev lvV (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (.mk (.var (.local "v")) tULL .lvalue l₁) false false []) tULL .rvalue l₂
/-- `10`, converted to `unsigned long long`. -/
abbrev c10 (l₁ l₂ : SrcPos) : Expr := .mk (.conv .usualArith (.mk (.intConst 10) tInt .rvalue l₁) false false []) tULL .rvalue l₂
/-- `v >= 10`. -/
abbrev condV (l : List SrcPos) : Expr :=
  .mk (.cmp .ge (.unsigned 64) (lvV l[0]! l[1]!) (c10 l[2]! l[3]!) false) tInt .rvalue l[4]!
/-- `v / 10`. -/
abbrev divV (l : List SrcPos) : Expr :=
  .mk (.arith .div (.unsigned 64) (lvV l[0]! l[1]!) (c10 l[2]! l[3]!) false) tULL .rvalue l[4]!
/-- `'0' + (int)(v % 10)`. -/
abbrev digitV (l : List SrcPos) : Expr :=
  .mk (.arith .add (.signed 32) (.mk (.intConst 48) tInt .rvalue l[0]!)
    (.mk (.conv .cast (.mk (.arith .rem (.unsigned 64) (lvV l[1]! l[2]!) (c10 l[3]! l[4]!) false) tULL .rvalue l[5]!)
      true false []) tInt .rvalue l[6]!) false) tInt .rvalue l[7]!
/-- `print_ull`'s type. -/
abbrev puFty : FunType := .mk tVoid [tULL] false true
/-- `putchar`'s type. -/
abbrev pcFty : FunType := .mk tInt [tInt] false true

theorem puBody_body : ∃ (fnT pT gnT gT : QualType) (l₁ l₂ l₃ : List SrcPos) (a b c d e f : SrcPos),
    puBody.body = .block #[] #[.ite (condV l₁)
      (.expr (call1E (.global "print_ull" none) fnT a pT b (divV l₂) puFty false tVoid .rvalue c)) .null,
      .expr (call1E (.global "putchar" none) gnT d gT e (digitV l₃) pcFty false tInt .rvalue f)] :=
  ⟨_, _, _, _, [_, _, _, _, _], [_, _, _, _, _], [_, _, _, _, _, _, _, _], _, _, _, _, _, _, rfl⟩

/-- `hanoi`'s type. -/
abbrev hanoiFty : FunType := .mk tVoid [tInt, tInt, tInt, tInt] false true

/-- The rvalue of the static `s`. -/
abbrev lvS (s : String) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.global s none)) tULL .lvalue l₁) false false []) tULL .rvalue l₂

/-- An `int`-typed constant node (the program's are representable `int`s). -/
abbrev cI (v : Int) (l : SrcPos) : Expr := .mk (.intConst v) tInt .rvalue l

/-- The arguments of the call `hanoi(27, 0, 2, 1)`. -/
abbrev mainArgs (l : List SrcPos) : Array Expr := #[cI 27 l[0]!, cI 0 l[1]!, cI 2 l[2]!, cI 1 l[3]!]

theorem mainBody_body : ∃ (fnT pT gnT gT hnT hT' inT iT jnT jT : QualType) (l : List SrcPos)
    (a b c d e f g h i j k p q r s t w y z : SrcPos),
    mainBody.body = .block #[] #[
      .expr (callNE (.global "hanoi" none) fnT a pT b (mainArgs l) hanoiFty false tVoid .rvalue c),
      .expr (call1E (.global "print_ull" none) gnT d gT e (lvS "moves" f g) puFty false tVoid .rvalue h),
      .expr (call1E (.global "putchar" none) hnT i hT' j (cI 32 k) pcFty false tInt .rvalue p),
      .expr (call1E (.global "print_ull" none) inT q iT r (lvS "check" s t) puFty false tVoid .rvalue w),
      .expr (call1E (.global "putchar" none) jnT y jT z (cI 10 l[4]!) pcFty false tInt .rvalue l[5]!),
      .ret (some (cI 0 l[6]!)), .ret (some (cI 0 l[7]!))] :=
  ⟨_, _, _, _, _, _, _, _, _, _, [_, _, _, _, _, _, _, _], _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    rfl⟩

/-! ### `hanoi` -/

/-- The rvalue of `hanoi`'s parameter `x`. -/
abbrev lvP (x : String) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) tInt .lvalue l₁) false false []) tInt .rvalue l₂

/-- `n == 0`. -/
abbrev condN (l : List SrcPos) : Expr :=
  .mk (.cmp .eq (.signed 32) (lvP "n" l[0]! l[1]!) (cI 0 l[2]!) false) tInt .rvalue l[3]!

/-- The arguments of a recursive call: `n - 1, x, y, z`. -/
abbrev recArgs (x y z : String) (l : List SrcPos) : Array Expr :=
  #[.mk (.arith .sub (.signed 32) (lvP "n" l[0]! l[1]!) (cI 1 l[2]!) false) tInt .rvalue l[3]!,
    lvP x l[4]! l[5]!, lvP y l[6]! l[7]!, lvP z l[8]! l[9]!]

/-- `moves++`. -/
abbrev incMoves (l₁ l₂ : SrcPos) : Expr :=
  .mk (.incDec false true (.mk (.var (.global "moves" none)) tULL .lvalue l₁) (.unsigned 64) tULL false) tULL .rvalue l₂

/-- `(unsigned long long)(from * 3 + to)`. -/
abbrev moveE (l : List SrcPos) : Expr :=
  .mk (.conv .cast (.mk (.arith .add (.signed 32)
      (.mk (.arith .mul (.signed 32) (lvP "from" l[0]! l[1]!) (cI 3 l[2]!) false) tInt .rvalue l[3]!)
      (lvP "to" l[4]! l[5]!) false) tInt .rvalue l[6]!) true false []) tULL .rvalue l[7]!

/-- `(check * 31 + (unsigned long long)(from * 3 + to)) & 0xffffffffffffffffULL`. -/
abbrev checkRhs (l lm : List SrcPos) : Expr :=
  .mk (.arith .bitAnd (.unsigned 64)
    (.mk (.arith .add (.unsigned 64)
      (.mk (.arith .mul (.unsigned 64) (lvS "check" l[0]! l[1]!)
        (.mk (.conv .usualArith (cI 31 l[2]!) false false []) tULL .rvalue l[3]!) false) tULL .rvalue l[4]!)
      (moveE lm) false) tULL .rvalue l[5]!)
    (.mk (.intConst 18446744073709551615) tULL .rvalue l[6]!) false) tULL .rvalue l[7]!

/-- The update of `check`. -/
abbrev asgCheck (l lm : List SrcPos) (a b : SrcPos) : Expr :=
  .mk (.assign (.mk (.var (.global "check" none)) tULL .lvalue a) (checkRhs l lm)) tULL .rvalue b

theorem hanoiBody_body' : ∃ (fnT pT gnT gT : QualType) (l₀ l₁ l₂ lm l₃ : List SrcPos) (a b c d e f g h i j : SrcPos),
    hanoiBody.body = .block #[] #[.ite (condN l₀) (.ret none) .null,
      .expr (callNE (.global "hanoi" none) fnT a pT b (recArgs "from" "via" "to" l₁) hanoiFty false tVoid .rvalue c),
      .expr (incMoves d e),
      .expr (asgCheck l₂ lm f g),
      .expr (callNE (.global "hanoi" none) gnT h gT i (recArgs "via" "to" "from" l₃) hanoiFty false tVoid .rvalue j)] :=
  ⟨_, _, _, _, [_, _, _, _], [_, _, _, _, _, _, _, _, _, _], [_, _, _, _, _, _, _, _], [_, _, _, _, _, _, _, _],
    [_, _, _, _, _, _, _, _, _, _], _, _, _, _, _, _, _, _, _, _, rfl⟩

end TrackerTheorems.Hanoi
