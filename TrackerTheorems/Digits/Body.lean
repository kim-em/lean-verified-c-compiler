/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Digits.Program
import TrackerTheorems.Logic.IncCall1

/-!
# The parts of `digits`' definitions

The definitions of `next_digit`, `print_ulong` and `main` in the frozen
AST (`program`), and their parts, named, with their shapes, proved by
evaluation (`ndBody_body`, `puBody_body`, `mainBody_body`). The globals
`buf`, `len` and `pending` are the unit's objects of those symbols, which
the bodies name as globals. In `print_ulong`, `buf[len++]` and
`buf[--len]` are `*(buf + I)`, `buf` decayed to a pointer to its first
element (C17 6.3.2.1p3) and `I` the increment or decrement; the byte
read for `putchar` is converted to `int` as if by assignment
(6.5.2.2p7). The frontend gives `main`'s two `return`s (the explicit
one, then the implicit `return 0` of C17 5.1.2.2.3p1) as two statements.
-/

namespace TrackerTheorems.Digits

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Logic

/-- `int`. -/
abbrev tInt : QualType := .mk (.int .int) {} none
/-- `char`. -/
abbrev tChar : QualType := .mk (.int .char) {} none
/-- `unsigned long`. -/
abbrev tULong : QualType := .mk (.int .ulong) {} none
/-- `void`. -/
abbrev tVoid : QualType := .mk .void {} none
/-- `char[32]`. -/
abbrev tBuf : QualType := .mk (.array tChar (.fixed 32)) {} none
/-- `char *`. -/
abbrev tPC : QualType := .mk (.pointer tChar) {} none

/-- `next_digit`'s type. -/
abbrev ndFty : FunType := .mk tChar [] false true
/-- `print_ulong`'s type. -/
abbrev puFty : FunType := .mk tVoid [tULong] false true
/-- `putchar`'s type. -/
abbrev pcFty : FunType := .mk tInt [tInt] false true

/-- `next_digit`'s declaration. -/
def ndDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "next_digit")).get!
/-- `next_digit`'s body. -/
def ndBody : FunctionBody := ndDecl.body.get!
/-- `print_ulong`'s declaration. -/
def puDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "print_ulong")).get!
/-- `print_ulong`'s body. -/
def puBody : FunctionBody := puDecl.body.get!
/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!
/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem ndDecl_body : ndDecl.body = some ndBody := by rfl
theorem puDecl_body : puDecl.body = some puBody := by rfl
theorem mainDecl_body : mainDecl.body = some mainBody := by rfl

/-! ### Common parts -/

/-- The `int` constant `k`. -/
abbrev cI (k : Int) (l : SrcPos) : Expr := .mk (.intConst k) tInt .rvalue l
/-- The `int` constant `k`, converted to `unsigned long` by the usual
arithmetic conversions. -/
abbrev cUL (k : Int) (l₁ l₂ : SrcPos) : Expr := .mk (.conv .usualArith (cI k l₁) false false []) tULong .rvalue l₂
/-- The lvalue of the global `s` of type `t`. -/
abbrev gv (s : String) (t : QualType) (l : SrcPos) : Expr := .mk (.var (.global s none)) t .lvalue l
/-- The rvalue of the global `s` of type `t`. -/
abbrev rdG (s : String) (t : QualType) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (gv s t l₁) false false []) t .rvalue l₂
/-- `buf`, decayed. -/
abbrev bufD (l₁ l₂ : SrcPos) : Expr := .mk (.conv .arrayDecay (gv "buf" tBuf l₁) false false []) tPC .rvalue l₂

/-! ### `next_digit` -/

/-- `(char)('0' + (int)(pending % 10))`. -/
abbrev digE (l : List SrcPos) : Expr :=
  .mk (.conv .cast (.mk (.arith .add (.signed 32) (cI 48 l[0]!)
    (.mk (.conv .cast (.mk (.arith .rem (.unsigned 64) (rdG "pending" tULong l[1]! l[2]!) (cUL 10 l[3]! l[4]!) false)
      tULong .rvalue l[5]!) true false []) tInt .rvalue l[6]!) false) tInt .rvalue l[7]!) true false []) tChar
    .rvalue l[8]!

/-- `pending /= 10`. -/
abbrev divP (l : List SrcPos) : Expr :=
  .mk (.compoundAssign .div (.unsigned 64) (gv "pending" tULong l[0]!) (cUL 10 l[1]! l[2]!) tULong .usualArith
    .assign false) tULong .rvalue l[3]!

/-- The rvalue of `next_digit`'s `c`. -/
abbrev rdC (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "c")) tChar .lvalue l₁) false false []) tChar .rvalue l₂

/-- **`next_digit`'s body.** -/
theorem ndBody_body : ∃ l : List SrcPos, ndBody.body = .block #["c"] #[
    .init "c" #[.store #[] (digE l)], .expr (divP (l.drop 9)), .ret (some (rdC l[13]! l[14]!))] :=
  ⟨[_, _, _, _, _, _, _, _, _, _, _, _, _, _, _], rfl⟩

/-! ### `print_ulong` -/

/-- `len`'s increment or decrement. -/
abbrev incLen (pre inc : Bool) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.incDec pre inc (gv "len" tInt l₁) (.signed 32) tInt false) tInt .rvalue l₂

/-- `*(buf + I)`, for `I` the change of `len`. -/
abbrev bufAt (pre inc : Bool) (l : List SrcPos) : Expr :=
  .mk (.deref (.mk (.ptrAdd (bufD l[0]! l[1]!) (incLen pre inc l[2]! l[3]!) 1 false) tPC .rvalue l[4]!) true) tChar
    .lvalue l[5]!

/-- `next_digit()`. -/
abbrev ndCall (t pT : QualType) (l : List SrcPos) : Expr :=
  callNE (.global "next_digit" none) t l[0]! pT l[1]! #[] ndFty false tChar .rvalue l[2]!

/-- `buf[len++] = next_digit()`. -/
abbrev storeD (t pT : QualType) (l : List SrcPos) : Expr :=
  .mk (.assign (bufAt false true l) (ndCall t pT (l.drop 6))) tChar .rvalue l[9]!

/-- `pending != 0`. -/
abbrev condP (l : List SrcPos) : Expr :=
  .mk (.cmp .ne (.unsigned 64) (rdG "pending" tULong l[0]! l[1]!) (cUL 0 l[2]! l[3]!) false) tInt .rvalue l[4]!

/-- `len > 0`. -/
abbrev condL (l : List SrcPos) : Expr :=
  .mk (.cmp .gt (.signed 32) (rdG "len" tInt l[0]! l[1]!) (cI 0 l[2]!) false) tInt .rvalue l[3]!

/-- `buf[--len]`, read and converted to `int`. -/
abbrev argB (l : List SrcPos) : Expr :=
  .mk (.conv .assign (.mk (.conv .lvalue (bufAt true false l) false false []) tChar .rvalue l[6]!) false false [])
    tInt .rvalue l[7]!

/-- `putchar(e)`. -/
abbrev pcCall (pcT : QualType) (l₁ : SrcPos) (pcP : QualType) (l₂ : SrcPos) (e : Expr) (l₃ : SrcPos) : Expr :=
  call1E (.global "putchar" none) pcT l₁ pcP l₂ e pcFty false tInt .rvalue l₃

/-- **`print_ulong`'s body.** -/
theorem puBody_body : ∃ (t pT pcT pcP : QualType) (l : List SrcPos), puBody.body = .block #[] #[
    .expr (.mk (.assign (gv "len" tInt l[0]!) (cI 0 l[1]!)) tInt .rvalue l[2]!),
    .expr (.mk (.assign (gv "pending" tULong l[3]!)
      (.mk (.conv .lvalue (.mk (.var (.local "v")) tULong .lvalue l[4]!) false false []) tULong .rvalue l[5]!))
      tULong .rvalue l[6]!),
    .doWhile (.expr (storeD t pT (l.drop 7))) (condP (l.drop 17)),
    .while (condL (l.drop 22)) (.expr (pcCall pcT l[26]! pcP l[27]! (argB (l.drop 28)) l[36]!))] :=
  ⟨_, _, _, _, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _], rfl⟩

/-! ### `main` -/

/-- The rvalue of `main`'s local `x` of type `t`. -/
abbrev rdL (x : String) (t : QualType) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) false false []) t .rvalue l₂
/-- `i = 0`. -/
abbrev asgI0 (l₁ l₂ l₃ : SrcPos) : Expr := .mk (.assign (.mk (.var (.local "i")) tInt .lvalue l₁) (cI 0 l₂)) tInt .rvalue l₃
/-- `i < n`. -/
abbrev condI (n : Int) (l₁ l₂ l₃ l₄ : SrcPos) : Expr :=
  .mk (.cmp .lt (.signed 32) (rdL "i" tInt l₁ l₂) (cI n l₃) false) tInt .rvalue l₄
/-- `i++`. -/
abbrev stepI (l₁ l₂ : SrcPos) : Expr :=
  .mk (.incDec false true (.mk (.var (.local "i")) tInt .lvalue l₁) (.signed 32) tInt false) tInt .rvalue l₂
/-- `print_ulong(e)`. -/
abbrev puCall (puT : QualType) (l₁ : SrcPos) (puP : QualType) (l₂ : SrcPos) (e : Expr) (l₃ : SrcPos) : Expr :=
  call1E (.global "print_ulong" none) puT l₁ puP l₂ e puFty false tVoid .rvalue l₃
/-- `i == 19 ? '\n' : ' '`. -/
abbrev sepE (l : List SrcPos) : Expr :=
  .mk (.cond (.mk (.cmp .eq (.signed 32) (rdL "i" tInt l[0]! l[1]!) (cI 19 l[2]!) false) tInt .rvalue l[3]!)
    (cI 10 l[4]!) (cI 32 l[5]!)) tInt .rvalue l[6]!
/-- `v * 7 + 1`. -/
abbrev nextV (l : List SrcPos) : Expr :=
  .mk (.arith .add (.unsigned 64) (.mk (.arith .mul (.unsigned 64) (rdL "v" tULong l[0]! l[1]!) (cUL 7 l[2]! l[3]!)
    false) tULong .rvalue l[4]!) (cUL 1 l[5]! l[6]!) false) tULong .rvalue l[7]!
/-- `(unsigned long)i`. -/
abbrev castI (l₁ l₂ l₃ : SrcPos) : Expr := .mk (.conv .cast (rdL "i" tInt l₁ l₂) true false []) tULong .rvalue l₃
/-- `sum += (unsigned long)i * (unsigned long)i`. -/
abbrev sumAdd (l : List SrcPos) : Expr :=
  .mk (.compoundAssign .add (.unsigned 64) (.mk (.var (.local "sum")) tULong .lvalue l[0]!)
    (.mk (.arith .mul (.unsigned 64) (castI l[1]! l[2]! l[3]!) (castI l[4]! l[5]! l[6]!) false) tULong .rvalue l[7]!)
    tULong .usualArith .assign false) tULong .rvalue l[8]!

/-- The first loop's body. -/
abbrev body1 (puT puP pcT pcP : QualType) (P : List SrcPos) : Stmt :=
  .block #[] #[
    .expr (puCall puT P[0]! puP P[1]! (rdL "v" tULong P[2]! P[3]!) P[4]!),
    .expr (pcCall pcT P[5]! pcP P[6]! (sepE (P.drop 7)) P[14]!),
    .expr (.mk (.assign (.mk (.var (.local "v")) tULong .lvalue P[15]!) (nextV (P.drop 16))) tULong .rvalue P[24]!)]

/-- **`main`'s body.** -/
theorem mainBody_body : ∃ (puT puP pcT pcP : QualType) (P : List SrcPos),
    mainBody.body = .block #["v", "sum", "i"] #[
      .init "v" #[.store #[] (.mk (.conv .assign (cI 1 P[0]!) false false []) tULong .rvalue P[1]!)],
      .init "sum" #[.store #[] (.mk (.conv .assign (cI 0 P[2]!) false false []) tULong .rvalue P[3]!)],
      .init "i" #[],
      .block #[] #[.expr (asgI0 P[4]! P[5]! P[6]!),
        .for (some (condI 20 P[7]! P[8]! P[9]! P[10]!)) (some (stepI P[11]! P[12]!)) (body1 puT puP pcT pcP (P.drop 13))
          .expr],
      .block #[] #[.expr (asgI0 P[38]! P[39]! P[40]!),
        .for (some (condI 100000 P[41]! P[42]! P[43]! P[44]!)) (some (stepI P[45]! P[46]!))
          (.expr (sumAdd (P.drop 47))) .expr],
      .expr (puCall puT P[56]! puP P[57]! (rdL "sum" tULong P[58]! P[59]!) P[60]!),
      .expr (pcCall pcT P[61]! pcP P[62]! (cI 10 P[63]!) P[64]!),
      .ret (some (cI 0 P[65]!)), .ret (some (cI 0 P[66]!))] :=
  ⟨_, _, _, _, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], rfl⟩

end TrackerTheorems.Digits
