/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Isqrt.IsqrtBody
import TrackerTheorems.Logic.Call1

/-!
# The parts of `main`'s definition

The definition of `main` in the frozen AST (`program`),

    int main(void) {
      unsigned long n, sum = 0;
      for (n = 1; n <= 1000000000000UL; n *= 10) {
        print_ulong(isqrt(n));
        putchar(n == 1000000000000UL ? '\n' : ' ');
      }
      for (n = 0; n < 1000000; n++)
        sum += isqrt(n);
      print_ulong(sum);
      putchar('\n');
      return 0;
    }

and its parts, named, with their shapes, proved by evaluation
(`mainBody_body`). Each `for` statement is a block of its own (C17
6.8.5p5) holding the assignment of its first clause, as an expression
statement, then the loop. The constants `1` and `0` stored in `unsigned
long`s are `int`s converted as if by assignment (C17 6.5.16.1p2); the
constant `1000000000000UL` is an `unsigned long` already (6.4.4.1p5);
`10` in `n *= 10` and `1000000` in `n < 1000000` are `int`s converted by
the usual arithmetic conversions (6.3.1.8p1), and `n *= 10` and
`sum += isqrt(n)` compute in `unsigned long` (6.5.16.2p3). The frontend
gives a function's two `return`s (the explicit one, then the implicit
`return 0` of C17 5.1.2.2.3p1) as two statements.
-/

namespace TrackerTheorems.Isqrt

open LeanCFrontend LeanCFrontend.Ast VerifiedCC VerifiedCC.C VerifiedCC.Logic

/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!

/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem mainDecl_body : mainDecl.body = some mainBody := by rfl

/-- The `int` constant `k`. -/
abbrev cI (k : Int) (l : SrcPos) : Expr := .mk (.intConst k) tInt .rvalue l

/-- The `unsigned long` constant `1000000000000UL`. -/
abbrev cTop (l : SrcPos) : Expr := .mk (.intConst 1000000000000) tULong .rvalue l

/-- `x = k;`, the `int` constant `k` converted to `unsigned long`. -/
abbrev setS (x : String) (k : Int) (l : List SrcPos) : Stmt :=
  .expr (.mk (.assign (lvU x l[0]!) (.mk (.conv .assign (cI k l[1]!) false false []) tULong .rvalue l[2]!)) tULong
    .rvalue l[3]!)

/-- `n <= 1000000000000UL`. -/
abbrev leTop (l : List SrcPos) : Expr :=
  .mk (.cmp .le (.unsigned 64) (rdU "n" l[0]! l[1]!) (cTop l[2]!) false) tInt .rvalue l[3]!

/-- `n *= 10`. -/
abbrev mulS (l : List SrcPos) : Expr :=
  .mk (.compoundAssign .mul (.unsigned 64) (lvU "n" l[0]!) (cUA 10 l[1]! l[2]!) tULong .usualArith .assign false)
    tULong .rvalue l[3]!

/-- `n < 1000000`. -/
abbrev ltM (l : List SrcPos) : Expr :=
  .mk (.cmp .lt (.unsigned 64) (rdU "n" l[0]! l[1]!) (cUA 1000000 l[2]! l[3]!) false) tInt .rvalue l[4]!

/-- `n++`. -/
abbrev incS (l : List SrcPos) : Expr :=
  .mk (.incDec false true (lvU "n" l[0]!) (.unsigned 64) tULong false) tULong .rvalue l[1]!

/-- `print_ulong(e)`. -/
abbrev puCall (puT puP : QualType) (l : List SrcPos) (e : Expr) : Expr :=
  call1E (.global "print_ulong" none) puT l[0]! puP l[1]! e puFty false tVoid .rvalue l[2]!

/-- `putchar(e)`. -/
abbrev pcCall (pcT pcP : QualType) (l : List SrcPos) (e : Expr) : Expr :=
  call1E (.global "putchar" none) pcT l[0]! pcP l[1]! e pcFty false tInt .rvalue l[2]!

/-- `n == 1000000000000UL ? '\n' : ' '`. -/
abbrev sepE (l : List SrcPos) : Expr :=
  .mk (.cond (.mk (.cmp .eq (.unsigned 64) (rdU "n" l[0]! l[1]!) (cTop l[2]!) false) tInt .rvalue l[3]!)
    (cI 10 l[4]!) (cI 32 l[5]!)) tInt .rvalue l[6]!

/-- `isqrt(n)`, of designator type `iT` and pointer type `iP`. -/
abbrev isqrtN' (iT iP : QualType) (l : List SrcPos) : Expr :=
  isqrtCall iT iP l[0]! l[1]! "n" [l[2]!, l[3]!] l[4]!

/-- The first loop's body:
`{ print_ulong(isqrt(n)); putchar(n == 1000000000000UL ? '\n' : ' '); }`. -/
abbrev lineS (puT puP pcT pcP iT iP : QualType) (lp li lq ls : List SrcPos) : Stmt :=
  .block #[] #[.expr (puCall puT puP lp (isqrtN' iT iP li)), .expr (pcCall pcT pcP lq (sepE ls))]

/-- `sum += isqrt(n);`. -/
abbrev sumS (iT iP : QualType) (l li : List SrcPos) : Stmt :=
  .expr (.mk (.compoundAssign .add (.unsigned 64) (lvU "sum" l[0]!) (isqrtN' iT iP li) tULong .usualArith .assign
    false) tULong .rvalue l[1]!)

/-- The first loop, without its block. -/
abbrev for1 (puT puP pcT pcP iT iP : QualType) (lt lm lp li lq ls : List SrcPos) : Stmt :=
  .for (some (leTop lt)) (some (mulS lm)) (lineS puT puP pcT pcP iT iP lp li lq ls) .expr

/-- The second loop, without its block. -/
abbrev for2 (iT iP : QualType) (lt lc ls li : List SrcPos) : Stmt :=
  .for (some (ltM lt)) (some (incS lc)) (sumS iT iP ls li) .expr

/-- **`main`'s body**: the declarations of `n` and `sum` (initialised by
`0` converted), the two loops, each in its block after its first
clause, the calls after them, and the two `return 0`s. -/
theorem mainBody_body : ∃ (puT puP pcT pcP iT iP : QualType) (P : List (List SrcPos)),
    mainBody.body = .block #["n", "sum"] #[
      .init "n" #[],
      .init "sum" #[.store #[] (.mk (.conv .assign (cI 0 P[0]![0]!) false false []) tULong .rvalue P[0]![1]!)],
      .block #[] #[setS "n" 1 P[1]!, for1 puT puP pcT pcP iT iP P[2]! P[3]! P[4]! P[5]! P[6]! P[7]!],
      .block #[] #[setS "n" 0 P[8]!, for2 iT iP P[9]! P[10]! P[11]! P[12]!],
      .expr (puCall puT puP P[13]! (rdU "sum" P[14]![0]! P[14]![1]!)),
      .expr (pcCall pcT pcP P[15]! (cI 10 P[16]![0]!)),
      .ret (some (cI 0 P[17]![0]!)), .ret (some (cI 0 P[18]![0]!))] :=
  ⟨_, _, _, _, _, _,
    [[_, _], [_, _, _, _], [_, _, _, _], [_, _, _, _], [_, _, _], [_, _, _, _, _], [_, _, _], [_, _, _, _, _, _, _],
      [_, _, _, _], [_, _, _, _, _], [_, _], [_, _], [_, _, _, _, _], [_, _, _], [_, _], [_, _, _], [_], [_], [_]],
    rfl⟩

theorem mainBody_params : mainBody.params.toList = [] := by rfl

theorem mainBody_vol : hasVolParam mainBody = false := by rfl

end TrackerTheorems.Isqrt
