/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Gcdkr.GcdBody
import TrackerTheorems.Logic.Call1

/-!
# The parts of `main`'s definition

The definition of `main` in the frozen AST (`program`),

    int main(void) {
      unsigned long i, j, l = 1, sum = 0;
      for (i = 1; i <= 12; i++) {
        for (j = 1; j <= 12; j++) {
          print_ulong(gcd(i, j));
          putchar(j == 12 ? '\n' : ' ');
        }
      }
      for (i = 1; i <= 40; i++)
        l = lcm(l, i);
      for (i = 1; i <= 3000; i++)
        for (j = 1; j <= 300; j++)
          sum += gcd(i, j);
      print_ulong(l);
      putchar('\n');
      print_ulong(sum);
      putchar('\n');
      return 0;
    }

and its parts, named, with their shapes, proved by evaluation
(`mainBody_body`). Each `for` statement is a block of its own (C17
6.8.5p5) holding the assignment of its first clause, as an expression
statement, then the loop. The constants `1` and `0` stored in `unsigned
long`s are `int`s converted as if by assignment (C17 6.5.16.1p2), those
compared with `i` and `j` are converted by the usual arithmetic
conversions (6.3.1.8p1), and `sum += gcd(i, j)` computes in `unsigned
long`, `gcd`'s type (6.5.16.2p3). The calls of `gcd`, `lcm` and
`print_ulong` have their old-style type, `unsigned long ()` or `void ()`
(`gFty`, `puFty`). The frontend gives a function's two `return`s (the
explicit one, then the implicit `return 0` of C17 5.1.2.2.3p1) as two
statements.
-/

namespace TrackerTheorems.Gcdkr

open LeanCFrontend LeanCFrontend.Ast VerifiedCC VerifiedCC.C VerifiedCC.Logic

/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!

/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem mainDecl_body : mainDecl.body = some mainBody := by rfl

/-- The `int` constant `k`. -/
abbrev cI (k : Int) (l : SrcPos) : Expr := .mk (.intConst k) tInt .rvalue l

/-- `x = k;`, the `int` constant `k` converted to `unsigned long`. -/
abbrev setS (x : String) (k : Int) (l : List SrcPos) : Stmt :=
  .expr (.mk (.assign (lvU x l[0]!) (.mk (.conv .assign (cI k l[1]!) false false []) tULong .rvalue l[2]!)) tULong
    .rvalue l[3]!)

/-- `x <= n`. -/
abbrev leS (x : String) (n : Int) (l : List SrcPos) : Expr :=
  .mk (.cmp .le (.unsigned 64) (rdU x l[0]! l[1]!) (cUA n l[2]! l[3]!) false) tInt .rvalue l[4]!

/-- `x++`. -/
abbrev incS (x : String) (l : List SrcPos) : Expr :=
  .mk (.incDec false true (lvU x l[0]!) (.unsigned 64) tULong false) tULong .rvalue l[1]!

/-- `for (x = 1; x <= n; x++) body`, without its block. -/
abbrev forS (x : String) (n : Int) (body : Stmt) (l : List SrcPos) : Stmt :=
  .for (some (leS x n [l[4]!, l[5]!, l[6]!, l[7]!, l[8]!])) (some (incS x [l[9]!, l[10]!])) body .expr

/-- `for (x = 1; x <= n; x++) body`, its block. -/
abbrev loopS (x : String) (n : Int) (body : Stmt) (l : List SrcPos) : Stmt :=
  .block #[] #[setS x 1 [l[0]!, l[1]!, l[2]!, l[3]!], forS x n body l]

/-- `print_ulong(e)`. -/
abbrev puCall (puT puP : QualType) (l : List SrcPos) (e : Expr) : Expr :=
  call1E (.global "print_ulong" none) puT l[0]! puP l[1]! e puFty false tVoid .rvalue l[2]!

/-- `putchar(e)`. -/
abbrev pcCall (pcT pcP : QualType) (l : List SrcPos) (e : Expr) : Expr :=
  call1E (.global "putchar" none) pcT l[0]! pcP l[1]! e pcFty false tInt .rvalue l[2]!

/-- `j == 12 ? '\n' : ' '`. -/
abbrev sepE (l : List SrcPos) : Expr :=
  .mk (.cond (.mk (.cmp .eq (.unsigned 64) (rdU "j" l[0]! l[1]!) (cUA 12 l[2]! l[3]!) false) tInt .rvalue l[4]!)
    (cI 10 l[5]!) (cI 32 l[6]!)) tInt .rvalue l[7]!

/-- `gcd(i, j)`, of designator type `gT` and pointer type `gP`. -/
abbrev gcdIJ (gT gP : QualType) (l : List SrcPos) : Expr :=
  gcdCall gT gP l[0]! l[1]! "i" "j" [l[2]!, l[3]!, l[4]!, l[5]!] l[6]!

/-- `lcm(l, i)`. -/
abbrev lcmLI (lT lP : QualType) (l : List SrcPos) : Expr :=
  callNE (.global "lcm" none) lT l[0]! lP l[1]! #[rdU "l" l[2]! l[3]!, rdU "i" l[4]! l[5]!] gFty false tULong .rvalue
    l[6]!

/-- The table's body: `print_ulong(gcd(i, j)); putchar(j == 12 ? '\n' : ' ');`. -/
abbrev cellS (puT puP pcT pcP gT gP : QualType) (lp lg lq ls : List SrcPos) : Stmt :=
  .block #[] #[.expr (puCall puT puP lp (gcdIJ gT gP lg)), .expr (pcCall pcT pcP lq (sepE ls))]

/-- `l = lcm(l, i);`. -/
abbrev lcmS (lT lP : QualType) (l lc : List SrcPos) : Stmt :=
  .expr (.mk (.assign (lvU "l" l[0]!) (lcmLI lT lP lc)) tULong .rvalue l[1]!)

/-- `sum += gcd(i, j);`. -/
abbrev sumS (gT gP : QualType) (l lg : List SrcPos) : Stmt :=
  .expr (.mk (.compoundAssign .add (.unsigned 64) (lvU "sum" l[0]!) (gcdIJ gT gP lg) tULong .usualArith .assign false)
    tULong .rvalue l[1]!)

/-- **`main`'s body**: the declarations of `i`, `j`, `l` (initialised by
`1` converted) and `sum` (by `0` converted), the three loops, the calls
after them, and the two `return 0`s. -/
theorem mainBody_body : ∃ (puT puP pcT pcP gT gP lT lP : QualType) (P : List (List SrcPos)),
    mainBody.body = .block #["i", "j", "l", "sum"] #[
      .init "i" #[], .init "j" #[],
      .init "l" #[.store #[] (.mk (.conv .assign (cI 1 P[0]![0]!) false false []) tULong .rvalue P[0]![1]!)],
      .init "sum" #[.store #[] (.mk (.conv .assign (cI 0 P[1]![0]!) false false []) tULong .rvalue P[1]![1]!)],
      loopS "i" 12 (.block #[] #[loopS "j" 12 (cellS puT puP pcT pcP gT gP P[4]! P[5]! P[6]! P[7]!) P[3]!]) P[2]!,
      loopS "i" 40 (lcmS lT lP P[9]! P[10]!) P[8]!,
      loopS "i" 3000 (loopS "j" 300 (sumS gT gP P[13]! P[14]!) P[12]!) P[11]!,
      .expr (puCall puT puP P[15]! (rdU "l" P[16]![0]! P[16]![1]!)),
      .expr (pcCall pcT pcP P[17]! (cI 10 P[18]![0]!)),
      .expr (puCall puT puP P[19]! (rdU "sum" P[20]![0]! P[20]![1]!)),
      .expr (pcCall pcT pcP P[21]! (cI 10 P[22]![0]!)),
      .ret (some (cI 0 P[23]![0]!)), .ret (some (cI 0 P[24]![0]!))] :=
  ⟨_, _, _, _, _, _, _, _,
    [[_, _], [_, _], [_, _, _, _, _, _, _, _, _, _, _], [_, _, _, _, _, _, _, _, _, _, _], [_, _, _],
      [_, _, _, _, _, _, _], [_, _, _], [_, _, _, _, _, _, _, _], [_, _, _, _, _, _, _, _, _, _, _], [_, _],
      [_, _, _, _, _, _, _], [_, _, _, _, _, _, _, _, _, _, _], [_, _, _, _, _, _, _, _, _, _, _], [_, _],
      [_, _, _, _, _, _, _], [_, _, _], [_, _], [_, _, _], [_], [_, _, _], [_, _], [_, _, _], [_], [_], [_]],
    rfl⟩

theorem mainBody_params : mainBody.params.toList = [] := by rfl

theorem mainBody_vol : hasVolParam mainBody = false := by rfl

end TrackerTheorems.Gcdkr
