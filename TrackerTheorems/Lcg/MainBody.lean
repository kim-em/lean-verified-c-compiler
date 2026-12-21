/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Lcg.PrintBody
import TrackerTheorems.Lcg.RandBody
import TrackerTheorems.Logic.CallEff

/-!
# The parts of `main`'s definition

The definition of `main` in the frozen AST (`program`),

    int main(void) {
      unsigned long sum = 0;
      int i;
      for (i = 0; i < 10; i++) {
        print_uint((unsigned long)rand_seeded(0, 0));
        putchar(i == 9 ? '\n' : ' ');
      }
      print_uint((unsigned long)rand_seeded(1, 7u));
      putchar('\n');
      for (i = 0; i < 100000; i++)
        sum += (unsigned long)rand_seeded(0, 0);
      print_uint(sum);
      putchar('\n');
      return 0;
    }

and its parts, named, with their shapes, proved by evaluation
(`mainBody_body`): the `0` passed as `rand_seeded`'s `unsigned`
parameter is an `int` converted as if by assignment (C17 6.5.2.2p7),
`7u` is already an `unsigned int`, and the compound assignment computes
in `unsigned long` (the usual arithmetic conversions of its operands,
C17 6.5.16.2p3, 6.3.1.8p1). The frontend gives a function's two
`return`s (the explicit one, then the implicit `return 0` of C17
5.1.2.2.3p1) as two statements.
-/

namespace TrackerTheorems.Lcg

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Logic

/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!

/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem mainDecl_body : mainDecl.body = some mainBody := by rfl

/-- The `int` constant `k`. -/
abbrev cI (k : Int) (l : SrcPos) : Expr := .mk (.intConst k) tInt .rvalue l
/-- `0`, converted to `unsigned int`. -/
abbrev cU0 (l₁ l₂ : SrcPos) : Expr := .mk (.conv .assign (cI 0 l₁) false false []) tUInt .rvalue l₂
/-- The `unsigned int` constant `k`. -/
abbrev cU (k : Int) (l : SrcPos) : Expr := .mk (.intConst k) tUInt .rvalue l
/-- The rvalue of `main`'s `i`. -/
abbrev lvI (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (.mk (.var (.local "i")) tInt .lvalue l₁) false false []) tInt .rvalue l₂
/-- `i = 0`. -/
abbrev asgI0 (l₁ l₂ l₃ : SrcPos) : Expr := .mk (.assign (.mk (.var (.local "i")) tInt .lvalue l₁) (cI 0 l₂)) tInt .rvalue l₃
/-- `i < n`. -/
abbrev condI (n : Int) (l₁ l₂ l₃ l₄ : SrcPos) : Expr :=
  .mk (.cmp .lt (.signed 32) (lvI l₁ l₂) (cI n l₃) false) tInt .rvalue l₄
/-- `i++`. -/
abbrev stepI (l₁ l₂ : SrcPos) : Expr :=
  .mk (.incDec false true (.mk (.var (.local "i")) tInt .lvalue l₁) (.signed 32) tInt false) tInt .rvalue l₂
/-- `(unsigned long)rand_seeded(e₁, e₂)`. -/
abbrev castR (es : Array Expr) (rT : QualType) (l₁ : SrcPos) (rP : QualType) (l₂ l₃ l₄ : SrcPos) : Expr :=
  castCE (.global "rand_seeded" none) rT l₁ rP l₂ es rFty false tInt .rvalue l₃ false tULong .rvalue l₄
/-- `print_uint(e)`. -/
abbrev puCall (puT : QualType) (l₁ : SrcPos) (puP : QualType) (l₂ : SrcPos) (e : Expr) (l₃ : SrcPos) : Expr :=
  call1E (.global "print_uint" none) puT l₁ puP l₂ e puFty false tVoid .rvalue l₃
/-- `putchar(e)`. -/
abbrev pcCall (pcT : QualType) (l₁ : SrcPos) (pcP : QualType) (l₂ : SrcPos) (e : Expr) (l₃ : SrcPos) : Expr :=
  call1E (.global "putchar" none) pcT l₁ pcP l₂ e pcFty false tInt .rvalue l₃
/-- `i == 9 ? '\n' : ' '`. -/
abbrev sepE (l₁ l₂ l₃ l₄ l₅ l₆ l₇ : SrcPos) : Expr :=
  .mk (.cond (.mk (.cmp .eq (.signed 32) (lvI l₁ l₂) (cI 9 l₃) false) tInt .rvalue l₄) (cI 10 l₅) (cI 32 l₆))
    tInt .rvalue l₇
/-- The lvalue `sum`. -/
abbrev lvSumL (l : SrcPos) : Expr := .mk (.var (.local "sum")) tULong .lvalue l
/-- The rvalue of `sum`. -/
abbrev lvSum (l₁ l₂ : SrcPos) : Expr := .mk (.conv .lvalue (lvSumL l₁) false false []) tULong .rvalue l₂
/-- `sum += e`. -/
abbrev sumAdd (l₁ : SrcPos) (e : Expr) (l₂ : SrcPos) : Expr :=
  .mk (.compoundAssign .add (.unsigned 64) (lvSumL l₁) e tULong .usualArith .assign false) tULong .rvalue l₂

/-- **`main`'s body**: the declarations of `sum` (initialised by `0`
converted) and `i`, the two loops, each in its own block, the calls
between and after them, and the two `return 0`s. -/
theorem mainBody_body : ∃ (rT rP puT puP pcT pcP : QualType) (P : List SrcPos),
    mainBody.body = .block #["sum", "i"] #[
      .init "sum" #[.store #[] (.mk (.conv .assign (cI 0 P[0]!) false false []) tULong .rvalue P[1]!)],
      .init "i" #[],
      .block #[] #[.expr (asgI0 P[2]! P[3]! P[4]!),
        .for (some (condI 10 P[5]! P[6]! P[7]! P[8]!)) (some (stepI P[9]! P[10]!))
          (.block #[] #[
            .expr (puCall puT P[11]! puP P[12]! (castR #[cI 0 P[13]!, cU0 P[14]! P[15]!] rT P[16]! rP P[17]! P[18]! P[19]!)
              P[20]!),
            .expr (pcCall pcT P[21]! pcP P[22]! (sepE P[23]! P[24]! P[25]! P[26]! P[27]! P[28]! P[29]!) P[30]!)])
          .expr],
      .expr (puCall puT P[31]! puP P[32]! (castR #[cI 1 P[33]!, cU 7 P[34]!] rT P[35]! rP P[36]! P[37]! P[38]!) P[39]!),
      .expr (pcCall pcT P[40]! pcP P[41]! (cI 10 P[42]!) P[43]!),
      .block #[] #[.expr (asgI0 P[44]! P[45]! P[46]!),
        .for (some (condI 100000 P[47]! P[48]! P[49]! P[50]!)) (some (stepI P[51]! P[52]!))
          (.expr (sumAdd P[53]! (castR #[cI 0 P[54]!, cU0 P[55]! P[56]!] rT P[57]! rP P[58]! P[59]! P[60]!) P[61]!))
          .expr],
      .expr (puCall puT P[62]! puP P[63]! (lvSum P[64]! P[65]!) P[66]!),
      .expr (pcCall pcT P[67]! pcP P[68]! (cI 10 P[69]!) P[70]!),
      .ret (some (cI 0 P[71]!)), .ret (some (cI 0 P[72]!))] :=
  ⟨_, _, _, _, _, _, [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _,
    _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _],
    rfl⟩

end TrackerTheorems.Lcg
