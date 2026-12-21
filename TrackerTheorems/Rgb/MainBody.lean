/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.PrintSpec
import TrackerTheorems.Logic.CallN

/-!
# The parts of `main`'s definition

The definition of `main` in the frozen AST (`program`), and its parts,
named, with their shapes, proved by evaluation:

    int main(void) {
      unsigned a, sum = 0;
      for (a = 0; a <= 255; a += 51) {
        print_rgb(blend(255, 128, 0, 0, 64, 255, a));
        putchar(a == 255 ? '\n' : ' ');
      }
      for (a = 0; a < 256; a++)
        sum = sum * 33u + blend(a, 255u - a, a / 2u, 17, 34, 51, a);
      print_rgb(sum & 0xffffffu);
      putchar('\n');
      return 0;
    }

(the body's block ends with the `return 0;` the frontend adds after the
last statement of `main`, C17 5.1.2.2.3p1, unreached).
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!

/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem find_main : program.functions.toList.find? (·.symbol == "main") = some mainDecl := by rfl

theorem mainDecl_body : mainDecl.body = some mainBody := by rfl

/-! ### The expressions -/

/-- The `unsigned` variable `x`, an lvalue. -/
abbrev lvU (x : String) (l : SrcPos) : Expr := .mk (.var (.local x)) tU .lvalue l

/-- The `int` constant `v` converted (`k`) to `unsigned`. -/
abbrev cvI (k : ConvKind) (v : Int) (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv k (.mk (.intConst v) tI .rvalue l₁) false false []) tU .rvalue l₂

/-- `a = 0`. -/
abbrev zeroA (l : List SrcPos) : Stmt :=
  .expr (.mk (.assign (lvU "a" l[0]!) (cvI .assign 0 l[1]! l[2]!)) tU .rvalue l[3]!)

/-- The arguments of the first loop's call of `blend`,
`255, 128, 0, 0, 64, 255, a`. -/
abbrev blend1Args (l : List SrcPos) : Array Expr :=
  #[cvI .assign 255 l[0]! l[1]!, cvI .assign 128 l[2]! l[3]!, cvI .assign 0 l[4]! l[5]!, cvI .assign 0 l[6]! l[7]!,
    cvI .assign 64 l[8]! l[9]!, cvI .assign 255 l[10]! l[11]!, rdU "a" l[12]! l[13]!]

/-- The first loop's call of `blend`. -/
abbrev blend1 (bT bP : QualType) (l : List SrcPos) : Expr :=
  callNE (.global "blend" none) bT l[14]! bP l[15]! (blend1Args l) blendFty false tU .rvalue l[16]!

/-- `print_rgb(blend(255, 128, 0, 0, 64, 255, a));`. -/
abbrev pr1S (pT' pP bT bP : QualType) (l lb : List SrcPos) : Stmt :=
  .expr (call1E (.global "print_rgb" none) pT' l[0]! pP l[1]! (blend1 bT bP lb) prFty false tVoid .rvalue l[2]!)

/-- `a == 255 ? '\n' : ' '`. -/
abbrev sepE (l : List SrcPos) : Expr :=
  .mk (.cond (.mk (.cmp .eq (.unsigned 32) (rdU "a" l[0]! l[1]!) (cvI .usualArith 255 l[2]! l[3]!) false) tI .rvalue l[4]!)
    (.mk (.intConst 10) tI .rvalue l[5]!) (.mk (.intConst 32) tI .rvalue l[6]!)) tI .rvalue l[7]!

/-- `putchar(a == 255 ? '\n' : ' ');`. -/
abbrev pc1S (cT cP : QualType) (l lc : List SrcPos) : Stmt :=
  .expr (call1E (.global "putchar" none) cT l[0]! cP l[1]! (sepE lc) pcFty false tI .rvalue l[2]!)

/-- `a <= 255`. -/
abbrev cond1 (l : List SrcPos) : Expr :=
  .mk (.cmp .le (.unsigned 32) (rdU "a" l[0]! l[1]!) (cvI .usualArith 255 l[2]! l[3]!) false) tI .rvalue l[4]!

/-- `a += 51`. -/
abbrev step1 (l : List SrcPos) : Expr :=
  .mk (.compoundAssign .add (.unsigned 32) (lvU "a" l[0]!) (cvI .usualArith 51 l[1]! l[2]!) tU .usualArith .assign false)
    tU .rvalue l[3]!

/-- The first loop. -/
abbrev for1 (pT' pP bT bP cT cP : QualType) (l₁ l₂ lp lb lq lc : List SrcPos) : Stmt :=
  .for (some (cond1 l₁)) (some (step1 l₂)) (.block #[] #[pr1S pT' pP bT bP lp lb, pc1S cT cP lq lc]) .expr

/-- `a < 256`. -/
abbrev cond2 (l : List SrcPos) : Expr :=
  .mk (.cmp .lt (.unsigned 32) (rdU "a" l[0]! l[1]!) (cvI .usualArith 256 l[2]! l[3]!) false) tI .rvalue l[4]!

/-- `a++`. -/
abbrev step2 (l : List SrcPos) : Expr :=
  .mk (.incDec false true (lvU "a" l[0]!) (.unsigned 32) tU false) tU .rvalue l[1]!

/-- The arguments of the second loop's call of `blend`,
`a, 255u - a, a / 2u, 17, 34, 51, a`. -/
abbrev blend2Args (l : List SrcPos) : Array Expr :=
  #[rdU "a" l[0]! l[1]!, opU .sub (constU 255 l[2]!) (rdU "a" l[3]! l[4]!) l[5]!,
    opU .div (rdU "a" l[6]! l[7]!) (constU 2 l[8]!) l[9]!, cvI .assign 17 l[10]! l[11]!, cvI .assign 34 l[12]! l[13]!,
    cvI .assign 51 l[14]! l[15]!, rdU "a" l[16]! l[17]!]

/-- The second loop's call of `blend`. -/
abbrev blend2 (bT bP : QualType) (l : List SrcPos) : Expr :=
  callNE (.global "blend" none) bT l[18]! bP l[19]! (blend2Args l) blendFty false tU .rvalue l[20]!

/-- `sum * 33u`. -/
abbrev sum33 (l : List SrcPos) : Expr := opU .mul (rdU "sum" l[0]! l[1]!) (constU 33 l[2]!) l[3]!

/-- `sum = sum * 33u + blend(a, 255u - a, a / 2u, 17, 34, 51, a);`. -/
abbrev sumS (bT bP : QualType) (l lm lb : List SrcPos) : Stmt :=
  .expr (.mk (.assign (lvU "sum" l[0]!) (opU .add (sum33 lm) (blend2 bT bP lb) l[1]!)) tU .rvalue l[2]!)

/-- The second loop. -/
abbrev for2 (bT bP : QualType) (l₁ l₂ ls lm lb : List SrcPos) : Stmt :=
  .for (some (cond2 l₁)) (some (step2 l₂)) (sumS bT bP ls lm lb) .expr

/-- `sum & 0xffffffu`. -/
abbrev lowE (l : List SrcPos) : Expr := opU .bitAnd (rdU "sum" l[0]! l[1]!) (constU 16777215 l[2]!) l[3]!

/-- `print_rgb(sum & 0xffffffu);`. -/
abbrev prFS (pT' pP : QualType) (l ll : List SrcPos) : Stmt :=
  .expr (call1E (.global "print_rgb" none) pT' l[0]! pP l[1]! (lowE ll) prFty false tVoid .rvalue l[2]!)

/-- `putchar('\n');`. -/
abbrev pcFS (cT cP : QualType) (l : List SrcPos) : Stmt :=
  .expr (call1E (.global "putchar" none) cT l[0]! cP l[1]! (.mk (.intConst 10) tI .rvalue l[2]!) pcFty false tI .rvalue
    l[3]!)

/-- `return 0;`. -/
abbrev ret0 (l : SrcPos) : Stmt := .ret (some (.mk (.intConst 0) tI .rvalue l))

/-- **`main`'s body** (module documentation). -/
theorem mainBody_body : ∃ (pT' pP bT bP cT cP : QualType) (lz l₁ l₂ lp lb lq lc lz' m₁ m₂ ls lm lb' lf ll lg li : List SrcPos)
    (r₁ r₂ : SrcPos),
    mainBody.body = .block #["a", "sum"]
      #[.init "a" #[], .init "sum" #[.store #[] (cvI .assign 0 li[0]! li[1]!)],
        .block #[] #[zeroA lz, for1 pT' pP bT bP cT cP l₁ l₂ lp lb lq lc],
        .block #[] #[zeroA lz', for2 bT bP m₁ m₂ ls lm lb'],
        prFS pT' pP lf ll, pcFS cT cP lg, ret0 r₁, ret0 r₂] :=
  ⟨_, _, _, _, _, _, [_, _, _, _], [_, _, _, _, _], [_, _, _, _], [_, _, _],
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], [_, _, _], [_, _, _, _, _, _, _, _],
    [_, _, _, _], [_, _, _, _, _], [_, _], [_, _, _], [_, _, _, _],
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], [_, _, _], [_, _, _, _], [_, _, _, _], [_, _],
    _, _, rfl⟩

theorem mainBody_params : mainBody.params.toList = [] := by rfl

theorem mainBody_vol : hasVolParam mainBody = false := by rfl

end TrackerTheorems.Rgb
