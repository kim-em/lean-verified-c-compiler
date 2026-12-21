/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Roman.RomanBody
import TrackerTheorems.Logic.CallN

/-!
# The parts of `main`'s definition

The definition of `main` in the frozen AST (`program`),

    int main(void) {
      char buf[16];
      unsigned long sum = 0;
      int n, i, len, shown;
      for (n = 1; n < 4000; n++) {
        len = roman(n, buf);
        shown = n <= 50 || n % 500 == 0 || n == 3999;
        for (i = 0; i < len; i++) {
          sum = (sum * 31u + (unsigned char)buf[i]) & 0xffffffffUL;
          if (shown)
            putchar(buf[i]);
        }
        if (shown)
          putchar('\n');
      }
      print_ulong(sum);
      putchar('\n');
      return 0;
    }

and its parts, named, with their shapes, proved by evaluation
(`mainBody_body`). `buf` decays to a pointer to its first element
(C17 6.3.2.1p3); `31u` is converted to `unsigned long` and
`(unsigned char)buf[i]` promoted to `int`, then converted to `unsigned
long`, by the usual arithmetic conversions (6.3.1.1p2, 6.3.1.8p1);
`buf[i]`, a `char`, is converted to `int` as `putchar`'s argument
(6.5.2.2p7). The frontend ends the body with a second `return 0;`
(5.1.2.2.3: reaching the `}` of `main` returns 0).
-/

namespace TrackerTheorems.Roman

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `unsigned char`. -/
abbrev tUChar : QualType := .mk (.int .uchar) {} none

/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!

/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem find_main : program.functions.toList.find? (·.symbol == "main") = some mainDecl := by rfl
theorem mainDecl_body : mainDecl.body = some mainBody := by rfl
theorem mainBody_params : mainBody.params.toList = [] := by rfl
theorem mainBody_vol : hasVolParam mainBody = false := by rfl

/-- `x = v;`, `x` an `int` local and `v` an `int` constant. -/
abbrev setK (x : String) (v : Int) (l : List SrcPos) : Stmt :=
  .expr (.mk (.assign (lvL x l[0]!) (cK v l[1]!)) tInt .rvalue l[2]!)

/-- `x++`, `x` an `int` local. -/
abbrev incL (x : String) (l : List SrcPos) : Expr :=
  .mk (.incDec false true (lvL x l[0]!) (.signed 32) tInt false) tInt .rvalue l[1]!

/-- `buf`, decayed. -/
abbrev bufArg (l : List SrcPos) : Expr :=
  .mk (.conv .arrayDecay (.mk (.var (.local "buf")) tBuf .lvalue l[0]!) false false []) tPC .rvalue l[1]!

/-- `roman(n, buf)`. -/
abbrev callRm (rT rP : QualType) (l : List SrcPos) : Expr :=
  callNE (.global "roman" none) rT l[0]! rP l[1]! #[rdL "n" l[2]! l[3]!, bufArg [l[4]!, l[5]!]] rmFty false tInt
    .rvalue l[6]!

/-- `n <= 50 || n % 500 == 0 || n == 3999`. -/
abbrev shownE (l : List SrcPos) : Expr :=
  .mk (.logOr (.mk (.logOr (cmpK .le (rdL "n" l[0]! l[1]!) 50 [l[2]!, l[3]!])
      (cmpK .eq (.mk (.arith .rem (.signed 32) (rdL "n" l[4]! l[5]!) (cK 500 l[6]!) false) tInt .rvalue l[7]!) 0
        [l[8]!, l[9]!])) tInt .rvalue l[10]!)
    (cmpK .eq (rdL "n" l[11]! l[12]!) 3999 [l[13]!, l[14]!])) tInt .rvalue l[15]!

/-- `buf[i]`, read: `*(buf + i)`, a `char`. -/
abbrev bufAt (l : List SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (bufArg [l[0]!, l[1]!]) (rdL "i" l[2]! l[3]!) 1 false) tPC .rvalue l[4]!)
    true) tChar .lvalue l[5]!) false false []) tChar .rvalue l[6]!

/-- The rvalue of `sum`. -/
abbrev rdSum (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "sum")) tULong .lvalue l₁) false false []) tULong .rvalue l₂

/-- `(sum * 31u + (unsigned char)buf[i]) & 0xffffffffUL`. -/
abbrev sumE (l lb : List SrcPos) : Expr :=
  .mk (.arith .bitAnd (.unsigned 64)
    (.mk (.arith .add (.unsigned 64)
      (.mk (.arith .mul (.unsigned 64) (rdSum l[0]! l[1]!)
        (.mk (.conv .usualArith (.mk (.intConst 31) tUInt .rvalue l[2]!) false false []) tULong .rvalue l[3]!) false)
        tULong .rvalue l[4]!)
      (.mk (.conv .usualArith (.mk (.conv .intPromotion (.mk (.conv .cast (bufAt lb) true false []) tUChar .rvalue l[5]!)
        false false []) tInt .rvalue l[6]!) false false []) tULong .rvalue l[7]!) false) tULong .rvalue l[8]!)
    (.mk (.intConst 4294967295) tULong .rvalue l[9]!) false) tULong .rvalue l[10]!

/-- The inner loop's body: `sum = …; if (shown) putchar(buf[i]);`. -/
abbrev innerS (ls lb : List SrcPos) (a c : SrcPos) (ld : List SrcPos) (gT gP : QualType) (lp lpb : List SrcPos) : Stmt :=
  .block #[] #[.expr (.mk (.assign (.mk (.var (.local "sum")) tULong .lvalue a) (sumE ls lb)) tULong .rvalue c),
    .ite (rdL "shown" ld[0]! ld[1]!)
      (.expr (call1E (.global "putchar" none) gT lp[0]! gP lp[1]!
        (.mk (.conv .assign (bufAt lpb) false false []) tInt .rvalue lp[2]!) pcFty false tInt .rvalue lp[3]!)) .null]

/-- The outer loop's body. -/
abbrev outerS (rT rP : QualType) (lr : List SrcPos) (a₁ c₁ : SrcPos) (lsh : List SrcPos) (a₂ c₂ : SrcPos)
    (lz lc li ls lb : List SrcPos) (a c : SrcPos) (ld : List SrcPos) (gT gP : QualType) (lp lpb : List SrcPos)
    (ln : List SrcPos) (nT nP : QualType) (lnc : List SrcPos) : Stmt :=
  .block #[] #[.expr (.mk (.assign (lvL "len" a₁) (callRm rT rP lr)) tInt .rvalue c₁),
    .expr (.mk (.assign (lvL "shown" a₂) (shownE lsh)) tInt .rvalue c₂),
    .block #[] #[setK "i" 0 lz,
      .for (some (.mk (.cmp .lt (.signed 32) (rdL "i" lc[0]! lc[1]!) (rdL "len" lc[2]! lc[3]!) false) tInt .rvalue lc[4]!))
        (some (incL "i" li)) (innerS ls lb a c ld gT gP lp lpb) .expr],
    .ite (rdL "shown" ln[0]! ln[1]!)
      (.expr (call1E (.global "putchar" none) nT lnc[0]! nP lnc[1]! (cK 10 lnc[2]!) pcFty false tInt .rvalue lnc[3]!))
      .null]

/-- **`main`'s body**: a block declaring `buf`, `sum`, `n`, `i`, `len`
and `shown`, `sum`'s initialisation, the outer loop (its first clause
before it, in a block), `print_ulong(sum)`, `putchar('\n')`, and
`return 0;` twice. -/
theorem mainBody_body : ∃ (s₀ s₁ : SrcPos) (lz₀ lc₀ li₀ : List SrcPos) (rT rP : QualType) (lr : List SrcPos)
    (a₁ c₁ : SrcPos) (lsh : List SrcPos) (a₂ c₂ : SrcPos) (lz lc li ls lb : List SrcPos) (a c : SrcPos)
    (ld : List SrcPos) (gT gP : QualType) (lp lpb ln : List SrcPos) (nT nP : QualType) (lnc : List SrcPos)
    (pT pP : QualType) (lq : List SrcPos) (mT mP : QualType) (lm : List SrcPos) (r₁ r₂ : SrcPos),
    mainBody.body = .block #["buf", "sum", "n", "i", "len", "shown"] #[.init "buf" #[],
      .init "sum" #[.store #[] (.mk (.conv .assign (cK 0 s₀) false false []) tULong .rvalue s₁)],
      .init "n" #[], .init "i" #[], .init "len" #[], .init "shown" #[],
      .block #[] #[setK "n" 1 lz₀,
        .for (some (cmpK .lt (rdL "n" lc₀[0]! lc₀[1]!) 4000 [lc₀[2]!, lc₀[3]!])) (some (incL "n" li₀))
          (outerS rT rP lr a₁ c₁ lsh a₂ c₂ lz lc li ls lb a c ld gT gP lp lpb ln nT nP lnc) .expr],
      .expr (call1E (.global "print_ulong" none) pT lq[0]! pP lq[1]! (rdSum lq[2]! lq[3]!) puFty false tVoid .rvalue
        lq[4]!),
      .expr (call1E (.global "putchar" none) mT lm[0]! mP lm[1]! (cK 10 lm[2]!) pcFty false tInt .rvalue lm[3]!),
      .ret (some (cK 0 r₁)), .ret (some (cK 0 r₂))] :=
  ⟨_, _, [_, _, _], [_, _, _, _], [_, _], _, _, [_, _, _, _, _, _, _], _, _,
    [_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _], _, _, [_, _, _], [_, _, _, _, _], [_, _],
    [_, _, _, _, _, _, _, _, _, _, _], [_, _, _, _, _, _, _], _, _, [_, _], _, _, [_, _, _, _], [_, _, _, _, _, _, _],
    [_, _], _, _, [_, _, _, _], _, _, [_, _, _, _, _], _, _, [_, _, _, _], _, _, rfl⟩

end TrackerTheorems.Roman
