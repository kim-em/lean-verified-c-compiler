/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Rgb.PrintSpec

/-!
# The parts of `print_rgb`'s definition

The body of `print_rgb` in the frozen AST (`program`), and its parts,
named, with their shapes, proved by evaluation: the declaration of `i`,
the call `putchar('#')`, then the loop

    for (i = 20; i >= 0; i -= 4)
      putchar(hex[(v >> i) & 15u]);

whose first clause is a statement before it (`prBody_body`), and whose
argument is the read of `hex`'s element `(v >> i) & 15u` (`digitR`).
-/

namespace TrackerTheorems.Rgb

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `const char`. -/
abbrev tCC : QualType := .mk (.int .char) { const := true } none
/-- `char`. -/
abbrev tC : QualType := .mk (.int .char) {} none
/-- `const char[17]`, `hex`'s type. -/
abbrev tHex : QualType := .mk (.array tCC (.fixed 17)) {} none
/-- `const char *`. -/
abbrev tPCC : QualType := .mk (.pointer tCC) {} none

/-- The rvalue of `print_rgb`'s `i`. -/
abbrev rdI (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "i")) tI .lvalue l₁) false false []) tI .rvalue l₂

/-- `i >= 0`. -/
abbrev condR (l : List SrcPos) : Expr :=
  .mk (.cmp .ge (.signed 32) (rdI l[0]! l[1]!) (.mk (.intConst 0) tI .rvalue l[2]!) false) tI .rvalue l[3]!

/-- `i -= 4`. -/
abbrev stepR (l : List SrcPos) : Expr :=
  .mk (.compoundAssign .sub (.signed 32) (.mk (.var (.local "i")) tI .lvalue l[0]!) (.mk (.intConst 4) tI .rvalue l[1]!)
    tI .usualArith .assign false) tI .rvalue l[2]!

/-- `(v >> i) & 15u`. -/
abbrev idxR (l : List SrcPos) : Expr :=
  opU .bitAnd (opU .shr (rdU "v" l[0]! l[1]!) (rdI l[2]! l[3]!) l[4]!) (constU 15 l[5]!) l[6]!

/-- `hex`, decayed to a pointer to its first element. -/
abbrev hexDecay (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .arrayDecay (.mk (.var (.global "hex" none)) tHex .lvalue l₁) false false []) tPCC .rvalue l₂

/-- `hex[(v >> i) & 15u]`, converted to `int`: the argument of the
loop's call of `putchar`. -/
abbrev digitR (l : List SrcPos) : Expr :=
  .mk (.conv .assign
    (.mk (.conv .lvalue (.mk (.deref (.mk (.ptrAdd (hexDecay l[0]! l[1]!) (idxR (l.drop 6)) 1 false) tPCC .rvalue l[2]!)
      true) tCC .lvalue l[3]!) false false []) tC .rvalue l[4]!) false false []) tI .rvalue l[5]!

/-- The loop. -/
abbrev loopR (gnT gT : QualType) (lc ls ld : List SrcPos) (d e f : SrcPos) : Stmt :=
  .for (some (condR lc)) (some (stepR ls))
    (.expr (call1E (.global "putchar" none) gnT d gT e (digitR ld) pcFty false tI .rvalue f)) .expr

/-- **`print_rgb`'s body**: a block declaring `i`, then `putchar('#')`,
then the loop, its first clause `i = 20` a statement before it. -/
theorem prBody_body : ∃ (fnT pT gnT gT : QualType) (lc ls ld : List SrcPos) (a b c d e f p q r w : SrcPos),
    prBody.body = .block #["i"] #[.init "i" #[],
      .expr (call1E (.global "putchar" none) fnT a pT b (.mk (.intConst 35) tI .rvalue c) pcFty false tI .rvalue p),
      .block #[] #[.expr (.mk (.assign (.mk (.var (.local "i")) tI .lvalue q) (.mk (.intConst 20) tI .rvalue r)) tI
          .rvalue w),
        loopR gnT gT lc ls ld d e f]] :=
  ⟨_, _, _, _, [_, _, _, _], [_, _, _], [_, _, _, _, _, _, _, _, _, _, _, _, _], _, _, _, _, _, _, _, _, _, _, rfl⟩

end TrackerTheorems.Rgb
