/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Ptrdiff.FindSpec
import TrackerTheorems.Ptrdiff.PrintBody
import TrackerTheorems.Logic.CallN

/-!
# The parts of `main`'s definition

The definition of `main` in the frozen AST (`program`), and its parts,
named, with their shapes, proved by evaluation:

    int main(void) {
      int *end = table + 12;
      int v;
      for (v = 0; v < 10; v++) {
        long at = find(table, end, v) - table;
        putchar('0' + v);
        putchar(' ');
        print_long(at == 12 ? -1 : at);
        putchar('\n');
      }
      return 0;
    }

(the body's block ends with the `return 0;` the frontend adds after the
last statement of `main`, C17 5.1.2.2.3p1, unreached).
-/

namespace TrackerTheorems.Ptrdiff

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!

/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem find_main : program.functions.toList.find? (·.symbol == "main") = some mainDecl := by rfl

theorem mainDecl_body : mainDecl.body = some mainBody := by rfl

/-! ### The expressions -/

/-- `int[12]`, `table`'s type. -/
abbrev tArr : QualType := .mk (.array tI (.fixed 12)) {} none

/-- `table`, decayed to a pointer to its first element. -/
abbrev tableE (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .arrayDecay (.mk (.var (.global "table" none)) tArr .lvalue l₁) false false []) tP .rvalue l₂

/-- `table + 12`. -/
abbrev endE (l : List SrcPos) : Expr :=
  .mk (.ptrAdd (tableE l[0]! l[1]!) (.mk (.intConst 12) tI .rvalue l[2]!) 4 false) tP .rvalue l[3]!

/-- The `int` variable `x`, an lvalue. -/
abbrev lvI (x : String) (l : SrcPos) : Expr := .mk (.var (.local x)) tI .lvalue l

/-- The rvalue of the `long` variable `at`. -/
abbrev rdAt (l₁ l₂ : SrcPos) : Expr :=
  .mk (.conv .lvalue (.mk (.var (.local "at")) tL .lvalue l₁) false false []) tL .rvalue l₂

/-- `v = 0;`. -/
abbrev zeroV (l : List SrcPos) : Stmt :=
  .expr (.mk (.assign (lvI "v" l[0]!) (.mk (.intConst 0) tI .rvalue l[1]!)) tI .rvalue l[2]!)

/-- `v < 10`. -/
abbrev condM (l : List SrcPos) : Expr :=
  .mk (.cmp .lt (.signed 32) (rdV l[0]! l[1]!) (.mk (.intConst 10) tI .rvalue l[2]!) false) tI .rvalue l[3]!

/-- `v++`. -/
abbrev stepM (l : List SrcPos) : Expr :=
  .mk (.incDec false true (lvI "v" l[0]!) (.signed 32) tI false) tI .rvalue l[1]!

/-- The arguments of the call of `find`, `table, end, v`. -/
abbrev findArgs (l : List SrcPos) : Array Expr := #[tableE l[0]! l[1]!, rdP "end" l[2]! l[3]!, rdV l[4]! l[5]!]

/-- `find(table, end, v)`. -/
abbrev findE (fT fP : QualType) (l : List SrcPos) : Expr :=
  callNE (.global "find" none) fT l[6]! fP l[7]! (findArgs l) fdFty false tP .rvalue l[8]!

/-- `find(table, end, v) - table`. -/
abbrev atE (fT fP : QualType) (l lf : List SrcPos) : Expr :=
  .mk (.ptrDiff (findE fT fP lf) (tableE l[0]! l[1]!) 4) tL .rvalue l[2]!

/-- `long at = find(table, end, v) - table;`. -/
abbrev initAt (fT fP : QualType) (l lf : List SrcPos) : Stmt := .init "at" #[.store #[] (atE fT fP l lf)]

/-- `putchar(e);`. -/
abbrev pcS (cT cP : QualType) (e : Expr) (l : List SrcPos) : Stmt :=
  .expr (call1E (.global "putchar" none) cT l[0]! cP l[1]! e pcFty false tI .rvalue l[2]!)

/-- `'0' + v`. -/
abbrev digitV (l : List SrcPos) : Expr :=
  .mk (.arith .add (.signed 32) (.mk (.intConst 48) tI .rvalue l[0]!) (rdV l[1]! l[2]!) false) tI .rvalue l[3]!

/-- `at == 12 ? -1 : at`. -/
abbrev shownE (l : List SrcPos) : Expr :=
  .mk (.cond (.mk (.cmp .eq (.signed 64) (rdAt l[0]! l[1]!) (cL 12 l[2]! l[3]!) false) tI .rvalue l[4]!)
    (.mk (.conv .usualArith (.mk (.unary .neg (.signed 32) (.mk (.intConst 1) tI .rvalue l[5]!)) tI .rvalue l[6]!)
      false false []) tL .rvalue l[7]!)
    (rdAt l[8]! l[9]!)) tL .rvalue l[10]!

/-- `print_long(at == 12 ? -1 : at);`. -/
abbrev plS (pT pP : QualType) (l ls : List SrcPos) : Stmt :=
  .expr (call1E (.global "print_long" none) pT l[0]! pP l[1]! (shownE ls) plFty false tVoid .rvalue l[2]!)

/-- The loop's body, a block declaring `at`. -/
abbrev loopBody (fT fP cT cP pT pP : QualType) (la lf ld ld' lsp lnl lp ls : List SrcPos) : Stmt :=
  .block #["at"] #[initAt fT fP la lf, pcS cT cP (digitV ld') ld,
    pcS cT cP (.mk (.intConst 32) tI .rvalue lsp[3]!) lsp, plS pT pP lp ls,
    pcS cT cP (.mk (.intConst 10) tI .rvalue lnl[3]!) lnl]

/-- The loop. -/
abbrev forM (fT fP cT cP pT pP : QualType) (lc lst la lf ld ld' lsp lnl lp ls : List SrcPos) : Stmt :=
  .for (some (condM lc)) (some (stepM lst)) (loopBody fT fP cT cP pT pP la lf ld ld' lsp lnl lp ls) .expr

/-- `return 0;`. -/
abbrev ret0 (l : SrcPos) : Stmt := .ret (some (.mk (.intConst 0) tI .rvalue l))

/-- **`main`'s body** (module documentation). -/
theorem mainBody_body : ∃ (fT fP cT cP pT pP : QualType)
    (le lz lc lst la lf ld ld' lsp lnl lp ls : List SrcPos) (r₁ r₂ : SrcPos),
    mainBody.body = .block #["end", "v"]
      #[.init "end" #[.store #[] (endE le)], .init "v" #[],
        .block #[] #[zeroV lz, forM fT fP cT cP pT pP lc lst la lf ld ld' lsp lnl lp ls],
        ret0 r₁, ret0 r₂] :=
  ⟨_, _, _, _, _, _, [_, _, _, _], [_, _, _], [_, _, _, _], [_, _], [_, _, _], [_, _, _, _, _, _, _, _, _],
    [_, _, _], [_, _, _, _], [_, _, _, _], [_, _, _, _], [_, _, _], [_, _, _, _, _, _, _, _, _, _, _], _, _, rfl⟩

theorem mainBody_params : mainBody.params.toList = [] := by rfl

theorem mainBody_vol : hasVolParam mainBody = false := by rfl

end TrackerTheorems.Ptrdiff
