/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Endian.Start
import TrackerTheorems.Logic.CallN
import TrackerTheorems.Logic.CastCall

/-!
# The parts of the definitions

The definitions of `sum_bytes` and `main` in the frozen AST (`program`),
their bodies written out in full as the frontend gives them (proved by
evaluation), source positions abbreviated by `ps`:

    static unsigned sum_bytes(const unsigned char *p, int k) {
      unsigned s = 0;
      while (k-- > 0)
        s = s * 31u + p[k];
      return s;
    }

    int main(void) {
      union word w = { 0 };
      unsigned total = 0;
      int i, k;
      w.n = 0x0102030405060708UL;
      for (k = 0; k < 8; k++) {
        putchar(hex[w.b[k] >> 4]);
        putchar(hex[w.b[k] & 15]);
      }
      putchar('\n');
      for (i = 0; i < 1000; i++) {
        w.n = (unsigned long)i * 0x9e3779b97f4a7c15UL;
        total += sum_bytes(w.b, 8);
      }
      for (k = 28; k >= 0; k -= 4)
        putchar(hex[(total >> k) & 15u]);
      putchar('\n');
      return 0;
    }
-/

namespace TrackerTheorems.Endian

open VerifiedCC VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- A source position in `endian.c`. -/
abbrev ps (l c o : Nat) : SrcPos := { file := "scripts/tracker/classics/endian.c", line := l, col := c, offset := o }

/-- `sum_bytes`'s declaration. -/
def sbDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "sum_bytes")).get!
/-- `sum_bytes`'s body. -/
def sbBody : FunctionBody := sbDecl.body.get!
/-- `main`'s declaration. -/
def mainDecl : FunctionDecl := (program.functions.toList.find? (·.symbol == "main")).get!
/-- `main`'s body. -/
def mainBody : FunctionBody := mainDecl.body.get!

theorem find_main : program.functions.toList.find? (·.symbol == "main") = some mainDecl := by rfl
theorem mainDecl_body : mainDecl.body = some mainBody := by rfl
theorem mainBody_params : mainBody.params.toList = [] := by rfl
theorem mainBody_vol : hasVolParam mainBody = false := by rfl

/-- `unsigned`. -/
abbrev tU : QualType := .mk (.int .uint) {} none
/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `unsigned long`. -/
abbrev tUL : QualType := .mk (.int .ulong) {} none
/-- `const unsigned char`. -/
abbrev tcUC : QualType := .mk (.int .uchar) { const := true } none
/-- `const unsigned char *`. -/
abbrev tPcUC : QualType := .mk (.pointer tcUC) {} none
/-- `sum_bytes`'s type, `unsigned (const unsigned char *, int)`. -/
abbrev sbFty : FunType := .mk tU [tPcUC, tI] false true

theorem sbDecl_type : sbDecl.type = sbFty := by rfl
theorem sbDecl_variadic : sbDecl.type.variadic = false := by rfl
theorem sbBody_hasVolParam : hasVolParam sbBody = false := by rfl

theorem sbDecl_noreturn (L : Linked) : ¬ L.NoreturnFn sbDecl := by
  intro h
  rcases h with h | ⟨h, -⟩ <;>
    simp [show sbDecl.noreturn = false by rfl, show sbDecl.linkage = .internal by rfl] at h

theorem sbBody_params : ∃ p₁ p₂, sbBody.params.toList = [p₁, p₂] ∧ PtrParam Target.x86_64_linux p₁ ∧
    IntParam Target.x86_64_linux p₂ 4 true :=
  ⟨_, _, rfl, PtrParam.x86 rfl rfl (by intro _ _ _ h; cases h) rfl, IntParam.x86 rfl rfl rfl (by simp [x86Ints])⟩

theorem sbBody_names : sbBody.params.toList.map (·.var.name) = ["p", "k"] := by rfl

theorem sbBody_incoming : sbBody.params.toList.map (·.incoming.ty.nonAtomic) = [tPcUC.ty, .int .int] := by rfl

/-- `unsigned s = 0;` -/
abbrev sbInitS : Stmt :=
  Stmt.init "s" #[InitStep.store #[] (Expr.mk (ExprNode.conv (ConvKind.assign) (Expr.mk (ExprNode.intConst 0)
  (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 22 16 131)) false false []) (QualType.mk
  (CType.int (IntKind.uint)) {} none) (ValueCat.rvalue) (ps 22 16 131))]

/-- `while (k-- > 0) s = s * 31u + p[k];` -/
abbrev sbWhile : Stmt :=
  Stmt.while (Expr.mk (ExprNode.cmp (CmpOp.gt) (CmpKind.signed 32) (Expr.mk (ExprNode.incDec false false (Expr.mk
  (ExprNode.var (VarRef.local "k")) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.lvalue) (ps 23 10
  143)) (ArithKind.signed 32) (QualType.mk (CType.int (IntKind.int)) {} none) false) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.rvalue) (ps 23 11 144)) (Expr.mk (ExprNode.intConst 0) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.rvalue) (ps 23 16 149)) false) (QualType.mk (CType.int (IntKind.int)) {} none)
  (ValueCat.rvalue) (ps 23 14 147)) (Stmt.expr (Expr.mk (ExprNode.assign (Expr.mk (ExprNode.var (VarRef.local
  "s")) (QualType.mk (CType.int (IntKind.uint)) {} none) (ValueCat.lvalue) (ps 24 5 156)) (Expr.mk (ExprNode.arith
  (ArithOp.add) (ArithKind.unsigned 32) (Expr.mk (ExprNode.arith (ArithOp.mul) (ArithKind.unsigned 32) (Expr.mk
  (ExprNode.conv (ConvKind.lvalue) (Expr.mk (ExprNode.var (VarRef.local "s")) (QualType.mk (CType.int
  (IntKind.uint)) {} none) (ValueCat.lvalue) (ps 24 9 160)) false false []) (QualType.mk (CType.int
  (IntKind.uint)) {} none) (ValueCat.rvalue) (ps 24 9 160)) (Expr.mk (ExprNode.intConst 31) (QualType.mk
  (CType.int (IntKind.uint)) {} none) (ValueCat.rvalue) (ps 24 13 164)) false) (QualType.mk (CType.int
  (IntKind.uint)) {} none) (ValueCat.rvalue) (ps 24 11 162)) (Expr.mk (ExprNode.conv (ConvKind.usualArith)
  (Expr.mk (ExprNode.conv (ConvKind.intPromotion) (Expr.mk (ExprNode.conv (ConvKind.lvalue) (Expr.mk
  (ExprNode.deref (Expr.mk (ExprNode.ptrAdd (Expr.mk (ExprNode.conv (ConvKind.lvalue) (Expr.mk (ExprNode.var
  (VarRef.local "p")) (QualType.mk (CType.pointer (QualType.mk (CType.int (IntKind.uchar)) { const := true }
  none)) {} none) (ValueCat.lvalue) (ps 24 19 170)) false false []) (QualType.mk (CType.pointer (QualType.mk
  (CType.int (IntKind.uchar)) { const := true } none)) {} none) (ValueCat.rvalue) (ps 24 19 170)) (Expr.mk
  (ExprNode.conv (ConvKind.lvalue) (Expr.mk (ExprNode.var (VarRef.local "k")) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.lvalue) (ps 24 21 172)) false false []) (QualType.mk (CType.int (IntKind.int))
  {} none) (ValueCat.rvalue) (ps 24 21 172)) 1 false) (QualType.mk (CType.pointer (QualType.mk (CType.int
  (IntKind.uchar)) { const := true } none)) {} none) (ValueCat.rvalue) (ps 24 20 171)) true) (QualType.mk
  (CType.int (IntKind.uchar)) { const := true } none) (ValueCat.lvalue) (ps 24 20 171)) false false [])
  (QualType.mk (CType.int (IntKind.uchar)) {} none) (ValueCat.rvalue) (ps 24 20 171)) false false []) (QualType.mk
  (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 24 20 171)) false false []) (QualType.mk (CType.int
  (IntKind.uint)) {} none) (ValueCat.rvalue) (ps 24 20 171)) false) (QualType.mk (CType.int (IntKind.uint)) {}
  none) (ValueCat.rvalue) (ps 24 17 168))) (QualType.mk (CType.int (IntKind.uint)) {} none) (ValueCat.rvalue) (ps
  24 7 158)))

/-- `return s;` -/
abbrev sbRet : Stmt :=
  Stmt.ret (some (Expr.mk (ExprNode.conv (ConvKind.lvalue) (Expr.mk (ExprNode.var (VarRef.local "s")) (QualType.mk
  (CType.int (IntKind.uint)) {} none) (ValueCat.lvalue) (ps 25 10 185)) false false []) (QualType.mk (CType.int
  (IntKind.uint)) {} none) (ValueCat.rvalue) (ps 25 10 185)))

/-- **`sum_bytes`'s body**. -/
theorem sbBody_body : sbBody.body = .block #["s"] #[sbInitS, sbWhile, sbRet] := by rfl

/-- `union word w = { 0 };` -/
abbrev mInitW : Stmt :=
  Stmt.init "w" #[InitStep.store #[SubobjectStep.member 10 0] (Expr.mk (ExprNode.conv (ConvKind.assign) (Expr.mk
  (ExprNode.intConst 0) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 31 20 272)) false
  false []) (QualType.mk (CType.int (IntKind.ulong)) {} none) (ValueCat.rvalue) (ps 31 20 272))]

/-- `unsigned total = 0;` -/
abbrev mInitTotal : Stmt :=
  Stmt.init "total" #[InitStep.store #[] (Expr.mk (ExprNode.conv (ConvKind.assign) (Expr.mk (ExprNode.intConst 0)
  (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 32 20 296)) false false []) (QualType.mk
  (CType.int (IntKind.uint)) {} none) (ValueCat.rvalue) (ps 32 20 296))]

/-- `int i;` -/
abbrev mInitI : Stmt :=
  Stmt.init "i" #[]

/-- `int k;` -/
abbrev mInitK : Stmt :=
  Stmt.init "k" #[]

/-- `w.n = 0x0102030405060708UL;` -/
abbrev mSetN : Stmt :=
  Stmt.expr (Expr.mk (ExprNode.assign (Expr.mk (ExprNode.member (Expr.mk (ExprNode.var (VarRef.local "w"))
  (QualType.mk (CType.composite 10) {} none) (ValueCat.lvalue) (ps 34 3 313)) 10 0) (QualType.mk (CType.int
  (IntKind.ulong)) {} none) (ValueCat.lvalue) (ps 34 4 314)) (Expr.mk (ExprNode.intConst 72623859790382856)
  (QualType.mk (CType.int (IntKind.ulong)) {} none) (ValueCat.rvalue) (ps 34 9 319))) (QualType.mk (CType.int
  (IntKind.ulong)) {} none) (ValueCat.rvalue) (ps 34 7 317))

/-- `k = 0;` -/
abbrev mSetK0 : Stmt :=
  Stmt.expr (Expr.mk (ExprNode.assign (Expr.mk (ExprNode.var (VarRef.local "k")) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.lvalue) (ps 35 8 348)) (Expr.mk (ExprNode.intConst 0) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.rvalue) (ps 35 12 352))) (QualType.mk (CType.int (IntKind.int)) {} none)
  (ValueCat.rvalue) (ps 35 10 350))

/-- `for (k = 0; k < 8; k++) { putchar(hex[w.b[k] >> 4]); putchar(hex[w.b[k] & 15]); }` -/
abbrev mFor1 : Stmt :=
  Stmt.for (some (Expr.mk (ExprNode.cmp (CmpOp.lt) (CmpKind.signed 32) (Expr.mk (ExprNode.conv (ConvKind.lvalue)
  (Expr.mk (ExprNode.var (VarRef.local "k")) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.lvalue) (ps
  35 15 355)) false false []) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 35 15 355))
  (Expr.mk (ExprNode.intConst 8) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 35 19 359))
  false) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 35 17 357))) (some (Expr.mk
  (ExprNode.incDec false true (Expr.mk (ExprNode.var (VarRef.local "k")) (QualType.mk (CType.int (IntKind.int)) {}
  none) (ValueCat.lvalue) (ps 35 22 362)) (ArithKind.signed 32) (QualType.mk (CType.int (IntKind.int)) {} none)
  false) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 35 23 363))) (Stmt.block #[]
  #[Stmt.expr (Expr.mk (ExprNode.call (Expr.mk (ExprNode.conv (ConvKind.functionDecay) (Expr.mk (ExprNode.var
  (VarRef.global "putchar" none)) (QualType.mk (CType.function (FunType.mk (QualType.mk (CType.int (IntKind.int))
  {} none) [QualType.mk (CType.int (IntKind.int)) {} none] false true)) {} none) (ValueCat.lvalue) (ps 36 5 373))
  false false []) (QualType.mk (CType.pointer (QualType.mk (CType.function (FunType.mk (QualType.mk (CType.int
  (IntKind.int)) {} none) [QualType.mk (CType.int (IntKind.int)) {} none] false true)) {} none)) {} none)
  (ValueCat.rvalue) (ps 36 5 373)) #[Expr.mk (ExprNode.conv (ConvKind.assign) (Expr.mk (ExprNode.conv
  (ConvKind.lvalue) (Expr.mk (ExprNode.deref (Expr.mk (ExprNode.ptrAdd (Expr.mk (ExprNode.conv
  (ConvKind.arrayDecay) (Expr.mk (ExprNode.var (VarRef.global "hex" none)) (QualType.mk (CType.array (QualType.mk
  (CType.int (IntKind.char)) { const := true } none) (ArrayLen.fixed 17)) {} none) (ValueCat.lvalue) (ps 36 13
  381)) false false []) (QualType.mk (CType.pointer (QualType.mk (CType.int (IntKind.char)) { const := true }
  none)) {} none) (ValueCat.rvalue) (ps 36 13 381)) (Expr.mk (ExprNode.arith (ArithOp.shr) (ArithKind.signed 32)
  (Expr.mk (ExprNode.conv (ConvKind.intPromotion) (Expr.mk (ExprNode.conv (ConvKind.lvalue) (Expr.mk
  (ExprNode.deref (Expr.mk (ExprNode.ptrAdd (Expr.mk (ExprNode.conv (ConvKind.arrayDecay) (Expr.mk
  (ExprNode.member (Expr.mk (ExprNode.var (VarRef.local "w")) (QualType.mk (CType.composite 10) {} none)
  (ValueCat.lvalue) (ps 36 17 385)) 10 1) (QualType.mk (CType.array (QualType.mk (CType.int (IntKind.uchar)) {}
  none) (ArrayLen.fixed 8)) {} none) (ValueCat.lvalue) (ps 36 18 386)) false false []) (QualType.mk (CType.pointer
  (QualType.mk (CType.int (IntKind.uchar)) {} none)) {} none) (ValueCat.rvalue) (ps 36 18 386)) (Expr.mk
  (ExprNode.conv (ConvKind.lvalue) (Expr.mk (ExprNode.var (VarRef.local "k")) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.lvalue) (ps 36 21 389)) false false []) (QualType.mk (CType.int (IntKind.int))
  {} none) (ValueCat.rvalue) (ps 36 21 389)) 1 false) (QualType.mk (CType.pointer (QualType.mk (CType.int
  (IntKind.uchar)) {} none)) {} none) (ValueCat.rvalue) (ps 36 20 388)) true) (QualType.mk (CType.int
  (IntKind.uchar)) {} none) (ValueCat.lvalue) (ps 36 20 388)) false false []) (QualType.mk (CType.int
  (IntKind.uchar)) {} none) (ValueCat.rvalue) (ps 36 20 388)) false false []) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.rvalue) (ps 36 20 388)) (Expr.mk (ExprNode.intConst 4) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.rvalue) (ps 36 27 395)) false) (QualType.mk (CType.int (IntKind.int)) {} none)
  (ValueCat.rvalue) (ps 36 24 392)) 1 false) (QualType.mk (CType.pointer (QualType.mk (CType.int (IntKind.char)) {
  const := true } none)) {} none) (ValueCat.rvalue) (ps 36 16 384)) true) (QualType.mk (CType.int (IntKind.char))
  { const := true } none) (ValueCat.lvalue) (ps 36 16 384)) false false []) (QualType.mk (CType.int
  (IntKind.char)) {} none) (ValueCat.rvalue) (ps 36 16 384)) false false []) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.rvalue) (ps 36 16 384)] (FunType.mk (QualType.mk (CType.int (IntKind.int)) {}
  none) [QualType.mk (CType.int (IntKind.int)) {} none] false true) false) (QualType.mk (CType.int (IntKind.int))
  {} none) (ValueCat.rvalue) (ps 36 12 380)), Stmt.expr (Expr.mk (ExprNode.call (Expr.mk (ExprNode.conv
  (ConvKind.functionDecay) (Expr.mk (ExprNode.var (VarRef.global "putchar" none)) (QualType.mk (CType.function
  (FunType.mk (QualType.mk (CType.int (IntKind.int)) {} none) [QualType.mk (CType.int (IntKind.int)) {} none]
  false true)) {} none) (ValueCat.lvalue) (ps 37 5 404)) false false []) (QualType.mk (CType.pointer (QualType.mk
  (CType.function (FunType.mk (QualType.mk (CType.int (IntKind.int)) {} none) [QualType.mk (CType.int
  (IntKind.int)) {} none] false true)) {} none)) {} none) (ValueCat.rvalue) (ps 37 5 404)) #[Expr.mk
  (ExprNode.conv (ConvKind.assign) (Expr.mk (ExprNode.conv (ConvKind.lvalue) (Expr.mk (ExprNode.deref (Expr.mk
  (ExprNode.ptrAdd (Expr.mk (ExprNode.conv (ConvKind.arrayDecay) (Expr.mk (ExprNode.var (VarRef.global "hex"
  none)) (QualType.mk (CType.array (QualType.mk (CType.int (IntKind.char)) { const := true } none) (ArrayLen.fixed
  17)) {} none) (ValueCat.lvalue) (ps 37 13 412)) false false []) (QualType.mk (CType.pointer (QualType.mk
  (CType.int (IntKind.char)) { const := true } none)) {} none) (ValueCat.rvalue) (ps 37 13 412)) (Expr.mk
  (ExprNode.arith (ArithOp.bitAnd) (ArithKind.signed 32) (Expr.mk (ExprNode.conv (ConvKind.intPromotion) (Expr.mk
  (ExprNode.conv (ConvKind.lvalue) (Expr.mk (ExprNode.deref (Expr.mk (ExprNode.ptrAdd (Expr.mk (ExprNode.conv
  (ConvKind.arrayDecay) (Expr.mk (ExprNode.member (Expr.mk (ExprNode.var (VarRef.local "w")) (QualType.mk
  (CType.composite 10) {} none) (ValueCat.lvalue) (ps 37 17 416)) 10 1) (QualType.mk (CType.array (QualType.mk
  (CType.int (IntKind.uchar)) {} none) (ArrayLen.fixed 8)) {} none) (ValueCat.lvalue) (ps 37 18 417)) false false
  []) (QualType.mk (CType.pointer (QualType.mk (CType.int (IntKind.uchar)) {} none)) {} none) (ValueCat.rvalue)
  (ps 37 18 417)) (Expr.mk (ExprNode.conv (ConvKind.lvalue) (Expr.mk (ExprNode.var (VarRef.local "k"))
  (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.lvalue) (ps 37 21 420)) false false []) (QualType.mk
  (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 37 21 420)) 1 false) (QualType.mk (CType.pointer
  (QualType.mk (CType.int (IntKind.uchar)) {} none)) {} none) (ValueCat.rvalue) (ps 37 20 419)) true) (QualType.mk
  (CType.int (IntKind.uchar)) {} none) (ValueCat.lvalue) (ps 37 20 419)) false false []) (QualType.mk (CType.int
  (IntKind.uchar)) {} none) (ValueCat.rvalue) (ps 37 20 419)) false false []) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.rvalue) (ps 37 20 419)) (Expr.mk (ExprNode.intConst 15) (QualType.mk
  (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 37 26 425)) false) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.rvalue) (ps 37 24 423)) 1 false) (QualType.mk (CType.pointer (QualType.mk
  (CType.int (IntKind.char)) { const := true } none)) {} none) (ValueCat.rvalue) (ps 37 16 415)) true)
  (QualType.mk (CType.int (IntKind.char)) { const := true } none) (ValueCat.lvalue) (ps 37 16 415)) false false
  []) (QualType.mk (CType.int (IntKind.char)) {} none) (ValueCat.rvalue) (ps 37 16 415)) false false [])
  (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 37 16 415)] (FunType.mk (QualType.mk
  (CType.int (IntKind.int)) {} none) [QualType.mk (CType.int (IntKind.int)) {} none] false true) false)
  (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 37 12 411))]) (ForInit.expr)

/-- The loop with its first clause, in a block. -/
abbrev mLoop1 : Stmt := .block #[] #[mSetK0, mFor1]

/-- `putchar('\n');` -/
abbrev mPutNL1 : Stmt :=
  Stmt.expr (Expr.mk (ExprNode.call (Expr.mk (ExprNode.conv (ConvKind.functionDecay) (Expr.mk (ExprNode.var
  (VarRef.global "putchar" none)) (QualType.mk (CType.function (FunType.mk (QualType.mk (CType.int (IntKind.int))
  {} none) [QualType.mk (CType.int (IntKind.int)) {} none] false true)) {} none) (ValueCat.lvalue) (ps 39 3 437))
  false false []) (QualType.mk (CType.pointer (QualType.mk (CType.function (FunType.mk (QualType.mk (CType.int
  (IntKind.int)) {} none) [QualType.mk (CType.int (IntKind.int)) {} none] false true)) {} none)) {} none)
  (ValueCat.rvalue) (ps 39 3 437)) #[Expr.mk (ExprNode.intConst 10) (QualType.mk (CType.int (IntKind.int)) {}
  none) (ValueCat.rvalue) (ps 39 11 445)] (FunType.mk (QualType.mk (CType.int (IntKind.int)) {} none) [QualType.mk
  (CType.int (IntKind.int)) {} none] false true) false) (QualType.mk (CType.int (IntKind.int)) {} none)
  (ValueCat.rvalue) (ps 39 10 444))

/-- `i = 0;` -/
abbrev mSetI0 : Stmt :=
  Stmt.expr (Expr.mk (ExprNode.assign (Expr.mk (ExprNode.var (VarRef.local "i")) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.lvalue) (ps 40 8 459)) (Expr.mk (ExprNode.intConst 0) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.rvalue) (ps 40 12 463))) (QualType.mk (CType.int (IntKind.int)) {} none)
  (ValueCat.rvalue) (ps 40 10 461))

/-- `for (i = 0; i < 1000; i++) { w.n = (unsigned long)i * 0x9e3779b97f4a7c15UL; total += sum_bytes(w.b, 8); }` -/
abbrev mFor2 : Stmt :=
  Stmt.for (some (Expr.mk (ExprNode.cmp (CmpOp.lt) (CmpKind.signed 32) (Expr.mk (ExprNode.conv (ConvKind.lvalue)
  (Expr.mk (ExprNode.var (VarRef.local "i")) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.lvalue) (ps
  40 15 466)) false false []) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 40 15 466))
  (Expr.mk (ExprNode.intConst 1000) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 40 19
  470)) false) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 40 17 468))) (some (Expr.mk
  (ExprNode.incDec false true (Expr.mk (ExprNode.var (VarRef.local "i")) (QualType.mk (CType.int (IntKind.int)) {}
  none) (ValueCat.lvalue) (ps 40 25 476)) (ArithKind.signed 32) (QualType.mk (CType.int (IntKind.int)) {} none)
  false) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 40 26 477))) (Stmt.block #[]
  #[Stmt.expr (Expr.mk (ExprNode.assign (Expr.mk (ExprNode.member (Expr.mk (ExprNode.var (VarRef.local "w"))
  (QualType.mk (CType.composite 10) {} none) (ValueCat.lvalue) (ps 41 5 487)) 10 0) (QualType.mk (CType.int
  (IntKind.ulong)) {} none) (ValueCat.lvalue) (ps 41 6 488)) (Expr.mk (ExprNode.arith (ArithOp.mul)
  (ArithKind.unsigned 64) (Expr.mk (ExprNode.conv (ConvKind.cast) (Expr.mk (ExprNode.conv (ConvKind.lvalue)
  (Expr.mk (ExprNode.var (VarRef.local "i")) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.lvalue) (ps
  41 26 508)) false false []) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 41 26 508))
  true false []) (QualType.mk (CType.int (IntKind.ulong)) {} none) (ValueCat.rvalue) (ps 41 26 508)) (Expr.mk
  (ExprNode.intConst 11400714819323198485) (QualType.mk (CType.int (IntKind.ulong)) {} none) (ValueCat.rvalue) (ps
  41 30 512)) false) (QualType.mk (CType.int (IntKind.ulong)) {} none) (ValueCat.rvalue) (ps 41 28 510)))
  (QualType.mk (CType.int (IntKind.ulong)) {} none) (ValueCat.rvalue) (ps 41 9 491)), Stmt.expr (Expr.mk
  (ExprNode.compoundAssign (ArithOp.add) (ArithKind.unsigned 32) (Expr.mk (ExprNode.var (VarRef.local "total"))
  (QualType.mk (CType.int (IntKind.uint)) {} none) (ValueCat.lvalue) (ps 42 5 538)) (Expr.mk (ExprNode.call
  (Expr.mk (ExprNode.conv (ConvKind.functionDecay) (Expr.mk (ExprNode.var (VarRef.global "sum_bytes" none))
  (QualType.mk (CType.function (FunType.mk (QualType.mk (CType.int (IntKind.uint)) {} none) [QualType.mk
  (CType.pointer (QualType.mk (CType.int (IntKind.uchar)) { const := true } none)) {} none, QualType.mk (CType.int
  (IntKind.int)) {} none] false true)) {} none) (ValueCat.lvalue) (ps 42 14 547)) false false []) (QualType.mk
  (CType.pointer (QualType.mk (CType.function (FunType.mk (QualType.mk (CType.int (IntKind.uint)) {} none)
  [QualType.mk (CType.pointer (QualType.mk (CType.int (IntKind.uchar)) { const := true } none)) {} none,
  QualType.mk (CType.int (IntKind.int)) {} none] false true)) {} none)) {} none) (ValueCat.rvalue) (ps 42 14 547))
  #[Expr.mk (ExprNode.conv (ConvKind.pointerToPointer) (Expr.mk (ExprNode.conv (ConvKind.arrayDecay) (Expr.mk
  (ExprNode.member (Expr.mk (ExprNode.var (VarRef.local "w")) (QualType.mk (CType.composite 10) {} none)
  (ValueCat.lvalue) (ps 42 24 557)) 10 1) (QualType.mk (CType.array (QualType.mk (CType.int (IntKind.uchar)) {}
  none) (ArrayLen.fixed 8)) {} none) (ValueCat.lvalue) (ps 42 25 558)) false false []) (QualType.mk (CType.pointer
  (QualType.mk (CType.int (IntKind.uchar)) {} none)) {} none) (ValueCat.rvalue) (ps 42 25 558)) false false [])
  (QualType.mk (CType.pointer (QualType.mk (CType.int (IntKind.uchar)) { const := true } none)) {} none)
  (ValueCat.rvalue) (ps 42 25 558), Expr.mk (ExprNode.intConst 8) (QualType.mk (CType.int (IntKind.int)) {} none)
  (ValueCat.rvalue) (ps 42 29 562)] (FunType.mk (QualType.mk (CType.int (IntKind.uint)) {} none) [QualType.mk
  (CType.pointer (QualType.mk (CType.int (IntKind.uchar)) { const := true } none)) {} none, QualType.mk (CType.int
  (IntKind.int)) {} none] false true) false) (QualType.mk (CType.int (IntKind.uint)) {} none) (ValueCat.rvalue)
  (ps 42 23 556)) (QualType.mk (CType.int (IntKind.uint)) {} none) (ConvKind.usualArith) (ConvKind.assign) false)
  (QualType.mk (CType.int (IntKind.uint)) {} none) (ValueCat.rvalue) (ps 42 11 544))]) (ForInit.expr)

/-- The loop with its first clause, in a block. -/
abbrev mLoop2 : Stmt := .block #[] #[mSetI0, mFor2]

/-- `k = 28;` -/
abbrev mSetK28 : Stmt :=
  Stmt.expr (Expr.mk (ExprNode.assign (Expr.mk (ExprNode.var (VarRef.local "k")) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.lvalue) (ps 44 8 577)) (Expr.mk (ExprNode.intConst 28) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ValueCat.rvalue) (ps 44 12 581))) (QualType.mk (CType.int (IntKind.int)) {} none)
  (ValueCat.rvalue) (ps 44 10 579))

/-- `for (k = 28; k >= 0; k -= 4) putchar(hex[(total >> k) & 15u]);` -/
abbrev mFor3 : Stmt :=
  Stmt.for (some (Expr.mk (ExprNode.cmp (CmpOp.ge) (CmpKind.signed 32) (Expr.mk (ExprNode.conv (ConvKind.lvalue)
  (Expr.mk (ExprNode.var (VarRef.local "k")) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.lvalue) (ps
  44 16 585)) false false []) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 44 16 585))
  (Expr.mk (ExprNode.intConst 0) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 44 21 590))
  false) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 44 18 587))) (some (Expr.mk
  (ExprNode.compoundAssign (ArithOp.sub) (ArithKind.signed 32) (Expr.mk (ExprNode.var (VarRef.local "k"))
  (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.lvalue) (ps 44 24 593)) (Expr.mk (ExprNode.intConst 4)
  (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 44 29 598)) (QualType.mk (CType.int
  (IntKind.int)) {} none) (ConvKind.usualArith) (ConvKind.assign) false) (QualType.mk (CType.int (IntKind.int)) {}
  none) (ValueCat.rvalue) (ps 44 26 595))) (Stmt.expr (Expr.mk (ExprNode.call (Expr.mk (ExprNode.conv
  (ConvKind.functionDecay) (Expr.mk (ExprNode.var (VarRef.global "putchar" none)) (QualType.mk (CType.function
  (FunType.mk (QualType.mk (CType.int (IntKind.int)) {} none) [QualType.mk (CType.int (IntKind.int)) {} none]
  false true)) {} none) (ValueCat.lvalue) (ps 45 5 605)) false false []) (QualType.mk (CType.pointer (QualType.mk
  (CType.function (FunType.mk (QualType.mk (CType.int (IntKind.int)) {} none) [QualType.mk (CType.int
  (IntKind.int)) {} none] false true)) {} none)) {} none) (ValueCat.rvalue) (ps 45 5 605)) #[Expr.mk
  (ExprNode.conv (ConvKind.assign) (Expr.mk (ExprNode.conv (ConvKind.lvalue) (Expr.mk (ExprNode.deref (Expr.mk
  (ExprNode.ptrAdd (Expr.mk (ExprNode.conv (ConvKind.arrayDecay) (Expr.mk (ExprNode.var (VarRef.global "hex"
  none)) (QualType.mk (CType.array (QualType.mk (CType.int (IntKind.char)) { const := true } none) (ArrayLen.fixed
  17)) {} none) (ValueCat.lvalue) (ps 45 13 613)) false false []) (QualType.mk (CType.pointer (QualType.mk
  (CType.int (IntKind.char)) { const := true } none)) {} none) (ValueCat.rvalue) (ps 45 13 613)) (Expr.mk
  (ExprNode.arith (ArithOp.bitAnd) (ArithKind.unsigned 32) (Expr.mk (ExprNode.arith (ArithOp.shr)
  (ArithKind.unsigned 32) (Expr.mk (ExprNode.conv (ConvKind.lvalue) (Expr.mk (ExprNode.var (VarRef.local "total"))
  (QualType.mk (CType.int (IntKind.uint)) {} none) (ValueCat.lvalue) (ps 45 18 618)) false false []) (QualType.mk
  (CType.int (IntKind.uint)) {} none) (ValueCat.rvalue) (ps 45 18 618)) (Expr.mk (ExprNode.conv (ConvKind.lvalue)
  (Expr.mk (ExprNode.var (VarRef.local "k")) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.lvalue) (ps
  45 27 627)) false false []) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 45 27 627))
  false) (QualType.mk (CType.int (IntKind.uint)) {} none) (ValueCat.rvalue) (ps 45 24 624)) (Expr.mk
  (ExprNode.intConst 15) (QualType.mk (CType.int (IntKind.uint)) {} none) (ValueCat.rvalue) (ps 45 32 632)) false)
  (QualType.mk (CType.int (IntKind.uint)) {} none) (ValueCat.rvalue) (ps 45 30 630)) 1 false) (QualType.mk
  (CType.pointer (QualType.mk (CType.int (IntKind.char)) { const := true } none)) {} none) (ValueCat.rvalue) (ps
  45 16 616)) true) (QualType.mk (CType.int (IntKind.char)) { const := true } none) (ValueCat.lvalue) (ps 45 16
  616)) false false []) (QualType.mk (CType.int (IntKind.char)) {} none) (ValueCat.rvalue) (ps 45 16 616)) false
  false []) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 45 16 616)] (FunType.mk
  (QualType.mk (CType.int (IntKind.int)) {} none) [QualType.mk (CType.int (IntKind.int)) {} none] false true)
  false) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue) (ps 45 12 612))) (ForInit.expr)

/-- The loop with its first clause, in a block. -/
abbrev mLoop3 : Stmt := .block #[] #[mSetK28, mFor3]

/-- `putchar('\n');` -/
abbrev mPutNL2 : Stmt :=
  Stmt.expr (Expr.mk (ExprNode.call (Expr.mk (ExprNode.conv (ConvKind.functionDecay) (Expr.mk (ExprNode.var
  (VarRef.global "putchar" none)) (QualType.mk (CType.function (FunType.mk (QualType.mk (CType.int (IntKind.int))
  {} none) [QualType.mk (CType.int (IntKind.int)) {} none] false true)) {} none) (ValueCat.lvalue) (ps 46 3 641))
  false false []) (QualType.mk (CType.pointer (QualType.mk (CType.function (FunType.mk (QualType.mk (CType.int
  (IntKind.int)) {} none) [QualType.mk (CType.int (IntKind.int)) {} none] false true)) {} none)) {} none)
  (ValueCat.rvalue) (ps 46 3 641)) #[Expr.mk (ExprNode.intConst 10) (QualType.mk (CType.int (IntKind.int)) {}
  none) (ValueCat.rvalue) (ps 46 11 649)] (FunType.mk (QualType.mk (CType.int (IntKind.int)) {} none) [QualType.mk
  (CType.int (IntKind.int)) {} none] false true) false) (QualType.mk (CType.int (IntKind.int)) {} none)
  (ValueCat.rvalue) (ps 46 10 648))

/-- `return 0;` -/
abbrev mRet1 : Stmt :=
  Stmt.ret (some (Expr.mk (ExprNode.intConst 0) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue)
  (ps 47 10 665)))

/-- `return 0;`, the frontend's -/
abbrev mRet2 : Stmt :=
  Stmt.ret (some (Expr.mk (ExprNode.intConst 0) (QualType.mk (CType.int (IntKind.int)) {} none) (ValueCat.rvalue)
  (ps 30 1 236)))

/-- **`main`'s body**. -/
theorem mainBody_body : mainBody.body = .block #["w", "total", "i", "k"] #[mInitW, mInitTotal, mInitI, mInitK, mSetN, mLoop1, mPutNL1, mLoop2, mLoop3, mPutNL2, mRet1, mRet2] := by
  rfl

end TrackerTheorems.Endian
