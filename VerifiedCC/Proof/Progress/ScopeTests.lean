/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Scoped
import VerifiedCCSpec.Frontend.Slice
import LeanCFrontend.Frontend

/-!
# Tests of `Scoped`

For each `.c` program of `tests/intake/accept` that parses and
elaborates without error: if it is in the first slice and `Typed`, it
is `Scoped` (the frontend uses each local inside its scope), a check of
the predicates (`C.progress` takes `UnitsAt` and `InitMem`, see it). A program whose inner block's binding is
dropped is still `InSlice` but neither `Typed` nor `Scoped`
(`checkGap` asserts these three results).

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress.ScopeTests

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.Progress

/-- Parse and elaborate a C source. -/
def parse (src : String) : Except String Ast.Program :=
  let opts : Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error s!"parse: {(ds.map (·.render)).toList}" else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error s!"elaborate: {(ds.map (·.render)).toList}" else .ok p

/-- Every accepted first-slice program that is `Typed` is `Scoped`. -/
def checkAccept : IO PUnit := do
  let dir : System.FilePath := "tests/intake/accept"
  -- The C files under `dir`, at any depth: the files lakefile.toml's
  -- `input_dir` of `dir` hashes (issue #1109), as `LowerTests.cFilesUnder`.
  let cs ← (← dir.walkDir).filterM fun p => return p.extension == some "c" && !(← p.isDir)
  if cs.isEmpty then throw (IO.userError s!"no C files in {dir}")
  let mut n := 0
  for f in cs do
    let src ← IO.FS.readFile f
    match parse src with
    | .error _ => pure ()
    | .ok p =>
      if Slice.InSlice p && Typed p then
        n := n + 1
        unless Scoped p do throw (IO.userError s!"{f}: Typed but not Scoped")
  if n == 0 then throw (IO.userError "no Typed program in tests/intake/accept")

#eval checkAccept

/-- Drop the locals of the blocks directly inside a function's block,
leaving their uses out of scope (the function still declares them). -/
def dropInner : Stmt → Stmt
  | .block xs ss => .block xs (ss.map fun | .block _ b => .block #[] b | s => s)
  | s => s

def unscope (p : Ast.Program) : Ast.Program :=
  { p with functions := p.functions.map fun f => { f with body := f.body.map fun b => { b with body := dropInner b.body } } }

/-- `s`, a `struct` local, as a designator. -/
def lvS : Ast.Expr := .mk (.var (.local "s")) (.mk (.composite 0) {} none) .lvalue default

/-- The operand of a bit-field designator is scoped (`scN`, BF-4b-iv-b):
`s.b` with `s` out of scope is not `Scoped`. -/
theorem scN_bitField : (scN #[] [] (.bitField lvS 0 1), scN #[] ["s"] (.bitField lvS 0 1)) = (false, true) := by
  decide

/-- The same through `Scoped.check` on a parsed program: the inner
block's `t` is used only through its bit-fields, `t.b = 1` and the
read `t.b`. With the block's locals dropped they are out of scope, and
the program is not `Scoped`. `checkGap` runs it. -/
def checkBitField : IO PUnit := do
  match parse "struct S { unsigned a : 3; unsigned b : 3; };
unsigned f(void) { unsigned y = 0; { struct S t; t.b = 1; y = t.b; } return y; }" with
  | .error e => throw (IO.userError e)
  | .ok p =>
    unless Scoped.check p do throw (IO.userError "the scoped bit-field program is not Scoped")
    if Scoped.check (unscope p) then throw (IO.userError "the unscoped bit-field program is Scoped")

/-- `x` is used inside its block; with the block's locals dropped it is
used outside every scope that binds it. `Scoped` rejects it, and so now
does `Typed` (`Typed.stmtScoped`, lane A3, which `lower` checks). Then the
same for a use through bit-fields (`checkBitField`). -/
def checkGap : IO PUnit := do
  match parse "int f(void) { int y = 0; { int x; x = 1; y = x; } return y; }" with
  | .error e => throw (IO.userError e)
  | .ok p =>
    unless Slice.InSlice p && Typed p && Scoped p do throw (IO.userError "the scoped program is not accepted")
    let q := unscope p
    unless Slice.InSlice q do throw (IO.userError "the unscoped program is not InSlice")
    if Typed q then throw (IO.userError "the unscoped program is Typed")
    if Scoped q then throw (IO.userError "the unscoped program is Scoped")
    checkBitField

#eval checkGap

/-- `x`, an `int` local, read. -/
def readX : Ast.Expr :=
  let q : Ast.QualType := .mk (.int .int) {} none
  .mk (.conv .lvalue (.mk (.var (.local "x")) q .lvalue default) false false []) q .rvalue default

/-- `0`, an `int` constant: a condition that uses no object. -/
def zero : Ast.Expr :=
  .mk (.intConst 0) (.mk (.int .int) {} none) .rvalue default

/-- The condition, the step and the body of a loop are scoped (`scS`):
a use of `x` outside its scope in any of them is not `Scoped`, also
when it is only in the body of a `do` loop with a constant condition. -/
theorem scS_loops :
    (scS #[] [] (.doWhile .null readX), scS #[] [] (.doWhile (.expr readX) zero), scS #[] [] (.for (some readX) none .null .none),
      scS #[] [] (.for none (some readX) .null .none), scS #[] [] (.for none none (.expr readX) .none),
      scS #[] ["x"] (.for (some readX) (some readX) (.doWhile (.expr readX) readX) .none)) =
      (false, false, false, false, false, true) := by
  decide +kernel

/-- The controlling expression and the body of a `switch`, and the
statements of its labels, are scoped (`scS`). -/
theorem scS_switch :
    (scS #[] [] (.switch readX .null), scS #[] [] (.switch zero (.case 1 1 (.expr readX))),
      scS #[] [] (.switch zero (.default (.expr readX))), scS #[] ["x"] (.switch readX (.default (.expr readX)))) =
      (false, false, false, true) := by
  decide +kernel

/-- The statement of a label is scoped (`scS`). -/
theorem scS_label :
    (scS #[] [] (.label "L" (.expr readX)), scS #[] ["x"] (.label "L" (.expr readX)), scS #[] [] (.goto "L")) =
      (false, true, true) := by
  decide +kernel

/-- The operand of a `va_arg` is scoped (`scN`): `va_arg(x, T)` with
`x` out of scope is not `Scoped`. -/
theorem scN_vaArg : (scN #[] [] (.vaArg readX), scN #[] ["x"] (.vaArg readX)) = (false, true) := by
  decide

/-- The operand of a builtin is scoped (`scN`). -/
theorem scN_builtin :
    (scN #[] [] (.builtin (.popcount 32) #[readX] "" false), scN #[] ["x"] (.builtin (.popcount 32) #[readX] "" false)) = (false, true) := by
  decide

/-- Both operands of a pointer subtraction are scoped (`scN`). -/
theorem scN_ptrDiff :
    (scN #[] [] (.ptrDiff readX zero 4), scN #[] [] (.ptrDiff zero readX 4), scN #[] ["x"] (.ptrDiff readX readX 4)) =
      (false, false, true) := by
  decide

/-- `x`, an `int` local, as a designator. -/
def lvX : Ast.Expr := .mk (.var (.local "x")) (.mk (.int .int) {} none) .lvalue default

/-- The statement `e;` of a `void` expression node `n`. -/
def stmtOf (n : Ast.ExprNode) : Stmt := .expr (.mk n (.mk .void {} none) .rvalue default)

/-- `y`, another `int` local, as a designator: the object of the cases
whose value operand alone is out of scope. -/
def lvY : Ast.Expr := .mk (.var (.local "y")) (.mk (.int .int) {} none) .lvalue default

/-- The operands of the atomic operations are scoped (`scN`, A5-3): an
atomic load or store whose object names `x` out of its scope is not
`Scoped` (`scS`), nor is a store whose object `y` is in scope but whose
value operand names `x`, in the value and buffer forms (`scS_atomics₂`
for an exchange and a read-modify-write). -/
theorem scS_atomics :
    (scS #[] [] (stmtOf (.atomicLoad lvX .seqCst false)), scS #[] [] (stmtOf (.atomicLoad lvX .seqCst true)),
      scS #[] [] (stmtOf (.atomicStore lvX zero .seqCst false)), scS #[] ["y"] (stmtOf (.atomicStore lvY readX .seqCst false)),
      scS #[] ["y"] (stmtOf (.atomicStore lvY readX .seqCst true))) =
      (false, false, false, false, false) := by
  decide +kernel

/-- The same for an exchange and a read-modify-write: the object out of
scope, or the object `y` in scope and the value operand out of it. -/
theorem scS_atomics₂ :
    (scS #[] [] (stmtOf (.atomicExchange lvX zero .seqCst false)),
      scS #[] ["y"] (stmtOf (.atomicExchange lvY readX .seqCst false)),
      scS #[] ["y"] (stmtOf (.atomicExchange lvY readX .seqCst true)),
      scS #[] [] (stmtOf (.atomicRMW (.ptrAdd 1 false) lvX zero true .seqCst)),
      scS #[] ["y"] (stmtOf (.atomicRMW (.ptrAdd 1 false) lvY readX true .seqCst))) =
      (false, false, false, false, false) := by
  decide +kernel

/-- A compare-exchange, each of its three operands alone out of scope
in the value form and `expected` in the buffer form (`scS_atomics₄`
for the buffer form's other two), and each operation of the block with
`x` and `y` in scope `Scoped`. -/
theorem scS_atomics₃ :
    (scS #[] [] (stmtOf (.atomicCompareExchange lvX zero zero false .seqCst .seqCst false false)),
      scS #[] [] (stmtOf (.atomicCompareExchange zero lvX zero false .seqCst .seqCst false false)),
      scS #[] [] (stmtOf (.atomicCompareExchange zero zero readX false .seqCst .seqCst false false)),
      scS #[] [] (stmtOf (.atomicCompareExchange zero lvX zero false .seqCst .seqCst true true)),
      scS #[] ["x", "y"] (.block #[] #[stmtOf (.atomicLoad lvX .seqCst false), stmtOf (.atomicLoad lvX .seqCst true),
        stmtOf (.atomicStore lvY readX .seqCst false), stmtOf (.atomicStore lvY readX .seqCst true),
        stmtOf (.atomicExchange lvY readX .seqCst false), stmtOf (.atomicExchange lvY readX .seqCst true),
        stmtOf (.atomicRMW (.ptrAdd 1 false) lvY readX true .seqCst),
        stmtOf (.atomicCompareExchange lvX lvY readX false .seqCst .seqCst false false),
        stmtOf (.atomicCompareExchange lvX lvY readX false .seqCst .seqCst true true),
        stmtOf (.atomicFence .seqCst), stmtOf (.atomicSignalFence .seqCst)])) =
      (false, false, false, false, true) := by
  decide +kernel

/-- A buffer compare-exchange whose object, or whose desired operand,
alone is out of scope. -/
theorem scS_atomics₄ :
    (scS #[] [] (stmtOf (.atomicCompareExchange lvX zero zero false .seqCst .seqCst true true)),
      scS #[] [] (stmtOf (.atomicCompareExchange zero zero readX false .seqCst .seqCst true true))) =
      (false, false) := by
  decide +kernel

end VerifiedCC.Proof.Progress.ScopeTests
