/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.Scoped1
import VerifiedCCSpec.Frontend.Slice1
import CFrontend.Frontend

/-!
# Tests of `Scoped1`

Every program of `tests/slice1/accept` that is in the first slice and
`Typed1` is `Scoped1` (the frontend uses each local inside its scope),
so `C.progress1` applies to it. A program whose inner block's local is
moved out of scope is still `InSlice1` and `Typed1` but not `Scoped1`:
the scoping gap the hypothesis closes.

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress.ScopeTests

open CFrontend CFrontend.Ast VerifiedCC.Frontend VerifiedCC.Proof.Progress

/-- Parse and elaborate a C source. -/
def parse (src : String) : Except String Ast.Program :=
  let opts : Options := {}
  let (tu, ds, sys) := Syntax.parseTextFull opts.dialect "test.c" src
  if ds.any (·.severity == .error) then .error s!"parse: {(ds.map (·.render)).toList}" else
  let (p, ds) := Elab.elaborate opts sys tu
  if ds.any (·.severity == .error) then .error s!"elaborate: {(ds.map (·.render)).toList}" else .ok p

/-- Every accepted first-slice program that is `Typed1` is `Scoped1`. -/
def checkAccept : IO PUnit := do
  let dir : System.FilePath := "tests/slice1/accept"
  let files ← dir.readDir
  let cs := files.filter (·.path.extension == some "c")
  if cs.isEmpty then throw (IO.userError s!"no C files in {dir}")
  let mut n := 0
  for f in cs do
    let src ← IO.FS.readFile f.path
    match parse src with
    | .error _ => pure ()
    | .ok p =>
      if Slice1.InSlice1 p && Typed1 p then
        n := n + 1
        unless Scoped1 p do throw (IO.userError s!"{f.path}: Typed1 but not Scoped1")
  if n == 0 then throw (IO.userError "no Typed1 program in tests/slice1/accept")

#eval checkAccept

/-- Drop the locals of the blocks directly inside a function's block,
leaving their uses out of scope (the function still declares them). -/
def dropInner : Stmt → Stmt
  | .block xs ss => .block xs (ss.map fun | .block _ b => .block #[] b | s => s)
  | s => s

def unscope (p : Ast.Program) : Ast.Program :=
  { p with functions := p.functions.map fun f => { f with body := f.body.map fun b => { b with body := dropInner b.body } } }

/-- `x` is used inside its block; with the block's locals dropped it is
used outside every scope that binds it. `Scoped1` rejects it, and so now
does `Typed1` (`Typed1.stmtScoped`, lane A3, which `lower` checks). -/
def checkGap : IO PUnit := do
  match parse "int f(void) { int y = 0; { int x; x = 1; y = x; } return y; }" with
  | .error e => throw (IO.userError e)
  | .ok p =>
    unless Slice1.InSlice1 p && Typed1 p && Scoped1 p do throw (IO.userError "the scoped program is not accepted")
    let q := unscope p
    unless Slice1.InSlice1 q do throw (IO.userError "the unscoped program is not InSlice1")
    if Typed1 q then throw (IO.userError "the unscoped program is Typed1")
    if Scoped1 q then throw (IO.userError "the unscoped program is Scoped1")

#eval checkGap

/-- `x`, an `int` local, read. -/
def readX : Ast.Expr :=
  let q : Ast.QualType := .mk (.int .int) {} none
  .mk (.conv .lvalue (.mk (.var (.local "x")) q .lvalue default)) q .rvalue default

/-- `0`, an `int` constant: a condition that uses no object. -/
def zero : Ast.Expr :=
  .mk (.intConst 0) (.mk (.int .int) {} none) .rvalue default

/-- The condition, the step and the body of a loop are scoped (`scS`):
a use of `x` outside its scope in any of them is not `Scoped1`, also
when it is only in the body of a `do` loop with a constant condition. -/
theorem scS_loops :
    (scS [] (.doWhile .null readX), scS [] (.doWhile (.expr readX) zero), scS [] (.for (some readX) none .null),
      scS [] (.for none (some readX) .null), scS [] (.for none none (.expr readX)),
      scS ["x"] (.for (some readX) (some readX) (.doWhile (.expr readX) readX))) =
      (false, false, false, false, false, true) := by
  decide

/-- The controlling expression and the body of a `switch`, and the
statements of its labels, are scoped (`scS`). -/
theorem scS_switch :
    (scS [] (.switch readX .null), scS [] (.switch zero (.case 1 1 (.expr readX))),
      scS [] (.switch zero (.default (.expr readX))), scS ["x"] (.switch readX (.default (.expr readX)))) =
      (false, false, false, true) := by
  decide

/-- The statement of a label is scoped (`scS`). -/
theorem scS_label :
    (scS [] (.label "L" (.expr readX)), scS ["x"] (.label "L" (.expr readX)), scS [] (.goto "L")) =
      (false, true, true) := by
  decide

/-- The operand of a builtin is scoped (`scN`). -/
theorem scN_builtin :
    (scN [] (.builtin (.popcount 32) #[readX]), scN ["x"] (.builtin (.popcount 32) #[readX])) = (false, true) := by
  decide

end VerifiedCC.Proof.Progress.ScopeTests
