/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.Pipeline
import VerifiedCC.IR.Lc.LowerTests

/-!
# Tests of the positions through the passes (M11 D1b1, `IR/Pos.lean`)

C sources with known lines, through the frontend, then each pass:

* the lowering gives one position per node of every body
  (`Lc.Stmt.size`), the definition's position as `declPos` (the defining
  declaration's line, not a prototype's), each full expression's line to
  its code, and a statement with no expression (`break`, a bare
  `return`) the line of the nearest enclosing statement with one, or the
  definition's;
* the same lines are on the same code after linearisation, SSA
  construction, the middle-end passes at `-O1` (fixture 1 has a constant
  operation, `1 + 1`, which folding changes), selection, register
  assignment and SSA destruction (the prepared unit emission reads): a
  call's tile has the call's line, a branch the condition's, a `break`'s
  jump the enclosing statement's, a return the returned expression's;
* a line marker (`# 40 "other.c"`) gives the presumed file and line;
* over the intake's accepted programs (`tests/intake/accept`, those
  without `#include`), every table is aligned (`posAligned`) after every
  pass, at `-O0` and `-O1`, and the printed assembly is byte-identical
  with the positions and with every position erased after every pass.

An exception fails the build.
-/

namespace VerifiedCC.Compile.PosTests

open VerifiedCC.IR VerifiedCC.Backend

/-! ### The pipeline, stage by stage -/

/-- The stages' functions of a unit: the lowered, linearised, SSA, after
the middle-end passes at `o`, selected and prepared ones. -/
structure Stages where
  lc : Lc.Unit
  lin : Cfg.Unit
  ssa : Cfg.Unit
  opt : Cfg.Unit
  sel : X64.Mx.Unit
  prep : X64.Mx.Unit

def stages (o : Opts) (p : LeanCFrontend.Ast.Program) : Except String Stages :=
  match lower p with
  | .error e => .error s!"not lowered: {reprStr e}"
  | .ok lc =>
    let lin := linearise lc
    let s := ssa lin
    let g := (Opt.run o s).1
    let m := X64.selectFor o g
    .ok { lc, lin, ssa := s, opt := g, sel := m, prep := X64.prepare m }

def parse (src : String) : Except String LeanCFrontend.Ast.Program :=
  (Lc.LowerTests.parse src).map (Frontend.Slice.prune (fun _ => false))

def optsAt (l : OptLevel) : Opts :=
  { unitTag := "u1", profile := VerifiedCC.C.Profile.base, codeModel := .nonPic, optLevel := l }

def get {α : Type} (what : String) : Except String α → IO α
  | .ok a => pure a
  | .error e => throw (IO.userError s!"{what}: {e}")

def check (b : Bool) (msg : String) : IO Unit := unless b do throw (IO.userError msg)

def cfgFn (u : Cfg.Unit) (n : String) : IO Cfg.Func :=
  match u.funcs.find? (·.name.name == n) with
  | some f => pure f
  | none => throw (IO.userError s!"no function {n}")

def mxFn (u : X64.Mx.Unit) (n : String) : IO X64.Mx.Func :=
  match u.funcs.find? (·.name.name == n) with
  | some f => pure f
  | none => throw (IO.userError s!"no function {n}")

def lcFn (u : Lc.Unit) (n : String) : IO Lc.Func :=
  match u.funcs.find? (·.name.name == n) with
  | some f => pure f
  | none => throw (IO.userError s!"no function {n}")

def line? (p : Option LinePos) : Option Nat := p.map (·.line)

/-! ### What the tables say -/

/-- Each `Cfg` instruction with its position. -/
def cfgInsts (f : Cfg.Func) : List (Cfg.Inst × Option LinePos) :=
  f.blocks.flatMap fun lb => lb.2.body.zip (f.pos.bodyOf lb.1 lb.2.body.length)

/-- Each `Cfg` block's body positions and terminator, with its position. -/
def cfgBlocks (f : Cfg.Func) : List (List (Option Nat) × Cfg.Term × Option Nat) :=
  f.blocks.map fun lb => ((f.pos.bodyOf lb.1 lb.2.body.length).map line?, lb.2.term, line? (f.pos.termOf lb.1))

def mxInsts (f : X64.Mx.Func) : List (X64.Mx.Instr × Option LinePos) :=
  f.blocks.flatMap fun lb => lb.2.body.zip (f.pos.bodyOf lb.1 lb.2.body.length)

def mxBlocks (f : X64.Mx.Func) : List (List (Option Nat) × X64.Mx.Term × Option Nat) :=
  f.blocks.map fun lb => ((f.pos.bodyOf lb.1 lb.2.body.length).map line?, lb.2.term, line? (f.pos.termOf lb.1))

def cfgIsCall : Cfg.Inst → Bool
  | .op (.call ..) => true
  | _ => false

def mxIsCall : X64.Mx.Instr → Bool
  | .call .. | .callInd .. => true
  | _ => false

/-- The lines of the calls. -/
def cfgCallLines (f : Cfg.Func) : List (Option Nat) := ((cfgInsts f).filter (cfgIsCall ·.1)).map (line? ·.2)
def mxCallLines (f : X64.Mx.Func) : List (Option Nat) := ((mxInsts f).filter (mxIsCall ·.1)).map (line? ·.2)

def cfgBranchLines (f : Cfg.Func) : List (Option Nat) :=
  (cfgBlocks f).filterMap fun b => match b.2.1 with | .branch .. => some b.2.2 | _ => none
def cfgRetLines (f : Cfg.Func) : List (Option Nat) :=
  (cfgBlocks f).filterMap fun b => match b.2.1 with | .ret _ => some b.2.2 | _ => none
def mxBranchLines (f : X64.Mx.Func) : List (Option Nat) :=
  (mxBlocks f).filterMap fun b => match b.2.1 with | .br .. => some b.2.2 | _ => none
def mxRetLines (f : X64.Mx.Func) : List (Option Nat) :=
  (mxBlocks f).filterMap fun b => match b.2.1 with | .ret _ => some b.2.2 | _ => none

/-- A block whose last positioned instruction is at line `body` and
whose terminator is a jump at line `l`: the code of a statement before a
`break`. -/
def cfgJumpAfter (f : Cfg.Func) (body : Nat) (l : Nat) : Bool :=
  (cfgBlocks f).any fun b => (b.1.filterMap id).getLast? == some body && (match b.2.1 with | .jump _ => true | _ => false) && b.2.2 == some l
def mxJumpAfter (f : X64.Mx.Func) (body : Nat) (l : Nat) : Bool :=
  (mxBlocks f).any fun b => (b.1.filterMap id).getLast? == some body && (match b.2.1 with | .jmp _ => true | _ => false) && b.2.2 == some l

/-- The set of lines of a function's code. -/
def cfgLines (f : Cfg.Func) : List Nat :=
  ((cfgBlocks f).flatMap fun b => (b.2.2 :: b.1).filterMap id).eraseDups.mergeSort
def mxLines (f : X64.Mx.Func) : List Nat :=
  ((mxBlocks f).flatMap fun b => (b.2.2 :: b.1).filterMap id).eraseDups.mergeSort

def sorted (l : List Nat) : List Nat := l.eraseDups.mergeSort

/-! ### Fixture 1: `if`, `while`, `break`, calls and returns -/

def src1 : String := "int g(int); int f(int);
int f(int x)
{
  int y = x + 1;
  if (y > 3)
    return g(y);
  while (y < 10) {
    y = y * (1 + 1);
    if (y == 8) {
      y = 0;
      break;
    }
  }
  return y;
}
void h(void) { return; }
"

/-- The checks of fixture 1 on the `Cfg` function `f`, at stage `what`. -/
def checkCfg1 (what : String) (f : Cfg.Func) (h : Cfg.Func) : IO Unit := do
  check f.posAligned s!"{what}: f's table is not aligned ({f.posMisaligned})"
  check h.posAligned s!"{what}: h's table is not aligned"
  check (line? f.declPos == some 2) s!"{what}: f's declPos is {line? f.declPos}, not the definition's line 2"
  check (cfgCallLines f == [some 6]) s!"{what}: the call's lines are {cfgCallLines f}, not [6]"
  check ((cfgBranchLines f).all (· ∈ [some 5, some 7, some 9])) s!"{what}: branch lines {cfgBranchLines f}"
  check ([some 5, some 7, some 9].all (· ∈ cfgBranchLines f)) s!"{what}: branch lines {cfgBranchLines f}"
  check (sorted ((cfgRetLines f).filterMap id) == [6, 14]) s!"{what}: return lines {cfgRetLines f}"
  -- `y = 0; break;`: the `break` jumps at the enclosing `if`'s line, 9.
  check (cfgJumpAfter f 10 9) s!"{what}: no block of `y = 0` (line 10) ending in the break's jump at line 9: {reprStr (cfgBlocks f)}"
  check ((cfgLines f).all (· ∈ [2, 4, 5, 6, 7, 8, 9, 10, 14])) s!"{what}: f's lines {cfgLines f}"
  check ([4, 6, 8, 10, 14].all (· ∈ cfgLines f)) s!"{what}: f's lines {cfgLines f}"
  -- `void h(void) { return; }`: the bare return at the definition's line.
  check (cfgRetLines h == [some 16]) s!"{what}: h's return lines {cfgRetLines h}"

def checkMx1 (what : String) (f : X64.Mx.Func) (h : X64.Mx.Func) : IO Unit := do
  check f.posAligned s!"{what}: f's table is not aligned ({f.posMisaligned})"
  check h.posAligned s!"{what}: h's table is not aligned"
  check (line? f.declPos == some 2) s!"{what}: f's declPos is {line? f.declPos}"
  check (mxCallLines f == [some 6]) s!"{what}: the call's lines are {mxCallLines f}, not [6]"
  check ((mxBranchLines f).all (· ∈ [some 5, some 7, some 9])) s!"{what}: branch lines {mxBranchLines f}"
  check ([some 5, some 7, some 9].all (· ∈ mxBranchLines f)) s!"{what}: branch lines {mxBranchLines f}"
  check (sorted ((mxRetLines f).filterMap id) == [6, 14]) s!"{what}: return lines {mxRetLines f}"
  check (mxJumpAfter f 10 9) s!"{what}: no block of `y = 0` (line 10) ending in the break's jump at line 9: {reprStr (mxBlocks f)}"
  check ((mxLines f).all (· ∈ [2, 4, 5, 6, 7, 8, 9, 10, 14])) s!"{what}: f's lines {mxLines f}"
  check ([4, 6, 8, 10, 14].all (· ∈ mxLines f)) s!"{what}: f's lines {mxLines f}"
  check (mxRetLines h == [some 16]) s!"{what}: h's return lines {mxRetLines h}"
  -- The prologue (the entry block selection adds) has no position.
  check ((f.pos.find f.entry).all fun bp => bp.body.all (·.isNone) && bp.term.isNone)
    s!"{what}: f's entry block has positions"

def checkFixture1 (l : OptLevel) : IO Unit := do
  let p ← get "fixture 1" (parse src1)
  let s ← get "fixture 1" (stages (optsAt l) p)
  let f ← lcFn s.lc "f"
  let h ← lcFn s.lc "h"
  check (f.pos.length == f.body.size) "Lc: f's positions are not one per node"
  check (line? f.declPos == some 2) s!"Lc: f's declPos {line? f.declPos}"
  check (sorted (f.pos.map (·.line)) == [2, 4, 5, 6, 7, 8, 9, 10, 14]) s!"Lc: f's lines {sorted (f.pos.map (·.line))}"
  check (h.pos.all (·.line == 16) && h.pos.length == h.body.size) s!"Lc: h's lines {h.pos.map (·.line)}"
  checkCfg1 "linearise" (← cfgFn s.lin "f") (← cfgFn s.lin "h")
  checkCfg1 "ssa" (← cfgFn s.ssa "f") (← cfgFn s.ssa "h")
  checkCfg1 s!"passes at {reprStr l}" (← cfgFn s.opt "f") (← cfgFn s.opt "h")
  checkMx1 "select" (← mxFn s.sel "f") (← mxFn s.sel "h")
  checkMx1 "prepare" (← mxFn s.prep "f") (← mxFn s.prep "h")

/-! ### Fixture 2: `for`, `do`, `switch` -/

def src2 : String := "int s(int n)
{
  int t = 0;
  for (int i = 0;
       i < n;
       i++) {
    t = t + i;
  }
  do {
    t = t - 1;
  } while (t > 100);
  switch (t) {
  case 1:
    t = 5;
    break;
  default:
    t = 6;
  }
  return t;
}
"

def checkFixture2 (l : OptLevel) : IO Unit := do
  let p ← get "fixture 2" (parse src2)
  let s ← get "fixture 2" (stages (optsAt l) p)
  let f ← lcFn s.lc "s"
  check (f.pos.length == f.body.size) "Lc: s's positions are not one per node"
  for (what, g) in [("linearise", ← cfgFn s.lin "s"), ("ssa", ← cfgFn s.ssa "s"), ("passes", ← cfgFn s.opt "s")] do
    check g.posAligned s!"{what}: s's table is not aligned"
    -- The `for`'s condition (line 5), the `do`'s (11), the `switch`'s (12).
    check ([some 5, some 11, some 12].all (· ∈ cfgBranchLines g)) s!"{what}: branch lines {cfgBranchLines g}"
    check ((cfgBranchLines g).all (· ∈ [some 5, some 11, some 12])) s!"{what}: branch lines {cfgBranchLines g}"
    -- The step (6), the bodies (7, 10), the cases (14, 17), the first clause (4).
    check ([4, 6, 7, 10, 14, 17, 19].all (· ∈ cfgLines g)) s!"{what}: lines {cfgLines g}"
    -- `t = 5; break;`: the `break` jumps at the `switch`'s line.
    check (cfgJumpAfter g 14 12) s!"{what}: no block of `t = 5` (line 14) ending in the break's jump at line 12: {reprStr (cfgBlocks g)}"
    check (cfgRetLines g == [some 19]) s!"{what}: return lines {cfgRetLines g}"
  for (what, g) in [("select", ← mxFn s.sel "s"), ("prepare", ← mxFn s.prep "s")] do
    check g.posAligned s!"{what}: s's table is not aligned"
    check ([some 5, some 11, some 12].all (· ∈ mxBranchLines g)) s!"{what}: branch lines {mxBranchLines g}"
    check ([4, 6, 7, 10, 14, 17, 19].all (· ∈ mxLines g)) s!"{what}: lines {mxLines g}"
    check (mxJumpAfter g 14 12) s!"{what}: no block of `t = 5` ending in the break's jump at line 12: {reprStr (mxBlocks g)}"
    check (mxRetLines g == [some 19]) s!"{what}: return lines {mxRetLines g}"

/-! ### Fixture 3: a line marker -/

def src3 : String := "# 40 \"other.c\"
int k(int a) { return a + 1; }
"

def checkFixture3 : IO Unit := do
  let p ← get "fixture 3" (parse src3)
  let s ← get "fixture 3" (stages (optsAt .O0) p)
  let f ← lcFn s.lc "k"
  check (f.pos.all (· == { file := "other.c", line := 40 })) s!"Lc: k's positions {reprStr f.pos}"
  check (f.declPos == some { file := "other.c", line := 40 }) s!"Lc: k's declPos {reprStr f.declPos}"
  let m ← mxFn s.prep "k"
  check ((mxBlocks m).any fun b => match b.2.1 with | .ret _ => true | _ => false)
    "prepare: k has no return"
  check (((m.blocks.map fun lb => m.pos.termOf lb.1).filterMap id).all (· == { file := "other.c", line := 40 }))
    s!"prepare: k's positions {reprStr m.pos}"
  check (mxRetLines m == [some 40]) s!"prepare: k's return lines {mxRetLines m}"

/-! ### The corpus: alignment after every pass, and the same output -/

/-- The pipeline of `compileWith`, with every position erased after
every stage. -/
def erasedObj (o : Opts) (p : LeanCFrontend.Ast.Program) : Except CompileError X64.Obj := do
  let lc ← lower p
  let lc := { lc with funcs := lc.funcs.map Lc.Func.erasePos }
  let er : Cfg.Unit → Cfg.Unit := fun g => { g with funcs := g.funcs.map Cfg.Func.erasePos }
  let g := er (ssa (er (linearise lc)))
  let r := Opt.run o g
  let m := X64.selectFor o (er r.1)
  let obj ← Backend.x64.emit o { m with funcs := m.funcs.map X64.Mx.Func.erasePos }
  pure (Backend.x64.report obj r.2)

def checkCorpus : IO Unit := do
  let dir : System.FilePath := "tests/intake/accept"
  let cs := (← dir.readDir).filter (·.path.extension == some "c")
  if cs.isEmpty then throw (IO.userError s!"no C files in {dir}")
  let mut n := 0
  for f in cs do
    let src ← IO.FS.readFile f.path
    if (src.splitOn "#include").length > 1 then continue
    let p ← get s!"{f.path}" (parse src)
    for l in [OptLevel.O0, .O1] do
      let o := optsAt l
      let s ← get s!"{f.path}" (stages o p)
      for fn in s.lc.funcs do
        check (fn.pos.length == fn.body.size) s!"{f.path}: Lc {fn.name.name}: not one position per node"
      for (what, u) in [("linearise", s.lin), ("ssa", s.ssa), ("passes", s.opt)] do
        for fn in u.funcs do
          check fn.posAligned s!"{f.path} {reprStr l}: {what} {fn.name.name}: misaligned at {fn.posMisaligned}"
      for (what, u) in [("select", s.sel), ("prepare", s.prep)] do
        for fn in u.funcs do
          check fn.posAligned s!"{f.path} {reprStr l}: {what} {fn.name.name}: misaligned at {fn.posMisaligned}"
      match compileUnit o p, erasedObj o p with
      | .ok a, .ok b =>
        check (a.asm.print == b.asm.print) s!"{f.path} {reprStr l}: the output differs with the positions erased"
        n := n + 1
      | _, _ => throw (IO.userError s!"{f.path}: not compiled")
  if n == 0 then throw (IO.userError "no program compared")

def main : IO Unit := do
  for l in [OptLevel.O0, .O1] do
    checkFixture1 l
    checkFixture2 l
  checkFixture3
  checkCorpus

#eval main

end VerifiedCC.Compile.PosTests
