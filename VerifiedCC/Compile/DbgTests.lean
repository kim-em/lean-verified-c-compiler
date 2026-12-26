/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Compile.PosTests

/-!
# Tests of the variable table and scope tree (M11 D2b1a, `IR/Dbg.lean`)

A C source with known lines, through the frontend and lowering
(`Lc.Func.dbg`, `LowerDbg.tables`):

* every named object has a row by its slot, a parameter with `param`
  (an unnamed object, a compound literal or a GNU range designator's
  temporary, has none: this fixture has no such object, and
  `tables_named` is the check of that case);
* each `Stmt.block` is a scope, in pre-order, nested in its enclosing
  one: the body, an inner block, a `for`'s own block (C17 6.8.5p5) and
  its body;
* the rows' slots, declarator lines and types (against the slots'),
  each scope strictly inside its parent, and a declaration point for
  every block-scope row;
* visibility (`DbgInfo.visible`) at the nodes of known lines: in
  `int x = 1; { use(x); int x = 2; use(x); }`, the inner `x` is not
  visible at the first `use` and is at the second, where the outer one
  is too (which declaration a name finds is the DIEs' nesting, not
  visibility); the inner `x` from its declaration node (not the node
  before) to its block's last node (not past it); a `for`'s object at
  its condition and step, the body's object not at the step (whose
  nodes follow the body), and neither after the loop; a parameter
  everywhere.

(In `PosCorpusTests`, over the intake's accepted programs that have no
preprocessor directive, `dbgCheck`: the scopes are exactly the body's
`scope` nodes, counted independently, and the walk's raw output had
the same scopes and declaration points (nothing normalised away); the
rows are exactly the named objects' slots, with their fields; and every
object initialised at statement level has a declaration point.)

The checks run when this file is elaborated (`run_tac`).
-/

namespace VerifiedCC.Compile.DbgTests

open VerifiedCC.IR VerifiedCC.Compile.PosTests

def src : String :=
"int use(int v);
int f(int p) {
  int x = 1;
  {
    use(x);
    int x = 2;
    use(x);
  }
  for (int i = 0; i < 3; i++) {
    int y = i;
    use(y);
  }
  return x;
}
"

/-- The first node of `f` at line `l`. -/
def nodeAt (f : Lc.Func) (l : Nat) : IO Nat :=
  match f.pos.findIdx? (·.line == l) with
  | some n => pure n
  | none => throw (IO.userError s!"no node at line {l}")

/-- The rows of `f` with identifier `x`, in slot order. -/
def rowsNamed (f : Lc.Func) (x : String) : List VarInfo := (f.dbg.vars.filter (·.2.source == x)).map (·.2)

def vis (f : Lc.Func) (v : VarInfo) (n : Nat) : Bool := f.dbg.visible f.body.size v n

theorem dbg_tables : True := by
  run_tac (do
    let p ← get "parse" (parse src)
    let s ← get "stages" (stages (optsAt .O0) p)
    let f ← lcFn s.lc "f"
    -- The rows: p, the two x's, i, y, one per slot.
    check (f.dbg.vars.map (·.2.source) == ["p", "x", "x", "i", "y"])
      s!"rows: {reprStr (f.dbg.vars.map (·.2.source))}"
    check (f.slots.length == 5) s!"slots: {f.slots.length}"
    check (f.dbg.vars.map (·.1) == [0, 1, 2, 3, 4]) s!"row slots: {reprStr (f.dbg.vars.map (·.1))}"
    check (f.dbg.vars.map (·.2.loc.line) == [2, 3, 6, 9, 10]) "row declarator lines"
    check (f.dbg.vars.all fun (i, v) => (f.slots[i]?.map (·.type)) == some v.type) "row types are their slots'"
    check (f.dbg.vars.map (·.2.param) == [true, false, false, false, false]) "param flags"
    -- The scopes: the body, the inner block, the for's own block, its body.
    check (f.dbg.scopes.map (·.parent) == [none, some 0, some 0, some 2]) s!"scopes: {reprStr f.dbg.scopes}"
    check (f.dbg.scopes.all fun sc => sc.lo < sc.hi && sc.hi ≤ f.body.size) "scope ranges"
    for (sc, i) in f.dbg.scopes.zipIdx do
      if let some q := sc.parent then
        let some ps := f.dbg.scopes[q]? | throw (IO.userError "no parent")
        check (q < i && ps.lo < sc.lo && sc.hi ≤ ps.hi) s!"scope {i} not strictly in its parent"
    check (f.dbg.vars.all fun (_, v) => v.param || (v.decl.isSome && v.scope.isSome)) "a row without a declaration point"
    -- Visibility.
    let [xo, xi] := rowsNamed f "x" | throw (IO.userError "two x rows")
    let [pr] := rowsNamed f "p" | throw (IO.userError "one p row")
    let [ir] := rowsNamed f "i" | throw (IO.userError "one i row")
    let use1 ← nodeAt f 5
    let use2 ← nodeAt f 7
    let useY ← nodeAt f 11
    let useQ ← nodeAt f 13
    let [yr] := rowsNamed f "y" | throw (IO.userError "one y row")
    -- The inner x's declaration point is the node of its line, and its
    -- visibility runs to its block's last node.
    let d6 ← nodeAt f 6
    let some inner := f.dbg.scopes[1]? | throw (IO.userError "no inner scope")
    check (xi.decl == some d6 && xi.scope == some 1) s!"inner x: {reprStr xi}"
    check (vis f xi d6 && !vis f xi (d6 - 1) && vis f xi (inner.hi - 1) && !vis f xi inner.hi) "inner x at its bounds"
    -- y is in the for body's block (3), and not visible at the step,
    -- whose nodes follow the body; i is visible at the condition and
    -- the step (every node of line 9 after its declaration point).
    let some fb := f.dbg.scopes[3]? | throw (IO.userError "no for body scope")
    check (yr.scope == some 3) s!"y: {reprStr yr}"
    let l9 := (f.pos.zipIdx.filter (·.1.line == 9)).map (·.2)
    let some id := ir.decl | throw (IO.userError "i: no declaration point")
    check (l9.any (· ≥ fb.hi) && l9.all fun n => n < fb.hi || !vis f yr n) "y at the step"
    check (l9.all fun n => n < id || vis f ir n) "i at the condition and the step"
    check (vis f xo use1 && !vis f xi use1) "the first use sees only the outer x"
    check (vis f xo use2 && vis f xi use2) "the second use: both x's visible"
    check (vis f ir useY && !vis f ir useQ) "i: visible in the loop's body, not after"
    check (!vis f xi useQ) "the inner x is not visible after its block"
    check (vis f pr 0 && vis f pr use1 && vis f pr useQ && !vis f pr f.body.size) "p: visible in the whole body"
    : IO Unit)
  trivial

end VerifiedCC.Compile.DbgTests
