/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc
import LeanCFrontend.Ast.Program

/-!
# The positions of a lowered body (`Lc.Func.pos`)

Milestone 11, D1b1 (`IR/Pos.lean`). `sitePos d s b` gives every node of
`b`, the lowering of the function body `s` (`Lower.stmt`), a presumed
position, in pre-order (`Lc.Stmt.size` of them). It walks `s` and `b`
together, following the shapes `Lower.stmt` gives each statement:

* the code of a full expression (an expression statement, a condition,
  a controlling expression, a returned value, an initialiser's first
  value) has that expression's position, every node of it;
* the nodes a statement adds around its parts (the `seq`, `ite`, `loop`
  and `block` of an `if` or a loop, the `switch`) have the statement's
  position: its expression's (the condition, for a `for` its condition,
  else its step);
* a statement with no expression (`break`, `continue`, `goto`, a bare
  `return`, `;`, a block, a label) has the position of the nearest
  enclosing statement that has one, or the definition's `d` (until D1b4).

The lowering itself is not changed: this is a separate function of its
input and output. Where `b` is not of the shape this walk expects (a
lowering this walk has not been taught), the whole subtree takes the
enclosing position (`fit`), so the result always has one position per
node (`sitePos_length`), and only its precision depends on the shapes.
-/

namespace VerifiedCC.Compile.LowerPos

open LeanCFrontend.Ast VerifiedCC.IR

/-- The presumed position of an expression. -/
def posOf (e : Expr) : LinePos := LinePos.ofFrontend e.loc

/-- Every node of `b` at `p`. -/
def fill (p : LinePos) (b : Lc.Stmt) : List LinePos := List.replicate b.size p

/-- `l` if it has one position per node of `b`, else every node at `p`. -/
def fit (p : LinePos) (b : Lc.Stmt) (l : List LinePos) : List LinePos :=
  if l.length = b.size then l else fill p b

theorem fill_length (p : LinePos) (b : Lc.Stmt) : (fill p b).length = b.size := by simp [fill]

theorem fit_length (p : LinePos) (b : Lc.Stmt) (l : List LinePos) : (fit p b l).length = b.size := by
  unfold fit; split
  · assumption
  · exact fill_length p b

/-- The position of an initialisation: that of its first stored value. -/
def initPos (enc : LinePos) (steps : Array InitStep) : LinePos :=
  (steps.toList.findSome? fun | .store _ v => some (posOf v) | _ => none).getD enc

/-- The position of a `for` statement: its condition's, else its step's. -/
def forPos (enc : LinePos) (c step : Option Expr) : LinePos :=
  match c, step with
  | some c, _ => posOf c
  | none, some e => posOf e
  | none, none => enc

mutual
/-- The positions of `b`, the lowering of statement `s` in the nearest
enclosing statement with an expression at `enc`, in pre-order (before
`fit`). -/
def walk (enc : LinePos) : Stmt → Lc.Stmt → List LinePos
  | .expr e, b => fill (posOf e) b
  | .init _ steps, b => fill (initPos enc steps) b
  | .block _ body, .scope _ b => enc :: walkArr enc body b
  | .ite c t e, .seq sc (.ite _ bt be) =>
    let p := posOf c
    p :: fill p sc ++ p :: (fit p bt (walk p t bt) ++ fit p be (walk p e be))
  | .while c body, .loop (.seq test (.block b)) =>
    let p := posOf c
    p :: p :: fill p test ++ p :: fit p b (walk p body b)
  | .doWhile body c, .loop (.seq (.block b) test) =>
    let p := posOf c
    p :: p :: (p :: fit p b (walk p body b)) ++ fill p test
  | .for c step body _, .loop (.seq test (.seq (.block b) st)) =>
    let p := forPos enc c step
    let pc := (c.map posOf).getD p
    let ps := (step.map posOf).getD p
    p :: p :: fill pc test ++ p :: (p :: fit p b (walk p body b)) ++ fill ps st
  | .ret (some e), b => fill (posOf e) b
  | .switch e body, .seq sc (.switch _ b) =>
    let p := posOf e
    p :: fill p sc ++ p :: fit p b (walk p body b)
  | .case _ _ t, .case _ _ _ b => enc :: fit enc b (walk enc t b)
  | .default t, .dflt _ b => enc :: fit enc b (walk enc t b)
  | .label _ t, .label _ b => enc :: fit enc b (walk enc t b)
  | _, b => fill enc b

/-- The positions of `seqList` of the lowerings of `ss` (`Lower.stmts`). -/
def walkArr (enc : LinePos) : Array Stmt → Lc.Stmt → List LinePos
  | ⟨ss⟩, b => walkList enc ss b

/-- As `Lower.seqList`: none is `skip`, one is itself, more a `seq`. -/
def walkList (enc : LinePos) : List Stmt → Lc.Stmt → List LinePos
  | [], b => fill enc b
  | [s], b => fit enc b (walk enc s b)
  | s :: ss, .seq a r => enc :: (fit enc a (walk enc s a) ++ fit enc r (walkList enc ss r))
  | _, b => fill enc b
end

/-- **The positions of a lowered body** `b` of the function body `s`,
whose definition is at `d`: one per node of `b`, in pre-order. -/
def sitePos (d : LinePos) (s : Stmt) (b : Lc.Stmt) : List LinePos := fit d b (walk d s b)

theorem sitePos_length (d : LinePos) (s : Stmt) (b : Lc.Stmt) : (sitePos d s b).length = b.size :=
  fit_length d b _

/-- The position of a function's definition: its defining declaration's
(`DeclLoc` with status `definition`), as GCC gives a prologue, else the
function's own (`FunctionDecl.loc`, which may be an earlier prototype's). -/
def defPos (f : FunctionDecl) : LinePos :=
  LinePos.ofFrontend ((f.declLocs.find? (·.status == .definition)).map (·.loc) |>.getD f.loc)

end VerifiedCC.Compile.LowerPos
