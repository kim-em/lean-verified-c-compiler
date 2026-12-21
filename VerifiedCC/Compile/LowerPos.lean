/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Lc
import LeanCFrontend.Ast.Program
import VerifiedCCSpec.Frontend.StmtExpr

/-!
# The positions of a lowered body (`Lc.Func.pos`)

Milestone 11, D1b1 (`IR/Pos.lean`). `sitePos d s b` gives every node of
`b`, the lowering of the function body `s` (`Lower.stmt`), a presumed
position, in pre-order (`Lc.Stmt.size` of them). It walks `s` and `b`
together, following the shapes `Lower.stmt` gives each statement:

* the code of a full expression (an expression statement, a condition,
  a controlling expression, a returned value, an initialiser's first
  value) has that expression's position, every node of it (an
  initialisation with no stored value, a string literal's, has its
  object's declarator position);
* the nodes a statement adds around its parts (the `seq`, `ite`, `loop`
  and `block` of an `if` or a loop, the `switch`) have the statement's
  position: its expression's (the condition, for a `for` its condition,
  else its step); the block the frontend wraps a `for` with a first
  clause in (its scope, C17 6.8.5p5) and a block's statement-list spine
  have the enclosing position;
* a statement with no expression (`break`, `continue`, `goto`, a bare
  `return`, `;`, a block, a label) has the position of the nearest
  enclosing statement that has one, or the definition's `d` (until D1b4);
  a `for` with only a first clause has its first clause's (`stmtEnc`).

The lowering itself is not changed: this is a separate function of its
input and output. Where `b` is not of the shape this walk expects (a
lowering this walk has not been taught: an unknown pattern, or a part
whose positions are not as many as its nodes), the whole subtree takes
the enclosing position (`fit`), so the result always has one position
per node (`sitePos_length`), and only its precision depends on the
shapes. The walk matches constructors and counts, not meaning: that an
`ite`'s first arm is the `then` arm, say, is `Lower.stmt`'s order, which
a lowering that swapped the arms would break unseen.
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

/-- The declaration positions of a function's automatic objects, by name. -/
abbrev Vars := List (String × LinePos)

/-- The position of the initialisation of `x`: that of its first stored
value, else (a string literal's steps, or only zeroing, carry no
position) that of the object's declarator. -/
def initPos? (vars : Vars) (x : String) (steps : Array InitStep) : Option LinePos :=
  (steps.toList.findSome? fun | .store _ v => some (posOf v) | _ => none).orElse fun _ => vars.lookup x

/-- The position of a `for` statement: its condition's, else its step's. -/
def forPos (enc : LinePos) (c step : Option Expr) : LinePos :=
  match c, step with
  | some c, _ => posOf c
  | none, some e => posOf e
  | none, none => enc

/-- The position a statement of a block has as an expression first
clause (the frontend puts the first clause just before its `for`, in
the loop's own block). -/
def clausePos : Stmt → Option LinePos
  | .expr e => some (posOf e)
  | _ => none

/-- The position of a `for`'s first clause, from the statements before
the loop in its block, `before` (latest first), which are all the
clause's: a declaration's is its first object's initialisation's (the
objects come in source order, before the temporaries the frontend
hoists out of their initialisers, which may come first in the block),
else (an object with no initialisation statement, a variable length
array) that object's declarator's; an expression's, its statement's. -/
def clauseOf (vars : Vars) (before : List Stmt) : ForInit → Option LinePos
  | .decl objs =>
    objs[0]?.bind fun x => (before.findSome? fun
      | .init y steps => if y == x then initPos? vars y steps else none
      | _ => none).orElse fun _ => vars.lookup x
  | _ => before.reverse.findSome? clausePos

/-- The enclosing position a statement of a block sees, `before` being
the statements before it in the block, latest first: a `for` with a
first clause and neither a condition nor a step has its first clause's
(`clauseOf`). -/
def stmtEnc (vars : Vars) (enc : LinePos) (before : List Stmt) : Stmt → LinePos
  | .for none none _ .none => enc
  | .for none none _ ini => (clauseOf vars before ini).getD enc
  | _ => enc

mutual
/-- The positions of `b`, the lowering of statement `s` in the nearest
enclosing statement with an expression at `enc`, in pre-order (before
`fit`). -/
def walk (vars : Vars) (enc : LinePos) : Stmt → Lc.Stmt → List LinePos
  -- A statement expression at statement position is lowered to its
  -- statements (`Lower.stmt`), each at its own position.
  | .expr e, b =>
    match _h : VerifiedCC.Frontend.Stmt.voidStmtExpr? (.expr e) with
    | some body => walkArr vars (posOf e) body b
    | none => fill (posOf e) b
  | .init x steps, b => fill ((initPos? vars x steps).getD enc) b
  | .block _ body, .scope _ b => enc :: walkArr vars enc body b
  | .ite c t e, .seq sc (.ite _ bt be) =>
    let p := posOf c
    p :: fill p sc ++ p :: (fit p bt (walk vars p t bt) ++ fit p be (walk vars p e be))
  | .while c body, .loop (.seq test (.block b)) =>
    let p := posOf c
    p :: p :: fill p test ++ p :: fit p b (walk vars p body b)
  | .doWhile body c, .loop (.seq (.block b) test) =>
    let p := posOf c
    p :: p :: (p :: fit p b (walk vars p body b)) ++ fill p test
  | .for c step body _, .loop (.seq test (.seq (.block b) st)) =>
    let p := forPos enc c step
    let pc := (c.map posOf).getD p
    let ps := (step.map posOf).getD p
    p :: p :: fill pc test ++ p :: (p :: fit p b (walk vars p body b)) ++ fill ps st
  | .ret (some e), b => fill (posOf e) b
  | .switch e body, .seq sc (.switch _ b) =>
    let p := posOf e
    p :: fill p sc ++ p :: fit p b (walk vars p body b)
  | .case _ _ t, .case _ _ _ b => enc :: fit enc b (walk vars enc t b)
  | .default t, .dflt _ b => enc :: fit enc b (walk vars enc t b)
  | .label _ t, .label _ b => enc :: fit enc b (walk vars enc t b)
  | _, b => fill enc b
  termination_by s => sizeOf s
  decreasing_by all_goals first | exact VerifiedCC.Frontend.Stmt.voidStmtExpr?_sizeOf _h | decreasing_tactic

/-- The positions of `seqList` of the lowerings of `ss` (`Lower.stmts`). -/
def walkArr (vars : Vars) (enc : LinePos) : Array Stmt → Lc.Stmt → List LinePos
  | ⟨ss⟩, b => walkList vars enc [] ss b
  termination_by ss => sizeOf ss

/-- As `Lower.seqList`: none is `skip`, one is itself, more a `seq`.
`before` is the statements before, latest first (`stmtEnc`).
Each case has one position per node of `b` when its parts do, so the
rest of the list needs no `fit` (which would measure each suffix again). -/
def walkList (vars : Vars) (enc : LinePos) (before : List Stmt) : List Stmt → Lc.Stmt → List LinePos
  | [], b => fill enc b
  | [s], b =>
    let e := stmtEnc vars enc before s
    fit e b (walk vars e s b)
  | s :: ss, .seq a r =>
    let e := stmtEnc vars enc before s
    enc :: (fit e a (walk vars e s a) ++ walkList vars enc (s :: before) ss r)
  | _, b => fill enc b
  termination_by ss => sizeOf ss
end

/-- The declaration positions of a function body's objects. -/
def varsOf (body : FunctionBody) : Vars :=
  (body.params.toList.map (·.var) ++ body.locals.toList).map fun v => (v.name, LinePos.ofFrontend v.loc)

/-- **The positions of a lowered body** `b` of the function body `s`,
whose definition is at `d`: one per node of `b`, in pre-order. -/
def sitePos (d : LinePos) (s : FunctionBody) (b : Lc.Stmt) : List LinePos :=
  fit d b (walk (varsOf s) d s.body b)

theorem sitePos_length (d : LinePos) (s : FunctionBody) (b : Lc.Stmt) : (sitePos d s b).length = b.size :=
  fit_length d b _

/-- The position of a function's definition: its defining declaration's
(the last `DeclLoc` with status `definition`: a GNU inline-only
body before it is replaced by the definition that follows, whose body
the frontend keeps), else the function's own (`FunctionDecl.loc`). It is
the declarator's position, which is not always GCC's prologue line (GCC
11.5 gives the prologue the opening brace's line, which can differ). -/
def defPos (f : FunctionDecl) : LinePos :=
  LinePos.ofFrontend ((f.declLocs.toList.reverse.find? (·.status == .definition)).map (·.loc) |>.getD f.loc)

end VerifiedCC.Compile.LowerPos
