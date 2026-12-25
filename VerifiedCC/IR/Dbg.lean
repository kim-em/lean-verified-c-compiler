/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.IR.Types
import LeanCFrontend.Ast.Expr

/-!
# The variable table and the scope tree (milestone 11, D2b1a)

docs/design/DEBUG-LOCATIONS.md sections 4 (*Scopes*) and 6. Each lowered
function (`Lc.Func.dbg`) carries, beside its code, what D2's validator
and producer need to name its variables: a row per named automatic
object, by slot, and the tree of its blocks. Like the positions
(`IR/Pos.lean`), these are annotations that no semantics reads; the main
theorems are about the compiled code, whatever they say.

Points are the nodes of the lowered body in pre-order (`Lc.Stmt.size` of
them, as `Lc.Func.pos` counts them). That is the lowered tree's order,
not always the source's (a `for`'s step follows its body), but a block's
nodes are a contiguous range, and its statements' nodes are in their
order:

* a **scope** is a `Stmt.block` occurrence of the body (C17 6.8.2), as
  the half-open range `[lo, hi)` of the nodes of its lowering (a
  `Lc.Stmt.scope`), with the scope it is nested in;
* a **row** is a named object (an unnamed one, whose `source` is empty, a
  compound literal or a GNU range designator's temporary, has none), with its slot, its C identifier, its declarator's
  position, its type, and either `param` (a formal parameter, a child of
  the subprogram, visible in the whole body) or the scope it is declared
  in and the node of its declaration point (`Stmt.init`, C17 6.8p3);
* a row is **visible** at node `n` (`DbgInfo.visible`) when `n` lies
  from its declaration point to the end of its scope (C17 6.2.1p4, p7:
  the scope begins just after the completion of the declarator; in this
  slice the declaration point, the `Stmt.init` node, holds the
  initialiser, which already sees the object, and no code of the
  declarator itself).

Visibility changes only at declaration points and block ends, which are
statement boundaries, so it is the same at every point of one full
expression.
-/

namespace VerifiedCC.IR

/-- A scope: a block of the body, the nodes `[lo, hi)` of its lowering,
in the scope `parent` (an index into `DbgInfo.scopes`), or at the
function's top (`none`). -/
structure ScopeInfo where
  parent : Option Nat := none
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr, Inhabited, BEq

/-- A named automatic object's row. A parameter has `param`; a
block-scope object its `scope` and its declaration point `decl`, both
`none` when the lowered body has no node of it (it is then visible
nowhere). -/
structure VarInfo where
  /-- The C identifier, in the frontend's spelling (`LocalVar.source`:
  universal character names decoded, C17 6.4.3). -/
  source : String
  /-- The declarator's position (`LocalVar.loc`). -/
  loc : LeanCFrontend.SrcPos
  /-- The declared type (`LocalVar.type`). -/
  type : LeanCFrontend.Ast.QualType
  param : Bool
  scope : Option Nat := none
  decl : Option Nat := none
  deriving Repr, Inhabited, BEq

/-- The variable table: a row per named object, by slot. -/
abbrev VarTable := List (SlotId × VarInfo)

/-- A function's variable table and scope tree. -/
structure DbgInfo where
  scopes : List ScopeInfo := []
  vars : VarTable := []
  deriving Repr, Inhabited, BEq

/-- Whether the row `v` is visible at node `n` of a body of `size` nodes:
a parameter everywhere, a block-scope object from its declaration point
to the end of its scope. -/
def DbgInfo.visible (d : DbgInfo) (size : Nat) (v : VarInfo) (n : Nat) : Bool :=
  if v.param then n < size
  else match v.scope.bind (d.scopes[·]?), v.decl with
    | some s, some k => k ≤ n && n < s.hi
    | _, _ => false

end VerifiedCC.IR
