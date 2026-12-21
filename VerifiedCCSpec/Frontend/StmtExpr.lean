/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import LeanCFrontend.Ast.Program

/-!
# Statement expressions at statement position

The intake admits a GNU statement expression `({ ... })` (GCC's manual,
*Statement Exprs*; docs/C-SEMANTICS.md, *Statement expressions*) in one
place only: as the whole of an expression statement whose value is
discarded, with no value of its own and no objects. `Stmt.voidStmtExpr?`
is the one view of that place: every walk of the intake over statements
(`Slice.checkStmt`, `Slice.compStmt`, `Slice.d72Stmt`,
`Slice.Stmt.addrLocals`, `Bounds.checkStmt`, `Scoped`'s `scS`,
`Typed.stmt`, `Typed.stmtScoped`) asks it at an expression statement,
and walks the statements it gives as statements of the function, where
the expression walks see a `stmtExpr` node, which they either refuse
(`Slice.ExprNode.forbidden?`) or skip.

The three expression statements it recognises are the forms the pinned
frontend gives a statement expression whose value is discarded:

* `({ ... });`, the node itself;
* `(void)({ ... });`, the node under a conversion to `void`;
* `((void) sizeof(...), ({ ... }));`, glibc's `assert` in a GNU dialect
  (`<assert.h>`: `((void) sizeof ((expr) ? 1 : 0), __extension__ ({ if
  (expr) ; else __assert_fail (...); }))`; the frontend folds the
  `sizeof` to a `sizeofType` node, its operand's type and size), a comma
  whose left operand is that constant converted to `void`.

In each, the statement expression has no objects (`locals` empty), no
value (its last block item is not an expression statement, so the
frontend gives `none`, and GCC the type `void`: `Step.stmtExprVoid`),
and the type `void`, as have the conversion and the comma. Its value
fills a hole whose only use is to be discarded: so the expression
statement runs as its statements do (`Step.stmtExprS`, the statements,
`Step.stmtExprVoid`; for the comma, the constant's evaluation first,
which reads nothing and cannot fail: `Red.sizeofType`).

What may be in the statements is `seStmtOk`'s (`Slice.checkStmt`'s
`slice.stmt-expr` refusals, and `Typed.stmt`).
-/

namespace VerifiedCC.Frontend

open LeanCFrontend LeanCFrontend.Ast

/-- The type `void`, with any qualifiers. -/
def isVoidQ (q : QualType) : Bool :=
  match q.ty with
  | .void => true
  | _ => false

/-- A statement expression with no objects, no value and the type
`void`: its statements. -/
def Expr.voidStmtExprBody? : Expr → Option (Array Stmt)
  | .mk (.stmtExpr xs body none) ty _ _ => if xs.isEmpty && isVoidQ ty then some body else none
  | _ => none

/-- **The statement-position view of a statement expression**: the
statements of the statement expression that the expression statement
`s` is (see the module documentation for the three forms), if it is
one. -/
def Stmt.voidStmtExpr? : Stmt → Option (Array Stmt)
  | .expr e@(.mk (.stmtExpr _ _ _) _ _ _) => Expr.voidStmtExprBody? e
  | .expr (.mk (.conv .toVoid e@(.mk (.stmtExpr _ _ _) _ _ _) _ _ _) ty _ _) =>
    if isVoidQ ty then Expr.voidStmtExprBody? e else none
  | .expr (.mk (.comma (.mk (.conv .toVoid (.mk (.sizeofType _ _ false) _ _ _) _ _ _) lty _ _)
      e@(.mk (.stmtExpr _ _ _) _ _ _)) ty _ _) =>
    if isVoidQ lty && isVoidQ ty then Expr.voidStmtExprBody? e else none
  | _ => none

theorem Expr.voidStmtExprBody?_sizeOf {e : Expr} {body : Array Stmt}
    (h : Expr.voidStmtExprBody? e = some body) : sizeOf body < sizeOf e := by
  unfold Expr.voidStmtExprBody? at h
  split at h
  · split at h
    · cases h; simp only [Expr.mk.sizeOf_spec, ExprNode.stmtExpr.sizeOf_spec]; omega
    · cases h
  · cases h

/-- The statements the view gives are smaller than the statement: what
the walks that use it recurse on (`termination_by`). -/
theorem Stmt.voidStmtExpr?_sizeOf {s : Stmt} {body : Array Stmt} (h : Stmt.voidStmtExpr? s = some body) :
    sizeOf body < sizeOf s := by
  unfold Stmt.voidStmtExpr? at h
  split at h
  · have := Expr.voidStmtExprBody?_sizeOf h
    simp only [Stmt.expr.sizeOf_spec]; omega
  · split at h
    · have := Expr.voidStmtExprBody?_sizeOf h
      simp only [Stmt.expr.sizeOf_spec, Expr.mk.sizeOf_spec, ExprNode.conv.sizeOf_spec] at this ⊢; omega
    · cases h
  · split at h
    · have := Expr.voidStmtExprBody?_sizeOf h
      simp only [Stmt.expr.sizeOf_spec, Expr.mk.sizeOf_spec, ExprNode.comma.sizeOf_spec] at this ⊢; omega
    · cases h
  · cases h

/-- The size of an array, through its list. -/
theorem array_sizeOf_eq {α : Type} [SizeOf α] (a : Array α) : sizeOf a = 1 + sizeOf a.toList := by
  cases a; simp

/-- Its statements, as a list, are smaller than the statement. -/
theorem Stmt.voidStmtExpr?_sizeOf_toList {s : Stmt} {body : Array Stmt} (h : Stmt.voidStmtExpr? s = some body) :
    sizeOf body.toList < sizeOf s := by
  have := Stmt.voidStmtExpr?_sizeOf h
  obtain ⟨ss⟩ := body
  simp only [Array.mk.sizeOf_spec] at this; show sizeOf ss < _; omega

mutual
/-- The statements a statement expression at statement position
(`Stmt.voidStmtExpr?`) may have: expression statements (another such
statement expression among them), null statements, blocks with no
objects, `if` and the loops. No label (`case` and `default` included,
so no `switch`), no jump (`goto`, `break`, `continue`, `return`), no
declaration, so that none of its statements is the target or the source
of a jump into or out of it, and it allocates no object (C-SEMANTICS,
*Statement expressions*). The rest of what its statements may be is
`Slice.checkStmt`'s, as for any statement. -/
def seStmtOk : Stmt → Bool
  | .expr _ | .null => true
  | .block xs body => xs.isEmpty && seStmtsOk body
  | .ite _ t e => seStmtOk t && seStmtOk e
  | .while _ b | .doWhile b _ | .for _ _ b _ => seStmtOk b
  | .init .. | .switch .. | .case .. | .default _ | .label .. | .goto _ | .computedGoto _ | .break | .continue
  | .ret _ | .vlaBound .. | .vlaAlloc .. | .vlaFree _ | .vlaExit .. | .vmDecl _ | .vmStatic .. | .asm ..
  | .pragma _ => false

def seStmtsOk : Array Stmt → Bool
  | ⟨ss⟩ => seStmtListOk ss

def seStmtListOk : List Stmt → Bool
  | [] => true
  | s :: ss => seStmtOk s && seStmtListOk ss
end

end VerifiedCC.Frontend
