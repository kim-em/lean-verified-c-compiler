/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.StmtExpr
import VerifiedCCSpec.C.Program
import LeanCFrontend.Check.WellTyped

/-!
# The forms of a statement expression at statement position

The view `Frontend.Stmt.voidStmtExpr?` recognises three forms of an
expression statement: the bare statement expression, its conversion to
`void`, and glibc's comma with a constant converted left operand
(`view_shape`). Its symbols are its statements' (`view_refs`), and the
statements are well typed where the expression is (`view_wt`).

Owner: gnu-ext.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend

/-- The three forms of the view (`Frontend.Stmt.voidStmtExpr?`). -/
theorem view_shape {E : Ast.Expr} {body : Array Stmt} (h : Stmt.voidStmtExpr? (.expr E) = some body) :
    (∃ ty cat loc, E = .mk (.stmtExpr #[] body none) ty cat loc) ∨
    (∃ sty scat sloc cst fe ty cat loc,
      E = .mk (.conv .toVoid (.mk (.stmtExpr #[] body none) sty scat sloc) cst fe) ty cat loc) ∨
    (∃ t v zty zc zl cst fe lty lc ll sty scat sloc ty cat loc,
      E = .mk (.comma (.mk (.conv .toVoid (.mk (.sizeofType t v false) zty zc zl) cst fe) lty lc ll)
        (.mk (.stmtExpr #[] body none) sty scat sloc)) ty cat loc) := by
  have hb : ∀ {S : Ast.Expr}, Expr.voidStmtExprBody? S = some body →
      ∃ sty scat sloc, S = .mk (.stmtExpr #[] body none) sty scat sloc := by
    intro S hS
    unfold Expr.voidStmtExprBody? at hS
    split at hS
    · split at hS
      · rename_i xs b ty cat loc hc
        cases hS
        simp only [Bool.and_eq_true, Array.isEmpty_iff] at hc
        obtain ⟨rfl, -⟩ := hc
        exact ⟨_, _, _, rfl⟩
      · cases hS
    · cases hS
  unfold Stmt.voidStmtExpr? at h
  split at h
  · obtain ⟨_, _, _, he⟩ := hb h
    cases he
    simp only [Stmt.expr.injEq] at *
    subst_vars
    exact .inl ⟨_, _, _, rfl⟩
  · split at h
    · obtain ⟨_, _, _, he⟩ := hb h
      cases he
      simp only [Stmt.expr.injEq] at *
      subst_vars
      exact .inr (.inl ⟨_, _, _, _, _, _, _, _, rfl⟩)
    · cases h
  · split at h
    · obtain ⟨_, _, _, he⟩ := hb h
      cases he
      simp only [Stmt.expr.injEq] at *
      subst_vars
      exact .inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩)
    · cases h
  · cases h

/-- A statement expression at statement position refers to the symbols
its statements do. -/
theorem view_refs {e : Expr} {body : Array Stmt} (hv : Stmt.voidStmtExpr? (.expr e) = some body) :
    C.exprRefs e = C.stmtArrRefs body := by
  rcases view_shape hv with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;>
  simp [C.exprRefs, C.nodeRefs, C.optRefs]

/-- The statements of a well-typed statement expression at statement
position are well typed, in the environment it enters. -/
theorem view_wt {Γ : Check.Env} {e : Expr} {body : Array Stmt} (he : Check.ExprWT Γ e)
    (hv : Stmt.voidStmtExpr? (.expr e) = some body) : Check.StmtsWT (Γ.enterStmtExpr #[] body) body.toList := by
  rcases view_shape hv with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · cases he; assumption
  · cases he with
    | conv _ _ _ _ hx => cases hx; assumption
  · cases he with
    | comma _ _ _ hr => cases hr; assumption

end VerifiedCC.Proof.Lower
