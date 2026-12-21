/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Code
import VerifiedCC.Proof.StmtExprView

/-!
# No lowered expression is a statement expression at statement position

The expression lowering has no statement-expression node (`LowRAt`), so an
expression statement lowered as an expression is not of the view's forms
(`lowR_view_none`).

Owner: gnu-ext.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

section
variable {X : ECtx}

theorem not_lowR_stmtExpr {fl xs body v ty cat loc n code r n'} :
    ¬ LowRAt X fl (.mk (.stmtExpr xs body v) ty cat loc) n code r n' := by
  intro h; cases h; simp_all [Frontend.Slice.memcpyLen?]

theorem not_lowR_convSE {fl xs body v sty scat sloc cst fe rp ty cat loc n code r n'} :
    ¬ LowRAt X fl (.mk (.conv .toVoid (.mk (.stmtExpr xs body v) sty scat sloc) cst fe rp) ty cat loc) n code r n' := by
  intro h
  cases h
  all_goals first | exact not_lowR_stmtExpr ‹_› | simp_all [Frontend.Slice.memcpyLen?]

theorem not_lowR_commaSE {fl Lc xs body v sty scat sloc ty cat loc n code r n'} :
    ¬ LowRAt X fl (.mk (.comma Lc (.mk (.stmtExpr xs body v) sty scat sloc)) ty cat loc) n code r n' := by
  intro h
  cases h
  all_goals first | exact not_lowR_stmtExpr ‹_› | simp_all [Frontend.Slice.memcpyLen?]

/-- An expression with a lowering is not a statement expression at
statement position. -/
theorem lowR_view_none {fl e n code r n'} (h : LowRAt X fl e n code r n') :
    Frontend.Stmt.voidStmtExpr? (.expr e) = none := by
  cases hv : Frontend.Stmt.voidStmtExpr? (.expr e) with
  | none => rfl
  | some body =>
    exfalso
    rcases view_shape hv with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
    · exact not_lowR_stmtExpr h
    · exact not_lowR_convSE h
    · exact not_lowR_commaSE h

end

end VerifiedCC.Proof.Lower
