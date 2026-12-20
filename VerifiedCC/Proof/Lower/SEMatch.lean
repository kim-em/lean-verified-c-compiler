/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CatchUp
import VerifiedCC.Proof.Lower.SEStep

/-!
# Statement expressions against the expression match

A state of the prelude of a statement expression at statement position
(`Progress.SEPre`) is never matched against lowered expression code
(`MRAt`): the lowering has no statement-expression node (`LowRAt`). The
state of its postlude (`SEPost`) is: it evaluates to `void`, with no
change of memory (`sePost_cu`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress

section
variable {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

theorem not_lowR_stmtExpr {fl xs body v ty cat loc n code r n'} :
    ¬ LowRAt X fl (.mk (.stmtExpr xs body v) ty cat loc) n code r n' := by
  intro h; cases h; simp_all [Frontend.Slice.memcpyLen?]

theorem not_lowR_convSE {fl xs body v sty scat sloc cst fe ty cat loc n code r n'} :
    ¬ LowRAt X fl (.mk (.conv .toVoid (.mk (.stmtExpr xs body v) sty scat sloc) cst fe) ty cat loc) n code r n' := by
  intro h
  cases h
  all_goals first | exact not_lowR_stmtExpr ‹_› | simp_all [Frontend.Slice.memcpyLen?]

theorem not_lowR_commaSE {fl Lc xs body v sty scat sloc ty cat loc n code r n'} :
    ¬ LowRAt X fl (.mk (.comma Lc (.mk (.stmtExpr xs body v) sty scat sloc)) ty cat loc) n code r n' := by
  intro h
  cases h
  all_goals first | exact not_lowR_stmtExpr ‹_› | simp_all [Frontend.Slice.memcpyLen?]

theorem not_MR_srcSE {fl xs body v ty cat loc n code r n'} :
    ¬ MRAt X G ρ m fl (.src (.mk (.stmtExpr xs body v) ty cat loc)) n code r n' := by
  intro h; cases h; exact not_lowR_stmtExpr ‹_›

/-- No prelude state of a statement expression at statement position
matches lowered expression code. -/
theorem not_MR_sePre {E : Ast.Expr} {body : Array Stmt} {e fl n code r n'} (hp : SEPre E e)
    (hv : Frontend.Stmt.voidStmtExpr? (.expr E) = some body) : ¬ MRAt X G ρ m fl e n code r n' := by
  intro hm
  rcases view_shape hv with ⟨ty, cat, loc, rfl⟩ | ⟨sty, scat, sloc, cst, fe, ty, cat, loc, rfl⟩ |
    ⟨t, v, zty, zc, zl, cst, fe, lty, lc, ll, sty, scat, sloc, ty, cat, loc, rfl⟩ <;>
  cases hp <;> cases hm
  all_goals first
    | exact not_lowR_stmtExpr ‹_›
    | exact not_lowR_convSE ‹_›
    | exact not_lowR_commaSE ‹_›
    | exact not_MR_srcSE ‹_›
    | simp_all

/-- The postlude state of a statement expression at statement position,
matched against lowered code with nothing left to run, evaluates to its
value with no change of memory. -/
theorem sePost_cu {L : C.Linked} {a : C.Act} {e fl n code r n'} (hp : SEPost e)
    (hm : MRAt X G ρ m fl e n code r n') (hc : code = []) : CU L a G ρ e m r := by
  cases hp with
  | conv =>
    cases hm
    all_goals try simp_all
    exact .inl ⟨.void, [], .single (RStep.red (C.Red.conv .toVoid) rfl), .inl rfl⟩
  | comma =>
    cases hm
    all_goals try simp_all
    rename_i hk
    cases hk
    all_goals try simp_all
    rename_i hv _ _
    obtain ⟨g, hg⟩ := tmpFp_exists (L.comps a.unit) _
    exact .inl ⟨.void, _, .single (RStep.red (C.Red.valR (.inr ⟨_, _, rfl⟩) hg) rfl), hv⟩

end

end VerifiedCC.Proof.Lower
