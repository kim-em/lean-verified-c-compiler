/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CatchUp
import VerifiedCC.Proof.Lower.SEStep
import VerifiedCC.Proof.Lower.SELow
import VerifiedCC.Proof.Progress.StmtExpr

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

theorem not_MR_srcSE {fl xs body v ty cat loc n code r n'} :
    ¬ MRAt X G ρ m fl (.src (.mk (.stmtExpr xs body v) ty cat loc)) n code r n' := by
  intro h; cases h; exact not_lowR_stmtExpr ‹_›

/-- No prelude state of a statement expression at statement position
matches lowered expression code. -/
theorem not_MR_sePre {E : Ast.Expr} {body : Array Stmt} {e fl n code r n'} (hp : SEPre E e)
    (hv : Frontend.Stmt.voidStmtExpr? (.expr E) = some body) : ¬ MRAt X G ρ m fl e n code r n' := by
  intro hm
  rcases view_shape hv with ⟨ty, cat, loc, rfl⟩ | ⟨sty, scat, sloc, cst, fe, rp, ty, cat, loc, rfl⟩ |
    ⟨t, v, zty, zc, zl, cst, fe, rp, lty, lc, ll, sty, scat, sloc, ty, cat, loc, rfl⟩ <;>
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
    case valSets => subst hc; exact absurd ‹SetsTo _ _ [] _ _ _› (by intro h; cases h)
    all_goals try simp_all
    rename_i hv _ _
    obtain ⟨g, hg⟩ := tmpFp_exists (L.comps a.unit) _
    exact .inl ⟨.void, _, .single (RStep.red (C.Red.valR (.inr ⟨_, _, rfl⟩) hg) rfl), hv⟩

/-- The postlude state evaluates to `void`, with no change of memory. -/
theorem sePost_cu' {L : C.Linked} {a : C.Act} {e} (hp : SEPost e) : CU L a G ρ e m none := by
  cases hp with
  | conv => exact .inl ⟨.void, [], .single (RStep.red (C.Red.conv .toVoid) rfl), .inl rfl⟩
  | comma =>
    obtain ⟨g, hg⟩ := tmpFp_exists (L.comps a.unit) _
    exact .inl ⟨.void, _, .single (RStep.red (C.Red.valR (.inr ⟨_, _, rfl⟩) hg) rfl), .inl rfl⟩

end

theorem cstep_star1 {L : C.Linked} {E : C.EnvSpec} {log : List C.Event} {s s' : C.State}
    (h : C.Step L E log s none s') : VerifiedCC.Sem.Star (C.openLTS L E) (s, log) [] (s', log) := by
  simpa using VerifiedCC.Sem.Star.single (L := C.openLTS L E) (a := (s, log)) (b := (s', log)) (l := none) ⟨h, by simp⟩

/-- **The end of a statement expression at statement position**: after
its statements, C fills the hole with `.void`, converts or passes it on
and discards it, silently and with no change of memory, to the end of
the statement; or goes wrong on the way. -/
theorem seEnd_run {L : C.Linked} {E : C.EnvSpec} (G : Cfg.Ctx) (ρ : Cfg.Temps) {e : C.RExpr} {body k a stk m log}
    (h : SEHole e) :
    VerifiedCC.Sem.Star (C.openLTS L E) (.stmt .null (.stmtExpr [] none body e .discard k) a stk m, log) []
        (.stmt .null k a stk m, log) ∨
      VerifiedCC.Sem.SilentBad (C.openLTS L E) (.stmt .null (.stmtExpr [] none body e .discard k) a stk m, log) := by
  obtain ⟨e', hpl, he'⟩ : ∃ e', C.Plug e (.hole []) (.val .void []) e' ∧ (e' = .val .void [] ∨ SEPost e') := by
    cases h with
    | bare => exact ⟨_, .here, .inl rfl⟩
    | conv => exact ⟨_, .kid (i := 0) rfl .here, .inr .conv⟩
    | comma => exact ⟨_, .seqd .here, .inr .comma⟩
  have h1 : C.Step L E log (.stmt .null (.stmtExpr [] none body e .discard k) a stk m) none
      (.expr e' .discard k a stk m) := C.Step.stmtExprVoid hpl
  rcases he' with rfl | hp
  · exact .inl ((cstep_star1 h1).trans (cstep_star1 .discardV))
  · rcases CU.run (E := E) (K := fun x => x) IsCtx.id (c := .discard) (kk := k) (stk := stk) (log := log)
      (sePost_cu' (G := G) (ρ := ρ) (m := m) hp) with ⟨v, fp, -, hs⟩ | ⟨s₂, h₂, hb⟩
    · exact .inl ((cstep_star1 h1).trans (hs.trans (cstep_star1 .discardV)))
    · exact .inr ⟨s₂, by simpa using (cstep_star1 h1).trans h₂, hb⟩

/-- **The start of a statement expression at statement position**: C
unfolds the conversion to `void` or glibc's comma, evaluates its constant
left operand and starts the statement expression, silently and with no
change of memory, to the statements before the frame whose hole the
`.void` value fills; or goes wrong on the way. -/
theorem sePre_run {L : C.Linked} {E : C.EnvSpec} {E₀ : Ast.Expr} {body : Array Stmt} {k a stk m log}
    (hv : Frontend.Stmt.voidStmtExpr? (.expr E₀) = some body) :
    ∀ (N : Nat) {e : C.RExpr}, seRank e < N → SEPre E₀ e →
      (∃ e', SEHole e' ∧ VerifiedCC.Sem.Star (C.openLTS L E) (.expr e .discard k a stk m, log) []
        (.stmt .null (.seq body.toList (.stmtExpr [] none body.toList e' .discard k)) a stk m, log)) ∨
      VerifiedCC.Sem.SilentBad (C.openLTS L E) (.expr e .discard k a stk m, log)
  | 0, _, hr, _ => absurd hr (Nat.not_lt_zero _)
  | N + 1, e, hr, hp => by
    obtain ⟨l, s', hs⟩ := Progress.sePre_progress (L := L) (E := E) (k := k) (a := a) (stk := stk) (m := m)
      (log := log) hp hv
    rcases VerifiedCC.Proof.Lower.sePre_step hp hv hs with ⟨rfl, rfl⟩ | ⟨rfl, ⟨e₂, hp₂, hr₂, rfl⟩ | ⟨e', hh, rfl⟩⟩
    · exact .inr ⟨_, cstep_star1 hs, .inl trivial⟩
    · rcases sePre_run hv N (by omega) hp₂ with ⟨e', hh, hst⟩ | ⟨s₂, h₂, hb⟩
      · exact .inl ⟨e', hh, (cstep_star1 hs).trans hst⟩
      · exact .inr ⟨s₂, by simpa using (cstep_star1 hs).trans h₂, hb⟩
    · exact .inl ⟨e', hh, cstep_star1 hs⟩

end VerifiedCC.Proof.Lower
