/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Frontend.StmtExpr
import VerifiedCCSpec.C.Program
import LeanCFrontend.Check.WellTyped
import VerifiedCC.Proof.CStep.Plug

/-!
# The forms of a statement expression at statement position

The view `Frontend.Stmt.voidStmtExpr?` recognises three forms of an
expression statement: the bare statement expression, its conversion to
`void`, and glibc's comma with a constant converted left operand
(`view_shape`). Its symbols are its statements' (`view_refs`), and the
statements are well typed where the expression is (`view_wt`). The
progress and the lowering proofs share these, the inversions of `Plug`
at the forms' nodes (`plug_src_inv` and the others), and the forms'
runtime expressions (`SEOk`), whose redexes are none of a call, a
builtin, an atomic operation or a volatile access.

Owner: gnu-ext.
-/

namespace VerifiedCC.Proof

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Frontend VerifiedCC.C

/-- The three forms of the view (`Frontend.Stmt.voidStmtExpr?`). -/
theorem view_shape {E : Ast.Expr} {body : Array Stmt} (h : Stmt.voidStmtExpr? (.expr E) = some body) :
    (∃ ty cat loc, E = .mk (.stmtExpr #[] body none) ty cat loc) ∨
    (∃ sty scat sloc cst fe rp ty cat loc,
      E = .mk (.conv .toVoid (.mk (.stmtExpr #[] body none) sty scat sloc) cst fe rp) ty cat loc) ∨
    (∃ t v zty zc zl cst fe rp lty lc ll sty scat sloc ty cat loc,
      E = .mk (.comma (.mk (.conv .toVoid (.mk (.sizeofType t v false) zty zc zl) cst fe rp) lty lc ll)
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
      exact .inr (.inl ⟨_, _, _, _, _, _, _, _, _, rfl⟩)
    · cases h
  · split at h
    · obtain ⟨_, _, _, he⟩ := hb h
      cases he
      simp only [Stmt.expr.injEq] at *
      subst_vars
      exact .inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩)
    · cases h
  · cases h

/-- A statement expression at statement position refers to the symbols
its statements do. -/
theorem view_refs {e : Expr} {body : Array Stmt} (hv : Stmt.voidStmtExpr? (.expr e) = some body) :
    C.exprRefs e = C.stmtArrRefs body := by
  rcases view_shape hv with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩ <;>
  simp [C.exprRefs, C.nodeRefs, C.optRefs]

/-- The statements of a well-typed statement expression at statement
position are well typed, in the environment it enters. -/
theorem view_wt {Γ : Check.Env} {e : Expr} {body : Array Stmt} (he : Check.ExprWT Γ e)
    (hv : Stmt.voidStmtExpr? (.expr e) = some body) : Check.StmtsWT (Γ.enterStmtExpr #[] body) body.toList := by
  rcases view_shape hv with ⟨_, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl⟩
  · cases he; assumption
  · cases he with
    | conv _ _ _ _ _ hx => cases hx; assumption
  · cases he with
    | comma _ _ _ hr => cases hr; assumption

/-! ### Plug at the forms' nodes -/

theorem plug_src_inv {X : Ast.Expr} {r r' e' : RExpr} (h : Plug (.src X) r r' e') : r = .src X ∧ e' = r' := by
  cases h; exact ⟨rfl, rfl⟩

theorem plug_val_inv {v : Val} {fp : Footprint} {r r' e' : RExpr} (h : Plug (.val v fp) r r' e') :
    r = .val v fp ∧ e' = r' := by
  cases h; exact ⟨rfl, rfl⟩

theorem plug_op1_inv {n : ExprNode} {ty : QualType} {x r r' e' : RExpr} (h : Plug (.op n ty [x]) r r' e') :
    (r = .op n ty [x] ∧ e' = r') ∨ ∃ x', Plug x r r' x' ∧ e' = .op n ty [x'] := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | kid hk hp =>
    rename_i i _ _
    cases i with
    | zero => simp at hk; subst hk; exact .inr ⟨_, hp, rfl⟩
    | succ i => simp at hk

theorem plug_seqd_inv {n : ExprNode} {ty : QualType} {fp : Footprint} {x r r' e' : RExpr}
    (h : Plug (.seqd n ty fp x) r r' e') :
    (r = .seqd n ty fp x ∧ e' = r') ∨ ∃ x', Plug x r r' x' ∧ e' = .seqd n ty fp x' := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | seqd hp => exact .inr ⟨_, hp, rfl⟩

/-! ### The forms' runtime expressions -/

/-- The runtime expressions of the forms and their parts: no redex among
them is a call, a builtin, an atomic operation or a volatile access. -/
inductive SEOk : RExpr → Prop
  | src {X} : SEOk (.src X)
  | val {v fp} : SEOk (.val v fp)
  | hole {fp} : SEOk (.hole fp)
  | conv {Z cst fe rp ty x} : SEOk x → SEOk (.op (.conv .toVoid Z cst fe rp) ty [x])
  | comma {a b ty x} : SEOk x → SEOk (.op (.comma a b) ty [x])
  | seqd {a b ty fp x} : SEOk x → SEOk (.seqd (.comma a b) ty fp x)

theorem SEOk.single {x : RExpr} {i : Nat} {k : RExpr} (h : [x][i]? = some k) (hx : SEOk x) : SEOk k := by
  cases i with
  | zero => simp at h; subst h; exact hx
  | succ i => simp at h

theorem SEOk.plug {e r r' e' : RExpr} (h : Plug e r r' e') (he : SEOk e) : SEOk r := by
  induction h with
  | here => exact he
  | kid hk _ ih =>
    cases he with
    | conv hx => exact ih (SEOk.single hk hx)
    | comma hx => exact ih (SEOk.single hk hx)
  | seqd _ ih => cases he with | seqd hx => exact ih hx
  | pend _ ih => cases he

theorem SEOk.plugRet {e r r' e' : RExpr} (h : PlugRet e r r' e') (he : SEOk e) : SEOk r :=
  let ⟨_, hp, _⟩ := h.plug; he.plug hp

theorem SEOk.not_builtin {r : RExpr} (h : SEOk r) : r.isBuiltin = false := by
  cases h <;> rfl

theorem SEOk.not_call {r f args fty gen ty kids} (h : SEOk r) : r ≠ .op (.call f args fty gen) ty kids := by
  cases h <;> simp

theorem SEOk.not_builtinOp {r b args nm fe ty kids} (h : SEOk r) : r ≠ .op (.builtin b args nm fe) ty kids := by
  cases h <;> simp

end VerifiedCC.Proof
