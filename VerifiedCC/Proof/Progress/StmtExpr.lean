/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Goto

/-!
# Statement expressions at statement position

The steps of an expression statement that is a statement expression at
statement position (`Stmt.voidStmtExpr?`), up to its statements
(`SEPre`, `Step.stmtExprS`), and from its end (`SEHole`,
`Step.stmtExprVoid`): what they keep of the progress invariant
(`SEAt`, the frame of `GoodKAt`), and that each such state has a step.

The three forms are fixed, so each of their runtime expressions is one of
a few: their redexes are the nodes the form unfolds, never a call, a
builtin, an atomic operation or a volatile access (`SEOk`).

Owner: lane A.
-/

namespace VerifiedCC.Proof.Progress

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep VerifiedCC.Sem

variable {L : Linked} {E : EnvSpec} {fl : Bool}

/-! ### The forms -/

/-- A statement expression with no objects, no value and the type `void`. -/
theorem voidStmtExprBody?_eq {S : Ast.Expr} {body : Array Stmt} (h : Expr.voidStmtExprBody? S = some body) :
    ∃ ty cat loc, S = .mk (.stmtExpr #[] body none) ty cat loc ∧ isVoidQ ty = true := by
  unfold Expr.voidStmtExprBody? at h
  split at h
  · rename_i xs body' ty cat loc
    split at h
    · rename_i hc
      cases h
      simp only [Bool.and_eq_true, Array.isEmpty_iff] at hc
      obtain ⟨rfl, hc⟩ := hc
      exact ⟨ty, cat, loc, rfl, hc⟩
    · cases h
  · cases h

/-- The three forms of `Stmt.voidStmtExpr?`. -/
theorem voidStmtExpr?_eq {E : Ast.Expr} {body : Array Stmt} (h : Stmt.voidStmtExpr? (.expr E) = some body) :
    (∃ ty cat loc, E = .mk (.stmtExpr #[] body none) ty cat loc) ∨
    (∃ S cst fe ty cat loc, E = .mk (.conv .toVoid S cst fe) ty cat loc ∧ Expr.voidStmtExprBody? S = some body) ∨
    (∃ t v zty zcat zloc cst fe lty lcat lloc S ty cat loc,
      E = .mk (.comma (.mk (.conv .toVoid (.mk (.sizeofType t v false) zty zcat zloc) cst fe) lty lcat lloc) S) ty cat loc ∧
        Expr.voidStmtExprBody? S = some body) := by
  unfold Stmt.voidStmtExpr? at h
  split at h
  · rename_i heq
    simp only [Stmt.expr.injEq] at heq; subst heq
    obtain ⟨ty, cat, loc, h', -⟩ := voidStmtExprBody?_eq h
    exact .inl ⟨ty, cat, loc, h'⟩
  · rename_i heq
    simp only [Stmt.expr.injEq] at heq; subst heq
    split at h
    · exact .inr (.inl ⟨_, _, _, _, _, _, rfl, h⟩)
    · cases h
  · rename_i heq
    simp only [Stmt.expr.injEq] at heq; subst heq
    split at h
    · exact .inr (.inr ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, rfl, h⟩)
    · cases h
  · cases h

/-! ### Redexes -/

/-- The runtime expressions of the forms and their parts: no redex among
them is a call, a builtin, an atomic operation or a volatile access. -/
inductive SEOk : RExpr → Prop
  | src {X} : SEOk (.src X)
  | val {v fp} : SEOk (.val v fp)
  | hole {fp} : SEOk (.hole fp)
  | conv {Z cst fe ty x} : SEOk x → SEOk (.op (.conv .toVoid Z cst fe) ty [x])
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

theorem SEPre.ok {E : Ast.Expr} {e : RExpr} (h : SEPre E e) : SEOk e := by
  cases h with
  | src => exact .src
  | conv => exact .conv .src
  | comma0 => exact .comma .src
  | comma1 => exact .comma (.conv .src)
  | comma2 => exact .comma (.conv .val)
  | comma3 => exact .comma .val
  | comma4 => exact .seqd .src

/-! ### Positions -/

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

theorem SEOk.not_builtin {r : RExpr} (h : SEOk r) : r.isBuiltin = false := by
  cases h <;> rfl

theorem SEOk.plugRed {e r r' e' : RExpr} (h : PlugRed e r r' e') (he : SEOk e) : Plug e r r' e' := by
  unfold PlugRed at h
  split at h
  · rename_i hb
    obtain ⟨_, hp, -⟩ := h.plug
    rw [(he.plug hp).not_builtin] at hb; cases hb
  · exact h

/-! ### Redexes of the forms -/

@[simp] theorem getElem?_single_eq_some {α : Type} {x y : α} {i : Nat} : [x][i]? = some y ↔ i = 0 ∧ x = y := by
  cases i <;> simp [eq_comm]

section
variable {X : C.Ctx} {m m' : Mem} {r' : RExpr}

theorem red_src_stmtExpr {xs body v ty cat loc} (h : Red X (.src (.mk (.stmtExpr xs body v) ty cat loc)) m r' m') :
    False := by
  cases h <;> simp_all [kidsOf, vmKids]

theorem red_src_conv {S cst fe ty cat loc} (h : Red X (.src (.mk (.conv .toVoid S cst fe) ty cat loc)) m r' m') :
    r' = .op (.conv .toVoid S cst fe) ty [.src S] ∧ m' = m := by
  cases h <;> simp_all [kidsOf, vmKids]

theorem red_src_comma {a b ty cat loc} (h : Red X (.src (.mk (.comma a b) ty cat loc)) m r' m') :
    r' = .op (.comma a b) ty [.src a] ∧ m' = m := by
  cases h <;> simp_all [kidsOf, vmKids]

theorem red_src_sizeof {t v ev ty cat loc} (h : Red X (.src (.mk (.sizeofType t v ev) ty cat loc)) m r' m') :
    r' = .val (.int v) [] ∧ m' = m := by
  cases h <;> simp_all [kidsOf, vmKids]

theorem red_val {v fp} (h : Red X (.val v fp) m r' m') : False := by
  cases h

theorem red_op_src {n ty S} (hn : (∃ Z cst fe, n = .conv .toVoid Z cst fe) ∨ ∃ a b, n = .comma a b)
    (h : Red X (.op n ty [.src S]) m r' m') : False := by
  rcases hn with ⟨Z, cst, fe, rfl⟩ | ⟨a, b, rfl⟩ <;> cases h <;> simp_all [RExpr.done]

theorem red_comma_op {a b ty x} (hx : ∀ v fp, x ≠ .val v fp) (hx' : ∀ p fp, x ≠ .loc p fp)
    (hx'' : ∀ st k, x ≠ .pend st k) (h : Red X (.op (.comma a b) ty [x]) m r' m') : False := by
  cases h <;> simp_all [RExpr.done]

theorem red_comma_void {a b ty} (h : Red X (.op (.comma a b) ty [.val .void []]) m r' m') :
    r' = .seqd (.comma a b) ty [] (.src b) ∧ m' = m := by
  cases h <;> simp_all [RExpr.done, Footprint.settle]

theorem red_conv_int {Z cst fe ty v} (h : Red X (.op (.conv .toVoid Z cst fe) ty [.val (.int v) []]) m r' m') :
    r' = .val .void [] ∧ m' = m := by
  cases h with
  | conv hc => cases hc <;> simp_all
  | _ => simp_all

theorem red_seqd_src {a b ty fp S} (h : Red X (.seqd (.comma a b) ty fp (.src S)) m r' m') : False := by
  cases h

end

/-! ### The steps of the forms -/

/-- Every step of a full expression of `SEPre`: to undefined behaviour,
to the next of `SEPre`, or into the statement expression's statements,
which it starts with no objects (`Step.stmtExprS`). -/
theorem sePre_step {E₀ : Ast.Expr} {body : Array Stmt} {e : RExpr} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} {log : List Event} {l : Option Event} {s' : State}
    (hs : SEPre E₀ e) (hv : Stmt.voidStmtExpr? (.expr E₀) = some body)
    (h : Step L E log (.expr e .discard k a stk m) l s') :
    s' = .wrong ∨ (l = none ∧ ∃ e₂, s' = .expr e₂ .discard k a stk m ∧ SEPre E₀ e₂) ∨
      (l = none ∧ ∃ e', s' = .stmt .null (.seq body.toList (.stmtExpr [] none body.toList e' .discard k)) a stk m ∧
        SEHole e') := by
  have hok := hs.ok
  cases h
  all_goals first
    | exact .inl rfl
    | (exfalso; cases hs; done)
    | (exfalso; obtain ⟨⟩ := hok.plug (by assumption); done)
    | (exfalso; obtain ⟨⟩ := hok.plugRet (by assumption); done)
    | skip
  case call =>
    exfalso
    rename_i hc
    cases hc <;> (obtain ⟨⟩ := hok.plug (by assumption))
  case vol =>
    exfalso
    rename_i hvs
    have := hok.plug (by assumption)
    cases hvs <;> cases this
  case atomic =>
    exfalso
    have := hok.plugRet (by assumption)
    cases (by assumption : AtomicStep _ _ _ _ _ _) <;> cases this
  case atomicVol =>
    exfalso
    have := hok.plugRet (by assumption)
    cases (by assumption : AtomicVolStep _ _ _ _ _ _ _) <;> cases this
  case volRMW =>
    exfalso
    have := hok.plug (Plug2.plug (by assumption))
    cases (by assumption : VolRMW _ _ _ _ _ _ _) <;> cases this
  case volRMWReadConflictUB =>
    exfalso
    have := hok.plug (Plug2.plug (by assumption))
    cases (by assumption : VolRMW _ _ _ _ _ _ _) <;> cases this
  case volRMWUB =>
    exfalso
    have := hok.plug (by assumption)
    cases this <;> simp_all [VolRMWRedex]
  case exprStep =>
    rename_i _ hp hred
    have hp := hok.plugRed hp
    right; left
    refine ⟨rfl, ?_⟩
    rcases voidStmtExpr?_eq hv with ⟨sty, scat, sloc, rfl⟩ | ⟨S, cst, fe, ty, cat, loc, rfl, hS⟩ |
      ⟨t, v, zty, zcat, zloc, cst, fe, lty, lcat, lloc, S, ty, cat, loc, rfl, hS⟩
    · -- `({ ... });`
      cases hs with
      | src =>
        obtain ⟨rfl, rfl⟩ := plug_src_inv hp
        exact (red_src_stmtExpr hred).elim
    · -- `(void)({ ... });`
      obtain ⟨sty, scat, sloc, rfl, -⟩ := voidStmtExprBody?_eq hS
      cases hs with
      | src =>
        obtain ⟨rfl, rfl⟩ := plug_src_inv hp
        obtain ⟨rfl, rfl⟩ := red_src_conv hred
        exact ⟨_, rfl, .conv⟩
      | conv =>
        rcases plug_op1_inv hp with ⟨rfl, rfl⟩ | ⟨x', hp₁, rfl⟩
        · exact (red_op_src (.inl ⟨_, _, _, rfl⟩) hred).elim
        · obtain ⟨rfl, rfl⟩ := plug_src_inv hp₁
          exact (red_src_stmtExpr hred).elim
    · -- glibc's `assert`
      obtain ⟨sty, scat, sloc, rfl, -⟩ := voidStmtExprBody?_eq hS
      cases hs with
      | src =>
        obtain ⟨rfl, rfl⟩ := plug_src_inv hp
        obtain ⟨rfl, rfl⟩ := red_src_comma hred
        exact ⟨_, rfl, .comma0⟩
      | comma0 =>
        rcases plug_op1_inv hp with ⟨rfl, rfl⟩ | ⟨x', hp₁, rfl⟩
        · exact (red_op_src (.inr ⟨_, _, rfl⟩) hred).elim
        · obtain ⟨rfl, rfl⟩ := plug_src_inv hp₁
          obtain ⟨rfl, rfl⟩ := red_src_conv hred
          exact ⟨_, rfl, .comma1⟩
      | comma1 =>
        rcases plug_op1_inv hp with ⟨rfl, rfl⟩ | ⟨x', hp₁, rfl⟩
        · exact (red_comma_op (by simp) (by simp) (by simp) hred).elim
        · rcases plug_op1_inv hp₁ with ⟨rfl, rfl⟩ | ⟨x'', hp₂, rfl⟩
          · exact (red_op_src (.inl ⟨_, _, _, rfl⟩) hred).elim
          · obtain ⟨rfl, rfl⟩ := plug_src_inv hp₂
            obtain ⟨rfl, rfl⟩ := red_src_sizeof hred
            exact ⟨_, rfl, .comma2⟩
      | comma2 =>
        rcases plug_op1_inv hp with ⟨rfl, rfl⟩ | ⟨x', hp₁, rfl⟩
        · exact (red_comma_op (by simp) (by simp) (by simp) hred).elim
        · rcases plug_op1_inv hp₁ with ⟨rfl, rfl⟩ | ⟨x'', hp₂, rfl⟩
          · obtain ⟨rfl, rfl⟩ := red_conv_int hred
            exact ⟨_, rfl, .comma3⟩
          · obtain ⟨rfl, rfl⟩ := plug_val_inv hp₂
            exact (red_val hred).elim
      | comma3 =>
        rcases plug_op1_inv hp with ⟨rfl, rfl⟩ | ⟨x', hp₁, rfl⟩
        · obtain ⟨rfl, rfl⟩ := red_comma_void hred
          exact ⟨_, rfl, .comma4⟩
        · obtain ⟨rfl, rfl⟩ := plug_val_inv hp₁
          exact (red_val hred).elim
      | comma4 =>
        rcases plug_seqd_inv hp with ⟨rfl, rfl⟩ | ⟨x', hp₁, rfl⟩
        · exact (red_seqd_src hred).elim
        · obtain ⟨rfl, rfl⟩ := plug_src_inv hp₁
          exact (red_src_stmtExpr hred).elim
  case stmtExprS =>
    rename_i _ hp _ hal
    right; right
    refine ⟨rfl, ?_⟩
    rcases voidStmtExpr?_eq hv with ⟨sty, scat, sloc, rfl⟩ | ⟨S, cst, fe, ty, cat, loc, rfl, hS⟩ |
      ⟨t, v, zty, zcat, zloc, cst, fe, lty, lcat, lloc, S, ty, cat, loc, rfl, hS⟩
    · cases hs with
      | src =>
        obtain ⟨h₁, rfl⟩ := plug_src_inv hp
        simp only [RExpr.src.injEq, Expr.mk.injEq, ExprNode.stmtExpr.injEq] at h₁
        obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := h₁
        cases hal
        exact ⟨_, rfl, .bare⟩
    · obtain ⟨sty, scat, sloc, rfl, -⟩ := voidStmtExprBody?_eq hS
      cases hs with
      | src => obtain ⟨h₁, -⟩ := plug_src_inv hp; simp at h₁
      | conv =>
        rcases plug_op1_inv hp with ⟨h₁, -⟩ | ⟨x', hp₁, rfl⟩
        · cases h₁
        · obtain ⟨h₁, rfl⟩ := plug_src_inv hp₁
          simp only [RExpr.src.injEq, Expr.mk.injEq, ExprNode.stmtExpr.injEq] at h₁
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := h₁
          cases hal
          exact ⟨_, rfl, .conv⟩
    · obtain ⟨sty, scat, sloc, rfl, -⟩ := voidStmtExprBody?_eq hS
      cases hs with
      | src => obtain ⟨h₁, -⟩ := plug_src_inv hp; simp at h₁
      | comma0 =>
        rcases plug_op1_inv hp with ⟨h₁, -⟩ | ⟨x', hp₁, rfl⟩
        · cases h₁
        · obtain ⟨h₁, -⟩ := plug_src_inv hp₁; simp at h₁
      | comma1 =>
        rcases plug_op1_inv hp with ⟨h₁, -⟩ | ⟨x', hp₁, rfl⟩
        · cases h₁
        · rcases plug_op1_inv hp₁ with ⟨h₁, -⟩ | ⟨x'', hp₂, rfl⟩
          · cases h₁
          · obtain ⟨h₁, -⟩ := plug_src_inv hp₂; simp at h₁
      | comma2 =>
        rcases plug_op1_inv hp with ⟨h₁, -⟩ | ⟨x', hp₁, rfl⟩
        · cases h₁
        · rcases plug_op1_inv hp₁ with ⟨h₁, -⟩ | ⟨x'', hp₂, rfl⟩
          · cases h₁
          · obtain ⟨h₁, -⟩ := plug_val_inv hp₂; cases h₁
      | comma3 =>
        rcases plug_op1_inv hp with ⟨h₁, -⟩ | ⟨x', hp₁, rfl⟩
        · cases h₁
        · obtain ⟨h₁, -⟩ := plug_val_inv hp₁; cases h₁
      | comma4 =>
        rcases plug_seqd_inv hp with ⟨h₁, -⟩ | ⟨x', hp₁, rfl⟩
        · cases h₁
        · obtain ⟨h₁, rfl⟩ := plug_src_inv hp₁
          simp only [RExpr.src.injEq, Expr.mk.injEq, ExprNode.stmtExpr.injEq] at h₁
          obtain ⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl⟩ := h₁
          cases hal
          exact ⟨_, rfl, .comma⟩

/-! ### The statements -/

mutual
theorem seStmtOk_blockVars : ∀ {s : Stmt}, seStmtOk s = true → Typed.blockVars s = []
  | .expr _, _ | .null, _ => by simp [Typed.blockVars]
  | .block xs ⟨ss⟩, h => by
    simp only [seStmtOk, seStmtsOk, Bool.and_eq_true, Array.isEmpty_iff] at h
    obtain ⟨rfl, h⟩ := h
    simp [Typed.blockVars, Typed.blockVarsArr, seStmtListOk_blockVars h]
  | .ite _ t e, h => by
    simp only [seStmtOk, Bool.and_eq_true] at h
    simp [Typed.blockVars, seStmtOk_blockVars h.1, seStmtOk_blockVars h.2]
  | .while _ b, h | .doWhile b _, h | .for _ _ b _, h => by
    simp only [seStmtOk] at h
    simp [Typed.blockVars, seStmtOk_blockVars h]
  | .init .., h | .switch .., h | .case .., h | .default _, h | .label .., h | .goto _, h | .computedGoto _, h
  | .break, h | .continue, h | .ret _, h | .vlaBound .., h | .vlaAlloc .., h | .vlaFree _, h | .vlaExit .., h
  | .vmDecl _, h | .vmStatic .., h | .asm .., h | .pragma _, h => by simp [seStmtOk] at h

theorem seStmtListOk_blockVars : ∀ {ss : List Stmt}, seStmtListOk ss = true → Typed.blockVarsList ss = []
  | [], _ => rfl
  | s :: ss, h => by
    simp only [seStmtListOk, Bool.and_eq_true] at h
    simp [Typed.blockVarsList, seStmtOk_blockVars h.1, seStmtListOk_blockVars h.2]
end

mutual
theorem seStmtOk_gotoNames : ∀ {s : Stmt}, seStmtOk s = true → Typed.gotoNames s = []
  | .expr _, _ | .null, _ => by simp [Typed.gotoNames]
  | .block xs ⟨ss⟩, h => by
    simp only [seStmtOk, seStmtsOk, Bool.and_eq_true] at h
    simp [Typed.gotoNames, Typed.gotoNamesArr, seStmtListOk_gotoNames h.2]
  | .ite _ t e, h => by
    simp only [seStmtOk, Bool.and_eq_true] at h
    simp [Typed.gotoNames, seStmtOk_gotoNames h.1, seStmtOk_gotoNames h.2]
  | .while _ b, h | .doWhile b _, h | .for _ _ b _, h => by
    simp only [seStmtOk] at h
    simp [Typed.gotoNames, seStmtOk_gotoNames h]
  | .init .., h | .switch .., h | .case .., h | .default _, h | .label .., h | .goto _, h | .computedGoto _, h
  | .break, h | .continue, h | .ret _, h | .vlaBound .., h | .vlaAlloc .., h | .vlaFree _, h | .vlaExit .., h
  | .vmDecl _, h | .vmStatic .., h | .asm .., h | .pragma _, h => by simp [seStmtOk] at h

theorem seStmtListOk_gotoNames : ∀ {ss : List Stmt}, seStmtListOk ss = true → Typed.gotoNamesList ss = []
  | [], _ => rfl
  | s :: ss, h => by
    simp only [seStmtListOk, Bool.and_eq_true] at h
    simp [Typed.gotoNamesList, seStmtOk_gotoNames h.1, seStmtListOk_gotoNames h.2]
end

mutual
/-- A statement a statement expression at statement position may have
has no label a jump may find (`seek`). -/
theorem seStmtOk_seek {J : JumpTo} : ∀ {s : Stmt}, seStmtOk s = true → seek J s = none
  | .expr _, _ | .null, _ => by simp [seek]
  | .block xs ⟨ss⟩, h => by
    simp only [seStmtOk, seStmtsOk, Bool.and_eq_true] at h
    simp [seek, seekArr, seStmtListOk_seek h.2]
  | .ite _ t e, h => by
    simp only [seStmtOk, Bool.and_eq_true] at h
    simp [seek, seStmtOk_seek h.1, seStmtOk_seek h.2]
  | .while _ b, h | .doWhile b _, h | .for _ _ b _, h => by
    simp only [seStmtOk] at h
    simp [seek, seStmtOk_seek h]
  | .init .., h | .switch .., h | .case .., h | .default _, h | .label .., h | .goto _, h | .computedGoto _, h
  | .break, h | .continue, h | .ret _, h | .vlaBound .., h | .vlaAlloc .., h | .vlaFree _, h | .vlaExit .., h
  | .vmDecl _, h | .vmStatic .., h | .asm .., h | .pragma _, h => by simp [seStmtOk] at h

theorem seStmtListOk_seek {J : JumpTo} : ∀ {ss : List Stmt}, seStmtListOk ss = true → seekList J ss = none
  | [], _ => rfl
  | s :: ss, h => by
    simp only [seStmtListOk, Bool.and_eq_true] at h
    simp [seekList, seStmtOk_seek h.1, seStmtListOk_seek h.2]
end

/-- The statements of the form refer only to the globals the form does. -/
theorem view_refs {E₀ : Ast.Expr} {body : Array Stmt} (hv : Stmt.voidStmtExpr? (.expr E₀) = some body) :
    ∀ r ∈ stmtArrRefs body, r ∈ exprRefs E₀ := by
  intro r hr
  rcases voidStmtExpr?_eq hv with ⟨sty, scat, sloc, rfl⟩ | ⟨S, cst, fe, ty, cat, loc, rfl, hS⟩ |
      ⟨t, v, zty, zcat, zloc, cst, fe, lty, lcat, lloc, S, ty, cat, loc, rfl, hS⟩
  · simp [exprRefs, nodeRefs, hr]
  · obtain ⟨sty, scat, sloc, rfl, -⟩ := voidStmtExprBody?_eq hS
    simp [exprRefs, nodeRefs, hr]
  · obtain ⟨sty, scat, sloc, rfl, -⟩ := voidStmtExprBody?_eq hS
    simp [exprRefs, nodeRefs, hr]

variable {P : Program} {a : Act} {B : List String}

/-- The statements of a good statement expression at statement position
are good, in the same scope, and of the forms it may have. -/
theorem GoodSAt.view {E₀ : Ast.Expr} {body : Array Stmt} (hg : GoodSAt fl P a B (.expr E₀))
    (hv : Stmt.voidStmtExpr? (.expr E₀) = some body) :
    (∀ s ∈ body.toList, GoodSAt fl P a B s) ∧ seStmtListOk body.toList = true := by
  obtain ⟨h₁, h₂, -, -, h₅, -⟩ := hg
  rw [typed_stmt_expr_some hv, Bool.and_eq_true] at h₁
  rw [scS_expr_some hv] at h₂
  obtain ⟨hok, ht⟩ := h₁
  obtain ⟨ss⟩ := body
  simp only [seStmtsOk] at hok
  have hb : GoodSAt fl P a B (.block #[] ⟨ss⟩) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · simpa [Typed.stmt] using ht
    · simpa [scS] using h₂
    · simp [Typed.blockVars, Typed.blockVarsArr, seStmtListOk_blockVars hok]
    · simp [Typed.blockVars, Typed.blockVarsArr, seStmtListOk_blockVars hok]
    · intro r hr
      exact h₅ r (by simpa [stmtRefs] using view_refs hv r (by simpa [stmtRefs] using hr))
    · simp [Typed.gotoNames, Typed.gotoNamesArr, seStmtListOk_gotoNames hok]
  obtain ⟨-, -, hb⟩ := hb.block
  exact ⟨fun s hs => by simpa using hb s hs, hok⟩

/-- The full expressions of `SEPre` have no call hole. -/
theorem SEPre.holes {E₀ : Ast.Expr} {e : RExpr} (h : SEPre E₀ e) : e.holes = 0 := by
  cases h <;> rfl

theorem SEHole.holes {e : RExpr} (h : SEHole e) : e.holes = 1 := by
  cases h <;> rfl

/-- The enclosing expression of the statement expression, its hole
filled with `.void` (`Step.stmtExprVoid`), is good. -/
theorem SEHole.fill {L : Linked} {a : Act} {e e' : RExpr} (h : SEHole e) (hp : Plug e (.hole []) (.val .void []) e') :
    GR L a e' ∧ e'.holes = 0 := by
  cases h with
  | bare =>
    cases hp
    exact ⟨.val, rfl⟩
  | conv =>
    rcases plug_op1_inv hp with ⟨h₁, -⟩ | ⟨x', hp₁, rfl⟩
    · cases h₁
    · cases hp₁
      refine ⟨.op (.inl ?_) (by simp [seqRest]) (by simpa using GR.val) (by simp), rfl⟩
      simp [NodeInSlice, ConvInSlice]
  | comma =>
    rcases plug_seqd_inv hp with ⟨h₁, -⟩ | ⟨x', hp₁, rfl⟩
    · cases h₁
    · cases hp₁
      exact ⟨.seqd (by simp) .val, rfl⟩

/-! ### Each state of the forms has a step -/

theorem plugRed_of {e r r' e' : RExpr} (h : Plug e r r' e') (hb : r.isBuiltin = false) : PlugRed e r r' e' := by
  unfold PlugRed; simp only [hb, Bool.false_eq_true, ite_false]; exact h

/-- No two operands of a node of the forms conflict: each has one. -/
theorem SEOk.noConflict {e : RExpr} (h : SEOk e) : ¬ ExprConflict e := by
  rintro ⟨n, ty, kids, r', e', hp, hc⟩
  have hk := KidsConflict.of_unseq hc
  obtain ⟨i, j, ki, kj, hij, hi, hj, -⟩ := hk
  cases h.plug hp <;> simp at hi hj <;> omega

theorem sePre_progress {E₀ : Ast.Expr} {body : Array Stmt} {e : RExpr} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} {log : List Event} (hs : SEPre E₀ e) (hv : Stmt.voidStmtExpr? (.expr E₀) = some body) :
    ∃ l s', Step L E log (.expr e .discard k a stk m) l s' := by
  have hnc := hs.ok.noConflict
  rcases voidStmtExpr?_eq hv with ⟨sty, scat, sloc, rfl⟩ | ⟨S, cst, fe, ty, cat, loc, rfl, hS⟩ |
      ⟨t, v, zty, zcat, zloc, cst, fe, lty, lcat, lloc, S, ty, cat, loc, rfl, hS⟩
  · cases hs with
    | src => exact ⟨_, _, .stmtExprS hnc .here .nil rfl⟩
  · obtain ⟨sty, scat, sloc, rfl, -⟩ := voidStmtExprBody?_eq hS
    cases hs with
    | src => exact ⟨_, _, .exprStep hnc (plugRed_of .here rfl) (.unfold rfl)⟩
    | conv => exact ⟨_, _, .stmtExprS hnc (.kid (i := 0) rfl .here) .nil rfl⟩
  · obtain ⟨sty, scat, sloc, rfl, -⟩ := voidStmtExprBody?_eq hS
    cases hs with
    | src => exact ⟨_, _, .exprStep hnc (plugRed_of .here rfl) (.unfold rfl)⟩
    | comma0 => exact ⟨_, _, .exprStep hnc (plugRed_of (.kid (i := 0) rfl .here) rfl) (.unfold rfl)⟩
    | comma1 =>
      exact ⟨_, _, .exprStep hnc (plugRed_of (.kid (i := 0) rfl (.kid (i := 0) rfl .here)) rfl) .sizeofType⟩
    | comma2 => exact ⟨_, _, .exprStep hnc (plugRed_of (.kid (i := 0) rfl .here) rfl) (.conv .toVoid)⟩
    | comma3 => exact ⟨_, _, .exprStep hnc (plugRed_of .here rfl) (.commaL rfl)⟩
    | comma4 => exact ⟨_, _, .stmtExprS hnc (.seqd .here) .nil rfl⟩

/-- The end of the statements of a statement expression at statement
position has a step (`Step.stmtExprVoid`). -/
theorem seHole_progress {e : RExpr} {body : List Stmt} {k : Cont} {a : Act} {stk : List Frame} {m : Mem}
    {log : List Event} (h : SEHole e) :
    ∃ l s', Step L E log (.stmt .null (.stmtExpr [] none body e .discard k) a stk m) l s' := by
  cases h with
  | bare => exact ⟨_, _, .stmtExprVoid .here⟩
  | conv => exact ⟨_, _, .stmtExprVoid (.kid (i := 0) rfl .here)⟩
  | comma => exact ⟨_, _, .stmtExprVoid (.seqd .here)⟩

end VerifiedCC.Proof.Progress
