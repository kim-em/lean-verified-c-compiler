/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Progress.Inv
import VerifiedCC.Proof.Lower.SEView

/-!
# The steps of a statement expression at statement position

The full expression of a statement expression at statement position
(`Frontend.Stmt.voidStmtExpr?`) runs in a fixed order: before its
statements (`Progress.SEPre`), only the conversion to `void` or glibc's
comma unfold, its constant left operand evaluates, and the statement
expression starts (`Step.stmtExprS`); after them (`SEPost`), the `.void`
value is converted or passed on. This file inverts the C semantics'
steps from those states (`sePre_step`, `sePost_step`): every other step
is to undefined behaviour.

Owner: gnu-ext.
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C VerifiedCC.Frontend VerifiedCC.Proof.CStep
open VerifiedCC.Proof.Progress (SEPre SEHole)

/-- The full expression of a statement expression at statement position
after its statements, its `.void` value in the hole (`SEHole`), under the
conversion to `void` or as glibc's comma's right operand. -/
inductive SEPost : RExpr → Prop
  | conv {S cst fe ty} : SEPost (.op (.conv .toVoid S cst fe) ty [.val .void []])
  | comma {Lc S ty} : SEPost (.seqd (.comma Lc S) ty [] (.val .void []))

/-- The redexes of those full expressions: none is a call, a builtin, an
atomic operation or a volatile access. -/
inductive SEPos : RExpr → Prop
  | src {E} : SEPos (.src E)
  | val {v fp} : SEPos (.val v fp)
  | conv {S cst fe ty kids} : SEPos (.op (.conv .toVoid S cst fe) ty kids)
  | comma {a b ty kids} : SEPos (.op (.comma a b) ty kids)
  | seqd {a b ty fp r} : SEPos (.seqd (.comma a b) ty fp r)

theorem plug_src_inv {E : Ast.Expr} {r r' e' : RExpr} (h : Plug (.src E) r r' e') : r = .src E ∧ e' = r' := by
  cases h; exact ⟨rfl, rfl⟩

theorem plug_val_inv {v fp} {r r' e' : RExpr} (h : Plug (.val v fp) r r' e') : r = .val v fp ∧ e' = r' := by
  cases h; exact ⟨rfl, rfl⟩

theorem plug_op1_inv {n ty x} {r r' e' : RExpr} (h : Plug (.op n ty [x]) r r' e') :
    (r = .op n ty [x] ∧ e' = r') ∨ ∃ x', Plug x r r' x' ∧ e' = .op n ty [x'] := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | @kid _ _ _ i _ _ _ x' hk hp =>
    match i, hk with
    | 0, hk => cases hk; exact .inr ⟨x', hp, rfl⟩

theorem plug_seqd_inv {n ty fp x} {r r' e' : RExpr} (h : Plug (.seqd n ty fp x) r r' e') :
    (r = .seqd n ty fp x ∧ e' = r') ∨ ∃ x', Plug x r r' x' ∧ e' = .seqd n ty fp x' := by
  cases h with
  | here => exact .inl ⟨rfl, rfl⟩
  | seqd hp => exact .inr ⟨_, hp, rfl⟩

/-- The redexes of the full expression before the statements. -/
theorem sePre_pos {E : Ast.Expr} {e r r' e' : RExpr} (hp : SEPre E e) (h : Plug e r r' e') : SEPos r := by
  cases hp with
  | src => obtain ⟨rfl, -⟩ := plug_src_inv h; exact .src
  | conv =>
    rcases plug_op1_inv h with ⟨rfl, -⟩ | ⟨_, h, -⟩
    · exact .conv
    · obtain ⟨rfl, -⟩ := plug_src_inv h; exact .src
  | comma0 =>
    rcases plug_op1_inv h with ⟨rfl, -⟩ | ⟨_, h, -⟩
    · exact .comma
    · obtain ⟨rfl, -⟩ := plug_src_inv h; exact .src
  | comma1 =>
    rcases plug_op1_inv h with ⟨rfl, -⟩ | ⟨_, h, -⟩
    · exact .comma
    · rcases plug_op1_inv h with ⟨rfl, -⟩ | ⟨_, h, -⟩
      · exact .conv
      · obtain ⟨rfl, -⟩ := plug_src_inv h; exact .src
  | comma2 =>
    rcases plug_op1_inv h with ⟨rfl, -⟩ | ⟨_, h, -⟩
    · exact .comma
    · rcases plug_op1_inv h with ⟨rfl, -⟩ | ⟨_, h, -⟩
      · exact .conv
      · obtain ⟨rfl, -⟩ := plug_val_inv h; exact .val
  | comma3 =>
    rcases plug_op1_inv h with ⟨rfl, -⟩ | ⟨_, h, -⟩
    · exact .comma
    · obtain ⟨rfl, -⟩ := plug_val_inv h; exact .val
  | comma4 =>
    rcases plug_seqd_inv h with ⟨rfl, -⟩ | ⟨_, h, -⟩
    · exact .seqd
    · obtain ⟨rfl, -⟩ := plug_src_inv h; exact .src

/-- The redexes of the full expression after the statements. -/
theorem sePost_pos {e r r' e' : RExpr} (hp : SEPost e) (h : Plug e r r' e') : SEPos r := by
  cases hp with
  | conv =>
    rcases plug_op1_inv h with ⟨rfl, -⟩ | ⟨_, h, -⟩
    · exact .conv
    · obtain ⟨rfl, -⟩ := plug_val_inv h; exact .val
  | comma =>
    rcases plug_seqd_inv h with ⟨rfl, -⟩ | ⟨_, h, -⟩
    · exact .seqd
    · obtain ⟨rfl, -⟩ := plug_val_inv h; exact .val

theorem SEPos.not_builtin {r : RExpr} (h : SEPos r) : r.isBuiltin = false := by
  cases h <;> rfl

theorem SEPos.not_call {r f args fty gen ty kids} (h : SEPos r) : r ≠ .op (.call f args fty gen) ty kids := by
  cases h <;> simp

theorem SEPos.not_builtinOp {r b args nm fe ty kids} (h : SEPos r) : r ≠ .op (.builtin b args nm fe) ty kids := by
  cases h <;> simp

theorem SEPos.no_vol {L : Linked} {r m ev r' m'} (h : SEPos r) (hv : VolStep L r m ev r' m') : False := by
  cases h <;> cases hv

theorem SEPos.no_atomic {X : C.Ctx} {r m acc r' m'} (h : SEPos r) (hv : AtomicStep X r m acc r' m') : False := by
  cases h <;> cases hv

theorem SEPos.no_atomicVol {L : Linked} {a : Act} {r m ev r' m'} (h : SEPos r) (hv : AtomicVolStep L a r m ev r' m') : False := by
  cases h <;> cases hv

theorem SEPos.no_volRMW {T P r m evs r' m'} (h : SEPos r) (hv : VolRMW T P r m evs r' m') : False := by
  cases h <;> cases hv

theorem SEPos.no_volRMWRedex {T r} (h : SEPos r) (hv : VolRMWRedex T r) : False := by
  cases h <;> simp [VolRMWRedex] at hv

/-- How far a state before the statements is from them: each redex step
lowers it (`sePre_red`). -/
def seRank : RExpr → Nat
  | .src _ => 6
  | .op _ _ [.src _] => 5
  | .op _ _ [.op _ _ [.src _]] => 4
  | .op _ _ [.op _ _ [.val _ _]] => 3
  | .op _ _ [.val _ _] => 2
  | .seqd _ _ _ (.src _) => 1
  | _ => 0

/-- A redex step before the statements: memory unchanged, still before
them, nearer to them. -/
theorem sePre_red {X : C.Ctx} {E : Ast.Expr} {body : Array Stmt} {e r r' e' : RExpr} {m m' : Mem}
    (hp : SEPre E e) (hv : Stmt.voidStmtExpr? (.expr E) = some body) (hpl : Plug e r r' e')
    (hr : Red X r m r' m') : m' = m ∧ SEPre E e' ∧ seRank e' < seRank e := by
  rcases view_shape hv with ⟨ty, cat, loc, rfl⟩ | ⟨sty, scat, sloc, cst, fe, ty, cat, loc, rfl⟩ |
    ⟨t, v, zty, zc, zl, cst, fe, lty, lc, ll, sty, scat, sloc, ty, cat, loc, rfl⟩
  all_goals
    cases hp
  all_goals try (first | (obtain ⟨rfl, rfl⟩ := plug_src_inv hpl) | (obtain ⟨rfl, rfl⟩ := plug_val_inv hpl) | (rcases plug_op1_inv hpl with ⟨rfl, rfl⟩ | ⟨_, h', rfl⟩ <;> try (clear hpl; have hpl := h'; clear h')) | (rcases plug_seqd_inv hpl with ⟨rfl, rfl⟩ | ⟨_, h', rfl⟩ <;> try (clear hpl; have hpl := h'; clear h')))
  all_goals try (first | (obtain ⟨rfl, rfl⟩ := plug_src_inv hpl) | (obtain ⟨rfl, rfl⟩ := plug_val_inv hpl) | (rcases plug_op1_inv hpl with ⟨rfl, rfl⟩ | ⟨_, h', rfl⟩ <;> try (clear hpl; have hpl := h'; clear h')) | (rcases plug_seqd_inv hpl with ⟨rfl, rfl⟩ | ⟨_, h', rfl⟩ <;> try (clear hpl; have hpl := h'; clear h')))
  all_goals try (first | (obtain ⟨rfl, rfl⟩ := plug_src_inv hpl) | (obtain ⟨rfl, rfl⟩ := plug_val_inv hpl) | (rcases plug_op1_inv hpl with ⟨rfl, rfl⟩ | ⟨_, h', rfl⟩ <;> try (clear hpl; have hpl := h'; clear h')) | (rcases plug_seqd_inv hpl with ⟨rfl, rfl⟩ | ⟨_, h', rfl⟩ <;> try (clear hpl; have hpl := h'; clear h')))
  all_goals cases hr
  all_goals try (simp_all [kidsOf, C.vmKids, RExpr.done]; done)
  all_goals try (rename_i hk; have := List.mem_of_getElem? hk; simp at this; done)
  case inr.inr.comma2.inr.inl.conv hc =>
    cases hc <;> simp_all
    exact ⟨.comma3, by simp [seRank]⟩
  case inr.inl.src.unfold hk =>
    simp only [kidsOf, Option.some.injEq] at hk; subst hk; exact ⟨rfl, .conv, by simp [seRank]⟩
  case inr.inr.src.unfold hk =>
    simp only [kidsOf, Option.some.injEq] at hk; subst hk; exact ⟨rfl, .comma0, by simp [seRank]⟩
  case inr.inr.comma0.inr.unfold hk =>
    simp only [kidsOf, Option.some.injEq] at hk; subst hk; exact ⟨rfl, .comma1, by simp [seRank]⟩
  case inr.inr.comma1.inr.inr.sizeofType => exact ⟨rfl, .comma2, by simp [seRank]⟩
  case inr.inr.comma3.inl.commaL hk =>
    simp only [RExpr.done, Option.some.injEq] at hk; subst hk; exact ⟨rfl, .comma4, by simp [seRank]⟩

/-- A redex step after the statements: memory unchanged, the `.void`
value. -/
theorem sePost_red {X : C.Ctx} {e r r' e' : RExpr} {m m' : Mem} (hp : SEPost e) (hpl : Plug e r r' e')
    (hr : Red X r m r' m') : m' = m ∧ ∃ fp, e' = .val .void fp := by
  cases hp
  all_goals try (first | (obtain ⟨rfl, rfl⟩ := plug_src_inv hpl) | (obtain ⟨rfl, rfl⟩ := plug_val_inv hpl) | (rcases plug_op1_inv hpl with ⟨rfl, rfl⟩ | ⟨_, h', rfl⟩ <;> try (clear hpl; have hpl := h'; clear h')) | (rcases plug_seqd_inv hpl with ⟨rfl, rfl⟩ | ⟨_, h', rfl⟩ <;> try (clear hpl; have hpl := h'; clear h')))
  all_goals try (first | (obtain ⟨rfl, rfl⟩ := plug_src_inv hpl) | (obtain ⟨rfl, rfl⟩ := plug_val_inv hpl))
  all_goals cases hr
  all_goals try (simp_all [kidsOf, C.vmKids, RExpr.done]; done)
  all_goals try (rename_i hk; have := List.mem_of_getElem? hk; simp at this; done)
  case conv.inl.conv hc => cases hc <;> simp_all

theorem plugRet_pos {e r r' e' : RExpr} (hpos : ∀ {r r' e'}, Plug e r r' e' → SEPos r) (h : PlugRet e r r' e') :
    SEPos r := by
  obtain ⟨_, hp, -⟩ := h.plug; exact hpos hp

theorem plugRed_plug {e r r' e' : RExpr} (hpos : ∀ {r r' e'}, Plug e r r' e' → SEPos r) (h : PlugRed e r r' e') :
    Plug e r r' e' := by
  unfold PlugRed at h
  split at h
  · rename_i hb
    obtain ⟨_, hp, -⟩ := h.plug
    rw [(hpos hp).not_builtin] at hb; cases hb
  · exact h

theorem callStep_plug {L : Linked} {Env : EnvSpec} {log e c k a stk m l s} (h : CallStep L Env log e c k a stk m l s) :
    ∃ f args fty gen ty kids x e', Plug e (.op (.call f args fty gen) ty kids) x e' := by
  cases h <;> exact ⟨_, _, _, _, _, _, _, _, ‹_›⟩

/-- The statement expression starts: the hole is the enclosing
expression's (`SEHole`), and it has the view's statements, no objects
and no value. -/
theorem sePre_enter {E : Ast.Expr} {body : Array Stmt} {e e' : RExpr} {xs b v ty cat loc}
    (hp : SEPre E e) (hv : Stmt.voidStmtExpr? (.expr E) = some body)
    (hpl : Plug e (.src (.mk (.stmtExpr xs b v) ty cat loc)) (.hole []) e') :
    xs = #[] ∧ b = body ∧ v = none ∧ SEHole e' := by
  rcases view_shape hv with ⟨ty, cat, loc, rfl⟩ | ⟨sty, scat, sloc, cst, fe, ty, cat, loc, rfl⟩ |
    ⟨t, v, zty, zc, zl, cst, fe, lty, lc, ll, sty, scat, sloc, ty, cat, loc, rfl⟩
  all_goals cases hp
  all_goals try (first | (obtain ⟨h₁, rfl⟩ := plug_src_inv hpl) | (obtain ⟨h₁, rfl⟩ := plug_val_inv hpl) | (rcases plug_op1_inv hpl with ⟨h₁, rfl⟩ | ⟨_, h', rfl⟩ <;> try (clear hpl; have hpl := h'; clear h')) | (rcases plug_seqd_inv hpl with ⟨h₁, rfl⟩ | ⟨_, h', rfl⟩ <;> try (clear hpl; have hpl := h'; clear h')))
  all_goals try (first | (obtain ⟨h₁, rfl⟩ := plug_src_inv hpl) | (obtain ⟨h₁, rfl⟩ := plug_val_inv hpl) | (rcases plug_op1_inv hpl with ⟨h₁, rfl⟩ | ⟨_, h', rfl⟩ <;> try (clear hpl; have hpl := h'; clear h')))
  all_goals try (first | (obtain ⟨h₁, rfl⟩ := plug_src_inv hpl) | (obtain ⟨h₁, rfl⟩ := plug_val_inv hpl))
  all_goals simp only [RExpr.src.injEq, Expr.mk.injEq, ExprNode.stmtExpr.injEq, reduceCtorEq, false_and, and_false] at h₁
  all_goals try (obtain ⟨⟨rfl, rfl, rfl⟩, -⟩ := h₁)
  · exact ⟨rfl, rfl, rfl, .bare⟩
  · exact ⟨rfl, rfl, rfl, .conv⟩
  · exact ⟨rfl, rfl, rfl, .comma⟩

/-- **The steps before the statements**: to undefined behaviour, or
silently, with the same memory, to the next such state or into the
statements. -/
theorem sePre_step {L : Linked} {Env : EnvSpec} {log : List Event} {E : Ast.Expr} {body : Array Stmt}
    {e : RExpr} {k a stk m l s'} (hp : SEPre E e) (hv : Stmt.voidStmtExpr? (.expr E) = some body)
    (h : Step L Env log (.expr e .discard k a stk m) l s') :
    s' = .wrong ∧ l = none ∨ l = none ∧ ((∃ e₂, SEPre E e₂ ∧ seRank e₂ < seRank e ∧ s' = .expr e₂ .discard k a stk m) ∨
      ∃ e', SEHole e' ∧ s' = .stmt .null (.seq body.toList (.stmtExpr [] none body.toList e' .discard k)) a stk m) := by
  have hpos : ∀ {r r' e'}, Plug e r r' e' → SEPos r := fun h => sePre_pos hp h
  cases h with
  | alloca _ _ _ hpl => exact absurd rfl (plugRet_pos hpos hpl).not_builtinOp
  | exprStep _ hpl hr =>
    obtain ⟨rfl, h₂, h₃⟩ := sePre_red hp hv (plugRed_plug hpos hpl) hr
    exact .inr ⟨rfl, .inl ⟨_, h₂, h₃, rfl⟩⟩
  | call _ hc _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hpl⟩ := callStep_plug hc
    exact absurd rfl (hpos hpl).not_call
  | trap _ hpl => exact absurd rfl (hpos hpl).not_builtinOp
  | vol _ hpl hv' => exact ((hpos hpl).no_vol hv').elim
  | atomic _ hpl _ ha _ => exact ((plugRet_pos hpos hpl).no_atomic ha).elim
  | atomicVol _ hpl ha _ => exact ((plugRet_pos hpos hpl).no_atomicVol ha).elim
  | discardV => cases hp
  | discardL => cases hp
  | stmtExprS _ hpl hal _ =>
    obtain ⟨rfl, rfl, rfl, hh⟩ := sePre_enter hp hv hpl
    cases hal
    exact .inr ⟨rfl, .inr ⟨_, hh, rfl⟩⟩
  | volRMW _ hpl hv' => exact ((hpos hpl.plug).no_volRMW hv').elim
  | volRMWReadConflictUB _ hpl hv' => exact ((hpos hpl.plug).no_volRMW hv').elim
  | volRMWUB _ hpl hv' => exact ((hpos hpl).no_volRMWRedex hv').elim
  | _ => exact .inl ⟨rfl, rfl⟩

/-- **The steps after the statements**: to undefined behaviour, or
silently, with the same memory, to the `.void` value. -/
theorem sePost_step {L : Linked} {Env : EnvSpec} {log : List Event} {e : RExpr} {k a stk m l s'}
    (hp : SEPost e) (h : Step L Env log (.expr e .discard k a stk m) l s') :
    s' = .wrong ∨ l = none ∧ ∃ fp, s' = .expr (.val .void fp) .discard k a stk m := by
  have hpos : ∀ {r r' e'}, Plug e r r' e' → SEPos r := fun h => sePost_pos hp h
  cases h with
  | alloca _ _ _ hpl => exact absurd rfl (plugRet_pos hpos hpl).not_builtinOp
  | exprStep _ hpl hr =>
    obtain ⟨rfl, fp, rfl⟩ := sePost_red hp (plugRed_plug hpos hpl) hr
    exact .inr ⟨rfl, fp, rfl⟩
  | call _ hc _ =>
    obtain ⟨_, _, _, _, _, _, _, _, hpl⟩ := callStep_plug hc
    exact absurd rfl (hpos hpl).not_call
  | trap _ hpl => exact absurd rfl (hpos hpl).not_builtinOp
  | vol _ hpl hv' => exact ((hpos hpl).no_vol hv').elim
  | atomic _ hpl _ ha _ => exact ((plugRet_pos hpos hpl).no_atomic ha).elim
  | atomicVol _ hpl ha _ => exact ((plugRet_pos hpos hpl).no_atomicVol ha).elim
  | discardV => cases hp
  | discardL => cases hp
  | stmtExprS _ hpl _ _ =>
    cases hp with
    | conv =>
      rcases plug_op1_inv hpl with ⟨h₁, -⟩ | ⟨_, h', -⟩
      · cases h₁
      · cases (plug_val_inv h').1
    | comma =>
      rcases plug_seqd_inv hpl with ⟨h₁, -⟩ | ⟨_, h', -⟩
      · cases h₁
      · cases (plug_val_inv h').1
  | volRMW _ hpl hv' => exact ((hpos hpl.plug).no_volRMW hv').elim
  | volRMWReadConflictUB _ hpl hv' => exact ((hpos hpl.plug).no_volRMW hv').elim
  | volRMWUB _ hpl hv' => exact ((hpos hpl).no_volRMWRedex hv').elim
  | _ => exact .inl rfl

/-- An expression statement's only step: its full expression starts. -/
theorem exprStmt_step {L : Linked} {Env : EnvSpec} {log : List Event} {E : Ast.Expr} {k a stk m l s'}
    (h : Step L Env log (.stmt (.expr E) k a stk m) l s') : l = none ∧ s' = .expr (.src E) .discard k a stk m := by
  cases h; exact ⟨rfl, rfl⟩

/-- The `.void` value in the hole of a statement expression at statement
position: the value itself, or a state after the statements. -/
theorem seHole_plug {e e' : RExpr} (hh : SEHole e) (hp : Plug e (.hole []) (.val .void []) e') :
    e' = .val .void [] ∨ SEPost e' := by
  cases hh with
  | bare => cases hp; exact .inl rfl
  | conv =>
    rcases plug_op1_inv hp with ⟨h₁, -⟩ | ⟨_, h', rfl⟩
    · cases h₁
    · cases h'; exact .inr .conv
  | comma =>
    rcases plug_seqd_inv hp with ⟨h₁, -⟩ | ⟨_, h', rfl⟩
    · cases h₁
    · cases h'; exact .inr .comma

/-- **The end of the statements**: the only step fills the hole with
`.void` (`Step.stmtExprVoid`). -/
theorem seEnd_step {L : Linked} {Env : EnvSpec} {log : List Event} {bs body e c k a stk m l s'}
    (hh : SEHole e) (h : Step L Env log (.stmt .null (.stmtExpr bs none body e c k) a stk m) l s') :
    l = none ∧ ∃ e', (e' = .val .void [] ∨ SEPost e') ∧ s' = .expr e' c k a stk (m.freeAll bs) := by
  cases h with
  | stmtExprVoid hp => exact ⟨rfl, _, seHole_plug hh hp, rfl⟩

end VerifiedCC.Proof.Lower
