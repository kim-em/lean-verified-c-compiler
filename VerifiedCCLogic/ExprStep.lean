/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic.Pure
import VerifiedCCLogic.Exec

/-!
# Steps of a pure expression

A state `.expr r c k a stk m` whose expression `r` is a pure integer
expression partly evaluated (`PE`) and not yet done (`r.done = none`:
neither a value nor a location), under a continuation that is not an
inline assembly operand's (`NotAsm c`), has exactly one
kind of step: a silent `Step.exprStep` that leaves the memory as it is,
to another partly evaluated tree of smaller work (`step_PE`), and it has
one (`step_PE_exists`). So it evaluates silently to its value
(`exec_PE`).

The steps of an expression whose redexes are `InertA` (as `Inert`, but
a node on structure or union values allowed when it has a step after
any further revealing of addresses, so that `Step.exprAggUB` does not
apply) are ordinary `Red` steps (`step_inertA`); an `Inert` redex is
`InertA` (`Inert.toA`), so `step_inert` is a case of it.
-/

namespace VerifiedCC.Logic

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The continuation under the temporaries of calls returned in memory
(`ExprCont.tmps`). -/
def stripTmps : ExprCont → ExprCont
  | .tmps _ c => stripTmps c
  | c => c

/-- A continuation that is not an inline assembly operand's, also under
the temporaries of calls returned in memory. -/
def NotAsm (c : ExprCont) : Prop := ∀ info outs ins res i, stripTmps c ≠ .asmOp info outs ins res i

/-- Not an operand's: no conflict with an earlier operand
(`Step.asmConflictUB`, `Step.asmVolRMWConflictUB`). -/
theorem NotAsm.noConflict {c : ExprCont} (hc : NotAsm c) (fp : Footprint) : ¬ c.asmConflict fp := by
  induction c with
  | asmOp info outs ins res i => exact absurd rfl (hc info outs ins res i)
  | tmps bs c ih => exact ih hc
  | _ => exact id

theorem plugRet_PE {X : Ctx} {m : Mem} {r r₀ x r' : RExpr} (hp : PlugRet r r₀ x r') :
    ∀ {e}, PE X m e r → ∃ e₀, PE X m e₀ r₀ := by
  induction hp with
  | here => intro e he; exact ⟨e, he⟩
  | @kid n ty kids i k r₀ x k' hk _ ih =>
    intro e he
    cases he with
    | load _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
    | pload _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
    | conv _ _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
    | arith _ ha hb =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih ha
      | 1, hk => simp at hk; subst hk; exact ih hb
    | cmp _ ha hb =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih ha
      | 1, hk => simp at hk; subst hk; exact ih hb
    | ptrAdd _ ha hb =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih ha
      | 1, hk => simp at hk; subst hk; exact ih hb
    | decay _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
    | deref _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
    | dload _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
    | unary _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
    | logNot _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
    | ptrDiff _ ha hb =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih ha
      | 1, hk => simp at hk; subst hk; exact ih hb
    | member _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
    | mload _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
    | mpload _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
    | addrOf _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
    | pconv _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
    | pcast _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
    | pnull _ hk' =>
      match i, hk with
      | 0, hk => simp at hk; subst hk; exact ih hk'
  | seqd _ _ => intro e he; cases he
  | pend _ _ => intro e he; cases he

/-- A partly evaluated read is of a non-volatile integer or pointer
lvalue. -/
theorem PE.load_ty {X : Ctx} {m : Mem} {e₀ e : Ast.Expr} {cst fe : Bool} {rp} {ty : QualType} {kids : List RExpr}
    (h : PE X m e₀ (.op (.conv .lvalue e cst fe rp) ty kids)) :
    e.ty.quals.volatile = false ∧ ((∃ ik, e.ty.ty = .int ik) ∨ ∃ q, e.ty.ty = .pointer q) := by
  cases h with
  | load hpv _ =>
    obtain ⟨v, hpv⟩ := isSome_iff.mp hpv
    obtain ⟨hit, -⟩ := readVal_some (show readVal _ _ _ _ = some v from hpv)
    obtain ⟨ik, htk, _, htv⟩ := intTy_ty hit
    exact ⟨by simpa [Ast.Expr.ty] using htv, .inl ⟨ik, by simpa [Ast.Expr.ty] using htk⟩⟩
  | pload hpv _ =>
    obtain ⟨q, hq⟩ := isSome_iff'.mp hpv
    obtain ⟨hpt, -⟩ := readPtr_some (ptrVal_pload_inv hq)
    obtain ⟨q', htq, htv⟩ := ptrTy_ty hpt
    exact ⟨by simpa [Ast.Expr.ty] using htv, .inr ⟨q', by simpa [Ast.Expr.ty] using htq⟩⟩
  | conv hk₁ => simp [intConvKind] at hk₁
  | dload hpv _ =>
    obtain ⟨hit, -⟩ := dload_facts hpv
    obtain ⟨ik, htk, _, htv⟩ := intTy_ty hit
    exact ⟨by simpa [Ast.Expr.ty] using htv, .inl ⟨ik, by simpa [Ast.Expr.ty] using htk⟩⟩
  | mload hpv _ =>
    obtain ⟨hit, -⟩ := mload_facts hpv
    obtain ⟨ik, htk, _, htv⟩ := intTy_ty hit
    exact ⟨by simpa [Ast.Expr.ty] using htv, .inl ⟨ik, by simpa [Ast.Expr.ty] using htk⟩⟩
  | mpload hpv _ =>
    obtain ⟨hpt, -⟩ := mpload_facts hpv
    obtain ⟨q', htq, htv⟩ := ptrTy_ty hpt
    exact ⟨by simpa [Ast.Expr.ty] using htv, .inr ⟨q', by simpa [Ast.Expr.ty] using htq⟩⟩

theorem PE.not_src_stmtExpr {X : Ctx} {m : Mem} {e₀ : Ast.Expr} {xs body v ty cat loc}
    (h : PE X m e₀ (.src (.mk (.stmtExpr xs body v) ty cat loc))) : False := by
  cases h with
  | src hg =>
    rcases hg with hv | ⟨_, _, _, heq, _⟩ | hv | ⟨_, _, _, _, heq, _⟩ | ⟨_, _, _, _, _, heq, _⟩ | ⟨_, _, _, heq, _⟩
    · simp [pureVal] at hv
    · cases heq
    · simp [ptrVal] at hv
    · cases heq
    · cases heq
    · cases heq

theorem not_callStep {L : Linked} {E : EnvSpec} {log : List Event} {m : Mem} {e : Ast.Expr} {r : RExpr}
    {a : Act} (h : PE ⟨L, a⟩ m e r) {c k stk l s} (hs : CallStep L E log r c k a stk m l s) : False := by
  cases hs <;> (obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ (.op (.call _ _ _ _) _ _) _ _› h; cases he₀)

theorem PE.not_volStep {L : Linked} {X : Ctx} {m : Mem} {e₀ : Ast.Expr} {r : RExpr} (h : PE X m e₀ r)
    {a m₀ ev r' m'} (hv : VolStep L a r m₀ ev r' m') : False := by
  cases hv with
  | load hvol => simp [h.load_ty.1] at hvol
  | store => cases h

theorem PE.not_volRedex {es : Array LeanCFrontend.Ast.EnumInfo} {X : Ctx} {m : Mem} {e₀ : Ast.Expr} {r : RExpr} (h : PE X m e₀ r) {T}
    (hvr : VolRedex T es r) : False := by
  cases h with
  | load hpv hk =>
    have := (PE.load hpv hk).load_ty.1
    rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [VolRedex, this] at hvr
  | pload hpv hk =>
    have := (PE.pload hpv hk).load_ty.1
    rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [VolRedex, this] at hvr
  | @conv k _ _ _ _ _ _ _ _ hk₁ => revert hvr hk₁; cases k <;> simp [VolRedex, intConvKind]
  | dload hpv hk =>
    have := (PE.dload hpv hk).load_ty.1
    rcases hk.deref_cases with rfl | ⟨_, rfl, -⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [VolRedex, this] at hvr
  | mload hpv hk =>
    have := (PE.mload hpv hk).load_ty.1
    rcases hk.member_cases with rfl | ⟨_, rfl, -⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [VolRedex, this] at hvr
  | mpload hpv hk =>
    have := (PE.mpload hpv hk).load_ty.1
    rcases hk.member_cases with rfl | ⟨_, rfl, -⟩ | ⟨_, _, _, _, rfl⟩ <;> simp [VolRedex, this] at hvr
  | _ => simp [VolRedex] at hvr

theorem PE.not_atomicStep {X Y : Ctx} {m : Mem} {e₀ : Ast.Expr} {r : RExpr} (h : PE X m e₀ r)
    {m₀ acc r' m'} (ha : AtomicStep Y r m₀ acc r' m') : False := by
  cases h <;> cases ha

theorem PE.not_atomicVolStep {L : Linked} {X : Ctx} {m : Mem} {e₀ : Ast.Expr} {r : RExpr} (h : PE X m e₀ r)
    {a m₀ ev r' m'} (ha : AtomicVolStep L a r m₀ ev r' m') : False := by
  cases h <;> cases ha

theorem PE.not_atomicRedex {es : Array LeanCFrontend.Ast.EnumInfo} {X : Ctx} {m : Mem} {e₀ : Ast.Expr} {r : RExpr} (h : PE X m e₀ r) {T}
    (ha : AtomicRedex T es r) : False := by
  cases h <;> simp [AtomicRedex, AtomicNodeIn] at ha

theorem PE.not_atomicUBSome {X Y : Ctx} {m m' : Mem} {e₀ : Ast.Expr} {r : RExpr} (h : PE X m e₀ r)
    (ha : AtomicUBSome Y r m') : False := by
  cases h <;> cases ha

theorem PE.not_aggNodeIn {es : Array LeanCFrontend.Ast.EnumInfo} {X : Ctx} {m : Mem} {e₀ : Ast.Expr} {n ty kids} (h : PE X m e₀ (.op n ty kids)) {T cs}
    (hagg : AggNodeIn T cs es n ty kids) : False := by
  cases h with
  | load hpv hk =>
    obtain ⟨-, ⟨ik, htk⟩ | ⟨q, htk⟩⟩ := (PE.load hpv hk).load_ty <;> simp [AggNodeIn, htk] at hagg
  | pload hpv hk =>
    obtain ⟨-, ⟨ik, htk⟩ | ⟨q, htk⟩⟩ := (PE.pload hpv hk).load_ty <;> simp [AggNodeIn, htk] at hagg
  | @conv k _ _ _ _ _ _ _ _ hk₁ hv =>
    obtain ⟨⟨ie, hie⟩, ⟨k₂, htk⟩, -⟩ := conv_facts hk₁ hv
    revert hagg hk₁; cases k <;> simp [AggNodeIn, intConvKind, hie]
  | dload hv hk =>
    obtain ⟨-, ⟨ik, htk⟩ | ⟨q, htk⟩⟩ := (PE.dload hv hk).load_ty <;> simp [AggNodeIn, htk] at hagg
  | mload hv hk =>
    obtain ⟨-, ⟨ik, htk⟩ | ⟨q, htk⟩⟩ := (PE.mload hv hk).load_ty <;> simp [AggNodeIn, htk] at hagg
  | mpload hv hk =>
    obtain ⟨-, ⟨ik, htk⟩ | ⟨q, htk⟩⟩ := (PE.mpload hv hk).load_ty <;> simp [AggNodeIn, htk] at hagg
  | member hv =>
    obtain ⟨q, hq⟩ := isSome_iff'.mp hv
    obtain ⟨q₀, hq₀, -⟩ := locVal_member_inv hq
    rcases locVal_cases hq₀ with ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, _, rfl, -⟩ | ⟨_, _, _, _, _, rfl⟩ <;>
      simp [AggNodeIn, Ast.Expr.cat] at hagg
  | _ => simp [AggNodeIn] at hagg

theorem PE.not_volRMW {es : Array LeanCFrontend.Ast.EnumInfo} {X : Ctx} {m : Mem} {e₀ : Ast.Expr} {r : RExpr} (h : PE X m e₀ r) {T P m₀ evs r' m'}
    (hv : VolRMW T es P r m₀ evs r' m') : False := by
  cases h <;> cases hv

theorem PE.not_volRMWRedex {es : Array LeanCFrontend.Ast.EnumInfo} {X : Ctx} {m : Mem} {e₀ : Ast.Expr} {r : RExpr} (h : PE X m e₀ r) {T}
    (hvr : VolRMWRedex T es r) : False := by
  cases h with
  | load _ hk => rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [VolRMWRedex] at hvr
  | pload _ hk => rcases hk.var_cases with rfl | ⟨_, _, rfl⟩ <;> simp [VolRMWRedex] at hvr
  | @conv k _ _ _ _ _ _ _ _ hk₁ => revert hvr hk₁; cases k <;> simp [VolRMWRedex, intConvKind]
  | _ => simp [VolRMWRedex] at hvr

/-- **The steps of a partly evaluated expression.** -/
theorem step_PE {L : Linked} {E : EnvSpec} {log : List Event} {e : Ast.Expr} {r : RExpr} {c : ExprCont}
    {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (h : PE ⟨L, a⟩ m e r) (hd : r.done = none)
    (hc : NotAsm c) {l : Option Event} {s : State} (hs : Step L E log (.expr r c k a stk m) l s) :
    l = none ∧ ∃ r', s = .expr r' c k a stk m ∧ PE ⟨L, a⟩ m e r' ∧ W r' < W r := by
  cases hs
  all_goals first
    | (simp [RExpr.done] at hd; done)
    | (exact absurd rfl (hc _ _ _ _ _))
    | skip
  case tmpsEnd hdone => simp [hd] at hdone
  case asmConflictTmpsUB hx => exact absurd hx (hc.noConflict _)
  case asmVolRMWConflictTmpsUB => exact absurd ‹ExprCont.asmConflict _ _› (hc.noConflict _)
  case exprStep =>
    rename_i r₀ x r' m' hnc hpr hr
    have hp : Plug r r₀ x r' := by
      unfold PlugRed at hpr
      split at hpr
      · rename_i hb
        obtain ⟨e₀, he₀⟩ := plugRet_PE hpr h
        simp [he₀.not_builtin] at hb
      · exact hpr
    obtain ⟨e₀, he₀, back⟩ := plug_PE hp h
    obtain ⟨rfl, hx, hw⟩ := red_PE he₀ hr
    exact ⟨rfl, _, rfl, back hx, plug_W hp hw⟩
  all_goals exfalso
  case alloca => obtain ⟨e₀, he₀⟩ := plugRet_PE ‹PlugRet _ _ _ _› h; cases he₀
  case allocaUB => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; cases he₀
  case exprUB =>
    obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h
    exact ‹¬ ∃ _ _, _› (progress_slice (cellsEq_refl m) he₀ ‹RedInSlice _ _ _›)
  case exprUBSome => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; exact he₀.not_redUB ‹RedUB _ _ _›
  case exprConflictUB => exact h.not_exprConflict ‹ExprConflict _›
  case call => exact not_callStep h ‹CallStep _ _ _ _ _ _ _ _ _ _ _›
  case trap => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; cases he₀
  case vol => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; exact he₀.not_volStep ‹VolStep _ _ _ _ _ _ _›
  case volUB => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; exact he₀.not_volRedex ‹VolRedex _ _ _›
  case atomic => obtain ⟨e₀, he₀⟩ := plugRet_PE ‹PlugRet _ _ _ _› h; exact he₀.not_atomicStep ‹AtomicStep _ _ _ _ _ _›
  case atomicVol =>
    obtain ⟨e₀, he₀⟩ := plugRet_PE ‹PlugRet _ _ _ _› h; exact he₀.not_atomicVolStep ‹AtomicVolStep _ _ _ _ _ _ _›
  case atomicUB => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; exact he₀.not_atomicRedex ‹AtomicRedex _ _ _›
  case atomicVolUB | atomicHitUB => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; exact he₀.not_atomicRedex ‹AtomicRedex _ _ _›
  case atomicUBSome => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; exact he₀.not_atomicUBSome ‹AtomicUBSome _ _ _›
  case callUB => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; cases he₀
  case callPreUB => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; cases he₀
  case callPreCompUB => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; cases he₀
  case exprAggUB => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; exact he₀.not_aggNodeIn ‹AggNodeIn _ _ _ _ _ _›
  case stmtExprS => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; exact he₀.not_src_stmtExpr
  case stmtExprUB => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; exact he₀.not_src_stmtExpr
  case volRMW => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug2 _ _ _ _ _ _›.plug h; exact he₀.not_volRMW ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWReadConflictUB =>
    obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug2 _ _ _ _ _ _›.plug h; exact he₀.not_volRMW ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWUB => obtain ⟨e₀, he₀, -⟩ := plug_PE ‹Plug _ _ _ _› h; exact he₀.not_volRMWRedex ‹VolRMWRedex _ _ _›

/-- **A partly evaluated expression has a step.** -/
theorem step_PE_exists {L : Linked} {E : EnvSpec} {log : List Event} {e : Ast.Expr} {r : RExpr} {c : ExprCont}
    {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (h : PE ⟨L, a⟩ m e r) (hd : r.done = none) :
    ∃ s, Step L E log (.expr r c k a stk m) none s := by
  obtain ⟨r₀, x, r', hp, ⟨e₀, he₀⟩, hr⟩ := exists_red h hd
  refine ⟨.expr r' c k a stk m, .exprStep (e' := r') h.not_exprConflict ?_ hr⟩
  unfold PlugRed; simp only [he₀.not_builtin, Bool.false_eq_true, ↓reduceIte]; exact hp

/-- The value a pure expression evaluates to, in the state it ends in. -/
def ValOut (L : Linked) (a : Act) (m : Mem) (e : Ast.Expr) (c : ExprCont) (k : Cont) (stk : List Frame)
    (s : State) : Prop :=
  ∃ v fp, pureVal ⟨L, a⟩ m e = some v ∧ Reads fp ∧ s = .expr (.val (.int v) fp) c k a stk m

/-- **A pure expression evaluates silently to its value** (`pureVal`),
leaving the memory as it is. -/
theorem exec_PE {L : Linked} {E : EnvSpec} {log : List Event} {e : Ast.Expr} {c : ExprCont}
    {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (hc : NotAsm c) (hv : (pureVal ⟨L, a⟩ m e).isSome) :
    ∀ r, PE ⟨L, a⟩ m e r → Exec L E log (ValOut L a m e c k stk) (.expr r c k a stk m) := by
  intro r
  induction hw : W r using Nat.strongRecOn generalizing r with
  | ind n ih =>
    intro h
    cases hd : r.done with
    | some fp =>
      obtain ⟨v, fp', hv', hf, rfl⟩ := h.done_val (by simp [hd]) hv
      exact .done ⟨v, fp', hv', hf, rfl⟩
    | none =>
      refine .step (step_PE_exists h hd) (fun l s hs => (step_PE h hd hc hs).1) ?_
      intro s hs
      obtain ⟨-, r', rfl, h', hw'⟩ := step_PE h hd hc hs
      exact ih _ (hw ▸ hw') r' rfl h'

/-- From the source expression. -/
theorem exec_pure {L : Linked} {E : EnvSpec} {log : List Event} {e : Ast.Expr} {c : ExprCont}
    {k : Cont} {a : Act} {stk : List Frame} {m : Mem} (hc : NotAsm c) (hv : (pureVal ⟨L, a⟩ m e).isSome) :
    Exec L E log (ValOut L a m e c k stk) (.expr (.src e) c k a stk m) :=
  exec_PE hc hv _ (.src (.inl hv))

/-! ### Redexes with only ordinary steps -/

/-- A redex with only ordinary steps in memory `m`: no builtin, call,
volatile access, atomic, structure value or statement expression, not
undefined, and with a step if it is of the slice. `Inert` is a property
of the redex alone: a state's steps are only `Step.exprStep` when, as
well, its expression is not done (a done one takes the continuation's
rule, `Step.discardV` say), every redex position of it is `Inert`, it
has no unsequenced conflict and its continuation is not an assembly
operand's (`step_inert`). -/
structure Inert (L : Linked) (a : Act) (m : Mem) (r : RExpr) : Prop where
  notBuiltin : r.isBuiltin = false
  notCall : ∀ fn args fty gen ty kids, r ≠ .op (.call fn args fty gen) ty kids
  notVol : ∀ m₀ ev r' m', ¬ VolStep L a r m₀ ev r' m'
  notVolRedex : ¬ VolRedex L.target (L.enums a.unit) r
  notAtomic : ∀ Y m₀ acc r' m', ¬ AtomicStep Y r m₀ acc r' m'
  notAtomicVol : ∀ a' m₀ ev r' m', ¬ AtomicVolStep L a' r m₀ ev r' m'
  notAtomicRedex : ¬ AtomicRedex L.target (L.enums a.unit) r
  notAtomicUBSome : ∀ Y m₀, ¬ AtomicUBSome Y r m₀
  notAgg : ∀ n ty kids, r = .op n ty kids → ¬ AggNodeIn L.target (L.comps a.unit) (L.enums a.unit) n ty kids
  notStmtExpr : ∀ xs body v ty cat loc, r ≠ .src (.mk (.stmtExpr xs body v) ty cat loc)
  notVolRMW : ∀ T es P m₀ evs r' m', ¬ VolRMW T es P r m₀ evs r' m'
  notVolRMWRedex : ¬ VolRMWRedex L.target (L.enums a.unit) r
  notUB : ¬ RedUB ⟨L, a⟩ r m
  slice : RedInSlice L.target (L.enums a.unit) r → ∃ r' m', Red ⟨L, a⟩ r m r' m'

theorem PE.inert {L : Linked} {a : Act} {m : Mem} {e : Ast.Expr} {r : RExpr} (h : PE ⟨L, a⟩ m e r) : Inert L a m r where
  notBuiltin := h.not_builtin
  notCall := by intro _ _ _ _ _ _ he; subst he; cases h
  notVol := fun _ _ _ _ hv => h.not_volStep hv
  notVolRedex := h.not_volRedex
  notAtomic := fun _ _ _ _ _ ha => h.not_atomicStep ha
  notAtomicVol := fun _ _ _ _ _ ha => h.not_atomicVolStep ha
  notAtomicRedex := h.not_atomicRedex
  notAtomicUBSome := fun _ _ ha => h.not_atomicUBSome ha
  notAgg := by intro _ _ _ he; subst he; exact h.not_aggNodeIn
  notStmtExpr := by intro _ _ _ _ _ _ he; subst he; exact h.not_src_stmtExpr
  notVolRMW := fun _ _ _ _ _ _ _ hv => h.not_volRMW hv
  notVolRMWRedex := h.not_volRMWRedex
  notUB := h.not_redUB
  slice := progress_slice (cellsEq_refl m) h

/-! ### Redexes whose structure nodes have steps -/

/-- As `Inert`, but a node on structure or union values (`AggNodeIn`)
is allowed when, with its operands evaluated, it has a step in every
memory with more addresses revealed (`Mem.RevealMore`), so that
`Step.exprAggUB` does not apply. -/
structure InertA (L : Linked) (a : Act) (m : Mem) (r : RExpr) : Prop where
  notBuiltin : r.isBuiltin = false
  notCall : ∀ fn args fty gen ty kids, r ≠ .op (.call fn args fty gen) ty kids
  notVol : ∀ m₀ ev r' m', ¬ VolStep L a r m₀ ev r' m'
  notVolRedex : ¬ VolRedex L.target (L.enums a.unit) r
  notAtomic : ∀ Y m₀ acc r' m', ¬ AtomicStep Y r m₀ acc r' m'
  notAtomicVol : ∀ a' m₀ ev r' m', ¬ AtomicVolStep L a' r m₀ ev r' m'
  notAtomicRedex : ¬ AtomicRedex L.target (L.enums a.unit) r
  notAtomicUBSome : ∀ Y m₀, ¬ AtomicUBSome Y r m₀
  aggStep : ∀ n ty kids, r = .op n ty kids → (∀ k ∈ kids, k.done.isSome) →
    AggNodeIn L.target (L.comps a.unit) (L.enums a.unit) n ty kids → ∀ m₁, Mem.RevealMore m m₁ →
    ∃ r' m', Red ⟨L, a⟩ r m₁ r' m'
  notStmtExpr : ∀ xs body v ty cat loc, r ≠ .src (.mk (.stmtExpr xs body v) ty cat loc)
  notVolRMW : ∀ T es P m₀ evs r' m', ¬ VolRMW T es P r m₀ evs r' m'
  notVolRMWRedex : ¬ VolRMWRedex L.target (L.enums a.unit) r
  notUB : ¬ RedUB ⟨L, a⟩ r m
  slice : RedInSlice L.target (L.enums a.unit) r → ∃ r' m', Red ⟨L, a⟩ r m r' m'

theorem Inert.toA {L : Linked} {a : Act} {m : Mem} {r : RExpr} (h : Inert L a m r) : InertA L a m r where
  notBuiltin := h.notBuiltin
  notCall := h.notCall
  notVol := h.notVol
  notVolRedex := h.notVolRedex
  notAtomic := h.notAtomic
  notAtomicVol := h.notAtomicVol
  notAtomicRedex := h.notAtomicRedex
  notAtomicUBSome := h.notAtomicUBSome
  aggStep := fun n ty kids he _ hagg => absurd hagg (h.notAgg n ty kids he)
  notStmtExpr := h.notStmtExpr
  notVolRMW := h.notVolRMW
  notVolRMWRedex := h.notVolRMWRedex
  notUB := h.notUB
  slice := h.slice

/-- **The steps of an expression whose every redex is `InertA`**:
ordinary `Red` steps. -/
theorem step_inertA {L : Linked} {E : EnvSpec} {log : List Event} {r : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem}
    (hp : ∀ r₀ x r', Plug r r₀ x r' → InertA L a m r₀) (hpr : ∀ r₀ x r', PlugRet r r₀ x r' → InertA L a m r₀)
    (hnc : ¬ ExprConflict r) (hd : r.done = none) (hc : NotAsm c)
    {l : Option Event} {s : State} (hs : Step L E log (.expr r c k a stk m) l s) :
    l = none ∧ ∃ r₀ x r' m', Plug r r₀ x r' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ s = .expr r' c k a stk m' := by
  cases hs
  all_goals first
    | (simp [RExpr.done] at hd; done)
    | (exact absurd rfl (hc _ _ _ _ _))
    | skip
  case tmpsEnd hdone => simp [hd] at hdone
  case asmConflictTmpsUB hx => exact absurd hx (hc.noConflict _)
  case asmVolRMWConflictTmpsUB => exact absurd ‹ExprCont.asmConflict _ _› (hc.noConflict _)
  case exprStep =>
    rename_i r₀ x r' m' _ hplr hr
    have hp' : Plug r r₀ x r' := by
      unfold PlugRed at hplr
      split at hplr
      · rename_i hb
        simp [(hpr _ _ _ hplr).notBuiltin] at hb
      · exact hplr
    exact ⟨rfl, r₀, x, r', m', hp', hr, rfl⟩
  all_goals exfalso
  case alloca => exact absurd (hpr _ _ _ ‹PlugRet _ _ _ _›).notBuiltin (by simp [RExpr.isBuiltin])
  case allocaUB => exact absurd (hp _ _ _ ‹Plug _ _ _ _›).notBuiltin (by simp [RExpr.isBuiltin])
  case exprUB =>
    exact ‹¬ ∃ _ _, _› ((hp _ _ _ ‹Plug _ _ _ _›).slice ‹RedInSlice _ _ _›)
  case exprUBSome => exact (hp _ _ _ ‹Plug _ _ _ _›).notUB ‹RedUB _ _ _›
  case exprConflictUB => exact hnc ‹ExprConflict _›
  case call =>
    cases ‹CallStep _ _ _ _ _ _ _ _ _ _ _› <;>
      exact (hp _ _ _ ‹Plug _ (.op (.call _ _ _ _) _ _) _ _›).notCall _ _ _ _ _ _ rfl
  case trap => exact absurd (hp _ _ _ ‹Plug _ _ _ _›).notBuiltin (by simp [RExpr.isBuiltin])
  case vol => exact (hp _ _ _ ‹Plug _ _ _ _›).notVol _ _ _ _ ‹VolStep _ _ _ _ _ _ _›
  case volUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notVolRedex ‹VolRedex _ _ _›
  case atomic => exact (hpr _ _ _ ‹PlugRet _ _ _ _›).notAtomic _ _ _ _ _ ‹AtomicStep _ _ _ _ _ _›
  case atomicVol => exact (hpr _ _ _ ‹PlugRet _ _ _ _›).notAtomicVol _ _ _ _ _ ‹AtomicVolStep _ _ _ _ _ _ _›
  case atomicUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notAtomicRedex ‹AtomicRedex _ _ _›
  case atomicVolUB | atomicHitUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notAtomicRedex ‹AtomicRedex _ _ _›
  case atomicUBSome => exact (hp _ _ _ ‹Plug _ _ _ _›).notAtomicUBSome _ _ ‹AtomicUBSome _ _ _›
  case callUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notCall _ _ _ _ _ _ rfl
  case callPreUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notCall _ _ _ _ _ _ rfl
  case callPreCompUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notCall _ _ _ _ _ _ rfl
  case exprAggUB =>
    exact ‹¬ ∃ _ _, _› ((hp _ _ _ ‹Plug _ _ _ _›).aggStep _ _ _ rfl ‹∀ k ∈ _, _› ‹AggNodeIn _ _ _ _ _ _› _
      ‹Mem.RevealMore _ _›)
  case stmtExprS => exact (hp _ _ _ ‹Plug _ _ _ _›).notStmtExpr _ _ _ _ _ _ rfl
  case stmtExprUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notStmtExpr _ _ _ _ _ _ rfl
  case volRMW => exact (hp _ _ _ ‹Plug2 _ _ _ _ _ _›.plug).notVolRMW _ _ _ _ _ _ _ ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWReadConflictUB =>
    exact (hp _ _ _ ‹Plug2 _ _ _ _ _ _›.plug).notVolRMW _ _ _ _ _ _ _ ‹VolRMW _ _ _ _ _ _ _ _›
  case volRMWUB => exact (hp _ _ _ ‹Plug _ _ _ _›).notVolRMWRedex ‹VolRMWRedex _ _ _›

/-- **The steps of an expression whose every redex is inert**: ordinary
`Red` steps (`step_inertA`, an inert redex having no structure node). -/
theorem step_inert {L : Linked} {E : EnvSpec} {log : List Event} {r : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem}
    (hp : ∀ r₀ x r', Plug r r₀ x r' → Inert L a m r₀) (hpr : ∀ r₀ x r', PlugRet r r₀ x r' → Inert L a m r₀)
    (hnc : ¬ ExprConflict r) (hd : r.done = none) (hc : NotAsm c)
    {l : Option Event} {s : State} (hs : Step L E log (.expr r c k a stk m) l s) :
    l = none ∧ ∃ r₀ x r' m', Plug r r₀ x r' ∧ Red ⟨L, a⟩ r₀ m x m' ∧ s = .expr r' c k a stk m' :=
  step_inertA (fun _ _ _ h => (hp _ _ _ h).toA) (fun _ _ _ h => (hpr _ _ _ h).toA) hnc hd hc hs

end VerifiedCC.Logic
