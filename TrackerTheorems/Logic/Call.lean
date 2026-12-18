/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCLogic

/-!
# Calls

The steps of an expression whose redexes are inert or calls
(`step_calls`), and the facts about a call node they use.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C LeanCFrontend LeanCFrontend.Ast

/-- A call node none of whose operands is a pending store: only a call
step applies to it. -/
def CallNode (r : RExpr) : Prop :=
  ∃ fn args fty gen ty kids, r = .op (.call fn args fty gen) ty kids ∧
    ∀ (i : Nat) (st : PendStore) (k : RExpr), kids[i]? ≠ some (RExpr.pend st k)

section
variable {L : Linked} {a : Act} {m : Mem} {r : RExpr}

theorem CallNode.notBuiltin (h : CallNode r) : r.isBuiltin = false := by
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h; rfl

theorem CallNode.notRed (h : CallNode r) {X : Ctx} {x m'} : ¬ Red X r m x m' := by
  obtain ⟨_, _, _, _, _, _, rfl, hk⟩ := h
  intro hr
  cases hr <;> simp_all [storeLhs, compoundLhs, liftThrough, vmStride]

theorem CallNode.notSlice (h : CallNode r) : ¬ RedInSlice L.target r := by
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h
  simp [RedInSlice, NodeInSlice]

theorem CallNode.notUB (h : CallNode r) {X : Ctx} : ¬ RedUB X r m := by
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h
  intro hr; cases hr <;> first
    | (simp_all [accessed, bfAccessed, vaAccessed, RedInSlice, NodeInSlice, NullptrRedex, compoundLhs]; done)
    | (rename_i hbf _ _; cases hbf; done)

theorem CallNode.notVol (h : CallNode r) {m₀ ev r' m'} : ¬ VolStep L r m₀ ev r' m' := by
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h; intro hv; cases hv

theorem CallNode.notVolRedex (h : CallNode r) : ¬ VolRedex L.target r := by
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h; simp [VolRedex]

theorem CallNode.notAtomic (h : CallNode r) {Y m₀ acc r' m'} : ¬ AtomicStep Y r m₀ acc r' m' := by
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h; intro hv; cases hv

theorem CallNode.notAtomicVol (h : CallNode r) {a' m₀ ev r' m'} : ¬ AtomicVolStep L a' r m₀ ev r' m' := by
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h; intro hv; cases hv

theorem CallNode.notAtomicRedex (h : CallNode r) : ¬ AtomicRedex L.target r := by
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h; simp [AtomicRedex, AtomicNodeIn]

theorem CallNode.notAtomicUBSome (h : CallNode r) {Y m₀} : ¬ AtomicUBSome Y r m₀ := by
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h; intro hv; cases hv

theorem CallNode.notAgg (h : CallNode r) {n ty kids} (he : r = .op n ty kids) :
    ¬ AggNodeIn L.target (L.comps a.unit) n ty kids := by
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h; cases he; simp [AggNodeIn]

theorem CallNode.notVolRMW (h : CallNode r) {T P m₀ evs r' m'} : ¬ VolRMW T P r m₀ evs r' m' := by
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h; intro hv; cases hv

theorem CallNode.notVolRMWRedex (h : CallNode r) : ¬ VolRMWRedex L.target r := by
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h; simp [VolRMWRedex]

end

/-- An inert redex or a call node. -/
def InertOrCall (L : Linked) (a : Act) (m : Mem) (r : RExpr) : Prop := Inert L a m r ∨ CallNode r

theorem InertOrCall.notBuiltin {L a m r} (h : InertOrCall L a m r) : r.isBuiltin = false :=
  h.elim (·.notBuiltin) (·.notBuiltin)

/-- **The steps of an expression whose every redex is inert or a call**:
an ordinary `Red` step at an inert redex, or a call (`CallStep`). A ready
call has a step (`hcs`), so `Step.callUB` does not apply. -/
theorem step_calls {L : Linked} {E : EnvSpec} {log : List Event} {r : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem}
    (hp : ∀ r₀ x r', Plug r r₀ x r' → InertOrCall L a m r₀)
    (hpr : ∀ r₀ x r', PlugRet r r₀ x r' → InertOrCall L a m r₀)
    (hnc : ¬ ExprConflict r) (hd : r.done = none) (hc : NotAsm c)
    (hcs : ∀ fn args fty gen ty kids x e', Plug r (.op (.call fn args fty gen) ty kids) x e' →
      (∀ k ∈ kids, k.done.isSome) → r.rmwOpen = false → ∃ l s, CallStep L E log r c k a stk m l s)
    {l : Option Event} {s : State} (hs : Step L E log (.expr r c k a stk m) l s) :
    (l = none ∧ ∃ r₀ x r' m', Plug r r₀ x r' ∧ Inert L a m r₀ ∧ Red ⟨L, a⟩ r₀ m x m' ∧ s = .expr r' c k a stk m') ∨
      CallStep L E log r c k a stk m l s := by
  cases hs
  all_goals first
    | (simp [RExpr.done] at hd; done)
    | (exact absurd rfl (hc _ _ _ _ _))
    | skip
  case exprStep =>
    rename_i r₀ x r' m' _ hplr hr
    have hp' : Plug r r₀ x r' := by
      unfold PlugRed at hplr
      split at hplr
      · rename_i hb
        simp [(hpr _ _ _ hplr).notBuiltin] at hb
      · exact hplr
    rcases hp _ _ _ hp' with hi | hcn
    · exact .inl ⟨rfl, r₀, x, r', m', hp', hi, hr, rfl⟩
    · exact absurd hr hcn.notRed
  case call => exact .inr ‹_›
  all_goals exfalso
  case callUB =>
    exact ‹¬ ∃ _ _, CallStep _ _ _ _ _ _ _ _ _ _ _› (hcs _ _ _ _ _ _ _ _ ‹Plug _ _ _ _› ‹∀ k ∈ _, _›
      ‹RExpr.rmwOpen _ = false›)
  case alloca => exact absurd (hpr _ _ _ ‹PlugRet _ _ _ _›).notBuiltin (by simp [RExpr.isBuiltin])
  case allocaUB => exact absurd (hp _ _ _ ‹Plug _ _ _ _›).notBuiltin (by simp [RExpr.isBuiltin])
  case trap => exact absurd (hp _ _ _ ‹Plug _ _ _ _›).notBuiltin (by simp [RExpr.isBuiltin])
  case exprConflictUB => exact hnc ‹ExprConflict _›
  case exprUB =>
    rcases hp _ _ _ ‹Plug _ _ _ _› with hi | hcn
    · exact ‹¬ ∃ _ _, _› (hi.slice ‹RedInSlice _ _›)
    · exact hcn.notSlice ‹RedInSlice _ _›
  case exprUBSome => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notUB ‹RedUB _ _ _›) (·.notUB ‹RedUB _ _ _›)
  case vol => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notVol _ _ _ _ ‹VolStep _ _ _ _ _ _›) (·.notVol ‹VolStep _ _ _ _ _ _›)
  case volUB => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notVolRedex ‹VolRedex _ _›) (·.notVolRedex ‹VolRedex _ _›)
  case atomic => exact (hpr _ _ _ ‹PlugRet _ _ _ _›).elim (·.notAtomic _ _ _ _ _ ‹AtomicStep _ _ _ _ _ _›) (·.notAtomic ‹AtomicStep _ _ _ _ _ _›)
  case atomicVol => exact (hpr _ _ _ ‹PlugRet _ _ _ _›).elim (·.notAtomicVol _ _ _ _ _ ‹AtomicVolStep _ _ _ _ _ _ _›) (·.notAtomicVol ‹AtomicVolStep _ _ _ _ _ _ _›)
  case atomicUB => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notAtomicRedex ‹AtomicRedex _ _›) (·.notAtomicRedex ‹AtomicRedex _ _›)
  case atomicVolUB => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notAtomicRedex ‹AtomicRedex _ _›) (·.notAtomicRedex ‹AtomicRedex _ _›)
  case atomicUBSome => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notAtomicUBSome _ _ ‹AtomicUBSome _ _ _›) (·.notAtomicUBSome ‹AtomicUBSome _ _ _›)
  case exprAggUB => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notAgg _ _ _ rfl ‹AggNodeIn _ _ _ _ _›) (·.notAgg rfl ‹AggNodeIn _ _ _ _ _›)
  case stmtExprS =>
    rcases hp _ _ _ ‹Plug _ _ _ _› with hi | ⟨_, _, _, _, _, _, he, -⟩
    · exact hi.notStmtExpr _ _ _ _ _ _ rfl
    · cases he
  case stmtExprUB =>
    rcases hp _ _ _ ‹Plug _ _ _ _› with hi | ⟨_, _, _, _, _, _, he, -⟩
    · exact hi.notStmtExpr _ _ _ _ _ _ rfl
    · cases he
  case volRMW => exact (hp _ _ _ ‹Plug2 _ _ _ _ _ _›.plug).elim (·.notVolRMW _ _ _ _ _ _ ‹VolRMW _ _ _ _ _ _ _›) (·.notVolRMW ‹VolRMW _ _ _ _ _ _ _›)
  case volRMWReadConflictUB => exact (hp _ _ _ ‹Plug2 _ _ _ _ _ _›.plug).elim (·.notVolRMW _ _ _ _ _ _ ‹VolRMW _ _ _ _ _ _ _›) (·.notVolRMW ‹VolRMW _ _ _ _ _ _ _›)
  case volRMWUB => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notVolRMWRedex ‹VolRMWRedex _ _›) (·.notVolRMWRedex ‹VolRMWRedex _ _›)

