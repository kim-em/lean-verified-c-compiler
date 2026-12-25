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

/-- A call node none of whose operands is a pending store: the syntactic
shape, at which no ordinary redex reduction applies at the root. Which
call step applies (into a definition, to the environment, or
`Step.callUB`, a null designator say) is not said: a caller excludes
`callUB` by a separate premise, a `CallStep` of the expression. -/
def CallNode (r : RExpr) : Prop :=
  ∃ fn args fty gen ty kids, r = .op (.call fn args fty gen) ty kids ∧
    ∀ (i : Nat) (st : PendStore) (k : RExpr), kids[i]? ≠ some (RExpr.pend st k)

/-- A call node, whatever its operands: the syntactic shape, at which no
ordinary redex reduction applies at the root, even with a pending store
among the operands (a pending store does not lift through a call). -/
def CallAt (r : RExpr) : Prop :=
  ∃ fn args fty gen ty kids, r = .op (.call fn args fty gen) ty kids

theorem CallNode.toAt {r : RExpr} (h : CallNode r) : CallAt r := by
  obtain ⟨_, _, _, _, _, _, rfl, -⟩ := h; exact ⟨_, _, _, _, _, _, rfl⟩

section
variable {L : Linked} {a : Act} {m : Mem} {r : RExpr}

theorem CallAt.notBuiltin (h : CallAt r) : r.isBuiltin = false := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h; rfl

theorem CallAt.notRed (h : CallAt r) {X : Ctx} {x m'} : ¬ Red X r m x m' := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  intro hr
  cases hr <;> simp_all [storeLhs, compoundLhs, liftThrough, vmStride]

theorem CallAt.notSlice (h : CallAt r) : ¬ RedInSlice L.target (L.enums a.unit) r := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  simp [RedInSlice, NodeInSlice]

theorem CallAt.notUB (h : CallAt r) {X : Ctx} : ¬ RedUB X r m := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h
  intro hr; cases hr <;> first
    | (simp_all [accessed, bfAccessed, vaAccessed, RedInSlice, NodeInSlice, NullptrRedex, compoundLhs]; done)
    | (rename_i hbf _ _; cases hbf; done)

theorem CallAt.notVol (h : CallAt r) {a m₀ ev r' m'} : ¬ VolStep L a r m₀ ev r' m' := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h; intro hv; cases hv

theorem CallAt.notVolRedex (h : CallAt r) : ¬ VolRedex L.target (L.enums a.unit) r := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h; simp [VolRedex]

theorem CallAt.notAtomic (h : CallAt r) {Y m₀ acc r' m'} : ¬ AtomicStep Y r m₀ acc r' m' := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h; intro hv; cases hv

theorem CallAt.notAtomicVol (h : CallAt r) {a' m₀ ev r' m'} : ¬ AtomicVolStep L a' r m₀ ev r' m' := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h; intro hv; cases hv

theorem CallAt.notAtomicRedex (h : CallAt r) : ¬ AtomicRedex L.target (L.enums a.unit) r := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h; simp [AtomicRedex, AtomicNodeIn]

theorem CallAt.notAtomicUBSome (h : CallAt r) {Y m₀} : ¬ AtomicUBSome Y r m₀ := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h; intro hv; cases hv

theorem CallAt.notAgg (h : CallAt r) {n ty kids} (he : r = .op n ty kids) :
    ¬ AggNodeIn L.target (L.comps a.unit) (L.enums a.unit) n ty kids := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h; cases he; simp [AggNodeIn]

theorem CallAt.notVolRMW {es : Array LeanCFrontend.Ast.EnumInfo} (h : CallAt r) {T P m₀ evs r' m'} : ¬ VolRMW T es P r m₀ evs r' m' := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h; intro hv; cases hv

theorem CallAt.notVolRMWRedex (h : CallAt r) : ¬ VolRMWRedex L.target (L.enums a.unit) r := by
  obtain ⟨_, _, _, _, _, _, rfl⟩ := h; simp [VolRMWRedex]


theorem CallNode.notBuiltin (h : CallNode r) : r.isBuiltin = false :=
  h.toAt.notBuiltin
theorem CallNode.notRed (h : CallNode r) {X : Ctx} {x m'} : ¬ Red X r m x m' :=
  h.toAt.notRed
theorem CallNode.notSlice (h : CallNode r) : ¬ RedInSlice L.target (L.enums a.unit) r :=
  h.toAt.notSlice
theorem CallNode.notUB (h : CallNode r) {X : Ctx} : ¬ RedUB X r m :=
  h.toAt.notUB
theorem CallNode.notVol (h : CallNode r) {a m₀ ev r' m'} : ¬ VolStep L a r m₀ ev r' m' :=
  h.toAt.notVol
theorem CallNode.notVolRedex (h : CallNode r) : ¬ VolRedex L.target (L.enums a.unit) r :=
  h.toAt.notVolRedex
theorem CallNode.notAtomic (h : CallNode r) {Y m₀ acc r' m'} : ¬ AtomicStep Y r m₀ acc r' m' :=
  h.toAt.notAtomic
theorem CallNode.notAtomicVol (h : CallNode r) {a' m₀ ev r' m'} : ¬ AtomicVolStep L a' r m₀ ev r' m' :=
  h.toAt.notAtomicVol
theorem CallNode.notAtomicRedex (h : CallNode r) : ¬ AtomicRedex L.target (L.enums a.unit) r :=
  h.toAt.notAtomicRedex
theorem CallNode.notAtomicUBSome (h : CallNode r) {Y m₀} : ¬ AtomicUBSome Y r m₀ :=
  h.toAt.notAtomicUBSome
theorem CallNode.notAgg (h : CallNode r) {n ty kids} (he : r = .op n ty kids) :
    ¬ AggNodeIn L.target (L.comps a.unit) (L.enums a.unit) n ty kids :=
  h.toAt.notAgg he
theorem CallNode.notVolRMW {es : Array LeanCFrontend.Ast.EnumInfo} (h : CallNode r) {T P m₀ evs r' m'} : ¬ VolRMW T es P r m₀ evs r' m' :=
  h.toAt.notVolRMW
theorem CallNode.notVolRMWRedex (h : CallNode r) : ¬ VolRMWRedex L.target (L.enums a.unit) r :=
  h.toAt.notVolRMWRedex

end

/-- An inert redex or a call node. -/
def InertOrCall (L : Linked) (a : Act) (m : Mem) (r : RExpr) : Prop := Inert L a m r ∨ CallNode r

theorem InertOrCall.notBuiltin {L a m r} (h : InertOrCall L a m r) : r.isBuiltin = false :=
  h.elim (·.notBuiltin) (·.notBuiltin)

/-- Every contract of `E` has the trivial precondition (`Contract.pre`
holds of every call), so `Step.callPreUB`, the undefined call at a
placement where the precondition fails, never applies. -/
class _root_.VerifiedCC.C.EnvSpec.PreTrue (E : EnvSpec) : Prop where
  pre : ∀ sym std log args sv, (E.contract sym).pre std log args sv

/-- **The precondition of every ready external call holds** (the
obligation replacing `EnvSpec.PreTrue`, docs/design/TRACKER-THEOREMS.md
section 12, PR 4): for every ready call redex of `r` whose designator
is a function block of the environment, at every outcome of passing and
sharing its arguments and resolving the shared bytes' fragments
(`ToAbiList`, `Mem.ExposeClosure`, `Mem.RevealShared`), the callee's
contract's precondition holds of the memory the call hands over, with
the arguments as `Mem.argViewsAt` presents them. It
quantifies over more candidates than `Step.callPreUB` applies to (a
dead block, say), and implies the precondition in each case that
applies: so `Step.callPreUB` has no step from `r`, whichever ready call
and placement a step would take. Where the call's preparation has a
placement-free shape (`ExtPrepShape`), the precondition holds at some
completion of it (`ExtPreSome`), so `Step.callPreCompUB` has no step
either. -/
def PreOK (L : Linked) (E : EnvSpec) (log : List Event) (r : RExpr) (a : Act) (m : Mem) : Prop :=
  (∀ fn args fty gen ty kids e' p vs fps b blk sym m₁ abis m₂ m₃,
    Plug r (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
    valsOf kids = some (.ptr p :: vs, fps) → (∃ s, m.norm p = .blk b 0 s) → m.blocks b = some blk →
    blk.kind = .function none sym →
    ToAbiList L.target (L.comps a.unit) (L.enums a.unit) m ((args.toList.map (·.ty.ty)).zip vs) m₁ abis →
    m₁.ExposeClosure vs m₂ → m₂.RevealShared m₃ →
    (E.contract sym).pre (L.profile a.unit).std (Event.eraseLog (m₃.histView log))
      (m₃.argViewsAt L.target (L.comps a.unit) (L.enums a.unit) (args.toList.map (·.ty.ty)) vs) m₃.sharedView) ∧
  ∀ fn args fty gen ty kids e' p vs fps b s blk sym,
    Plug r (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' →
    valsOf kids = some (.ptr p :: vs, fps) → m.norm p = .blk b 0 s → m.blocks b = some blk →
    blk.kind = .function none sym →
    ExtPrepShape L a.unit m (args.toList.map (·.ty.ty)) vs →
    ExtPreSome L E log a.unit sym m (args.toList.map (·.ty.ty)) vs

theorem PreOK.of_preTrue {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {r : RExpr} {a : Act} {m : Mem} :
    PreOK L E log r a m :=
  ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => EnvSpec.PreTrue.pre _ _ _ _ _,
    fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ⟨f, m₁, abis, m₂, h0, h1, h2, h3⟩ =>
      ⟨f, m₁, abis, m₂, fun _ => 0, fun _ _ => some 0, h0, h1, h2, h3, EnvSpec.PreTrue.pre _ _ _ _ _⟩⟩

/-- `step_calls` for redexes inert or at a call node whatever its operands
(`CallAt`, a pending store among them allowed). -/
theorem step_callsAP {L : Linked} {E : EnvSpec} {log : List Event} {r : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} (hpre : PreOK L E log r a m)
    (hp : ∀ r₀ x r', Plug r r₀ x r' → Inert L a m r₀ ∨ CallAt r₀)
    (hpr : ∀ r₀ x r', PlugRet r r₀ x r' → Inert L a m r₀ ∨ CallAt r₀)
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
  case tmpsEnd h => simp [hd] at h
  case asmConflictTmpsUB hx => exact absurd hx (hc.noConflict _)
  case asmVolRMWConflictTmpsUB => exact absurd ‹ExprCont.asmConflict _ _› (hc.noConflict _)
  case exprStep =>
    rename_i r₀ x r' m' _ hplr hr
    have hp' : Plug r r₀ x r' := by
      unfold PlugRed at hplr
      split at hplr
      · rename_i hb
        simp [((hpr _ _ _ hplr).elim (·.notBuiltin) (·.notBuiltin))] at hb
      · exact hplr
    rcases hp _ _ _ hp' with hi | hcn
    · exact .inl ⟨rfl, r₀, x, r', m', hp', hi, hr, rfl⟩
    · exact absurd hr hcn.notRed
  case call => exact .inr ‹_›
  all_goals exfalso
  case callPreUB =>
    exact ‹¬ (E.contract _).pre _ _ _ _› (hpre.1 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹Plug _ _ _ _› ‹valsOf _ = _›
      ⟨_, ‹Mem.norm _ _ = _›⟩ ‹Mem.blocks _ _ = some _› ‹Block.kind _ = _› ‹ToAbiList _ _ _ _ _ _ _› ‹Mem.ExposeClosure _ _ _›
      ‹Mem.RevealShared _ _›)
  case callPreCompUB =>
    exact ‹¬ ExtPreSome _ _ _ _ _ _ _ _› (hpre.2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ ‹Plug _ _ _ _› ‹valsOf _ = _›
      ‹Mem.norm _ _ = _› ‹Mem.blocks _ _ = some _› ‹Block.kind _ = _› ‹ExtPrepShape _ _ _ _ _›)
  case callUB =>
    exact ‹¬ ∃ _ _, CallStep _ _ _ _ _ _ _ _ _ _ _› (hcs _ _ _ _ _ _ _ _ ‹Plug _ _ _ _› ‹∀ k ∈ _, _›
      ‹RExpr.rmwOpen _ = false›)
  case alloca => exact absurd ((hpr _ _ _ ‹PlugRet _ _ _ _›).elim (·.notBuiltin) (·.notBuiltin)) (by simp [RExpr.isBuiltin])
  case allocaUB => exact absurd ((hp _ _ _ ‹Plug _ _ _ _›).elim (·.notBuiltin) (·.notBuiltin)) (by simp [RExpr.isBuiltin])
  case trap => exact absurd ((hp _ _ _ ‹Plug _ _ _ _›).elim (·.notBuiltin) (·.notBuiltin)) (by simp [RExpr.isBuiltin])
  case exprConflictUB => exact hnc ‹ExprConflict _›
  case exprUB =>
    rcases hp _ _ _ ‹Plug _ _ _ _› with hi | hcn
    · exact ‹¬ ∃ _ _, _› (hi.slice ‹RedInSlice _ _ _›)
    · exact hcn.notSlice ‹RedInSlice _ _ _›
  case exprUBSome => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notUB ‹RedUB _ _ _›) (·.notUB ‹RedUB _ _ _›)
  case vol => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notVol _ _ _ _ ‹VolStep _ _ _ _ _ _ _›) (·.notVol ‹VolStep _ _ _ _ _ _ _›)
  case volUB => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notVolRedex ‹VolRedex _ _ _›) (·.notVolRedex ‹VolRedex _ _ _›)
  case atomic => exact (hpr _ _ _ ‹PlugRet _ _ _ _›).elim (·.notAtomic _ _ _ _ _ ‹AtomicStep _ _ _ _ _ _›) (·.notAtomic ‹AtomicStep _ _ _ _ _ _›)
  case atomicVol => exact (hpr _ _ _ ‹PlugRet _ _ _ _›).elim (·.notAtomicVol _ _ _ _ _ ‹AtomicVolStep _ _ _ _ _ _ _›) (·.notAtomicVol ‹AtomicVolStep _ _ _ _ _ _ _›)
  case atomicUB => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notAtomicRedex ‹AtomicRedex _ _ _›) (·.notAtomicRedex ‹AtomicRedex _ _ _›)
  case atomicVolUB | atomicHitUB => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notAtomicRedex ‹AtomicRedex _ _ _›) (·.notAtomicRedex ‹AtomicRedex _ _ _›)
  case atomicUBSome => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notAtomicUBSome _ _ ‹AtomicUBSome _ _ _›) (·.notAtomicUBSome ‹AtomicUBSome _ _ _›)
  case exprAggUB => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notAgg _ _ _ rfl ‹AggNodeIn _ _ _ _ _ _›) (·.notAgg rfl ‹AggNodeIn _ _ _ _ _ _›)
  case stmtExprS =>
    rcases hp _ _ _ ‹Plug _ _ _ _› with hi | ⟨_, _, _, _, _, _, he⟩
    · exact hi.notStmtExpr _ _ _ _ _ _ rfl
    · cases he
  case stmtExprUB =>
    rcases hp _ _ _ ‹Plug _ _ _ _› with hi | ⟨_, _, _, _, _, _, he⟩
    · exact hi.notStmtExpr _ _ _ _ _ _ rfl
    · cases he
  case volRMW => exact (hp _ _ _ ‹Plug2 _ _ _ _ _ _›.plug).elim (·.notVolRMW _ _ _ _ _ _ _ ‹VolRMW _ _ _ _ _ _ _ _›) (·.notVolRMW ‹VolRMW _ _ _ _ _ _ _ _›)
  case volRMWReadConflictUB => exact (hp _ _ _ ‹Plug2 _ _ _ _ _ _›.plug).elim (·.notVolRMW _ _ _ _ _ _ _ ‹VolRMW _ _ _ _ _ _ _ _›) (·.notVolRMW ‹VolRMW _ _ _ _ _ _ _ _›)
  case volRMWUB => exact (hp _ _ _ ‹Plug _ _ _ _›).elim (·.notVolRMWRedex ‹VolRMWRedex _ _ _›) (·.notVolRMWRedex ‹VolRMWRedex _ _ _›)
/-- `step_callsAP` where every precondition holds (`EnvSpec.PreTrue`). -/
theorem step_callsA {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {r : RExpr} {c : ExprCont} {k : Cont}
    {a : Act} {stk : List Frame} {m : Mem}
    (hp : ∀ r₀ x r', Plug r r₀ x r' → Inert L a m r₀ ∨ CallAt r₀)
    (hpr : ∀ r₀ x r', PlugRet r r₀ x r' → Inert L a m r₀ ∨ CallAt r₀)
    (hnc : ¬ ExprConflict r) (hd : r.done = none) (hc : NotAsm c)
    (hcs : ∀ fn args fty gen ty kids x e', Plug r (.op (.call fn args fty gen) ty kids) x e' →
      (∀ k ∈ kids, k.done.isSome) → r.rmwOpen = false → ∃ l s, CallStep L E log r c k a stk m l s)
    {l : Option Event} {s : State} (hs : Step L E log (.expr r c k a stk m) l s) :
    (l = none ∧ ∃ r₀ x r' m', Plug r r₀ x r' ∧ Inert L a m r₀ ∧ Red ⟨L, a⟩ r₀ m x m' ∧ s = .expr r' c k a stk m') ∨
      CallStep L E log r c k a stk m l s :=
  step_callsAP .of_preTrue hp hpr hnc hd hc hcs hs

/-- **The steps of an expression whose every redex is inert or a call**:
an ordinary `Red` step at an inert redex, or a call (`CallStep`). The
premise `hcs` gives, for a ready call node, a `CallStep` of the whole
expression, not of that call: it is not tied to the call's position, so
it shows that `Step.callUB` (which needs no call step at all) does not
apply, not that each ready call can proceed (with two ready calls, one a
null designator, the other's step meets it). -/
theorem step_calls {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {r : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem}
    (hp : ∀ r₀ x r', Plug r r₀ x r' → InertOrCall L a m r₀)
    (hpr : ∀ r₀ x r', PlugRet r r₀ x r' → InertOrCall L a m r₀)
    (hnc : ¬ ExprConflict r) (hd : r.done = none) (hc : NotAsm c)
    (hcs : ∀ fn args fty gen ty kids x e', Plug r (.op (.call fn args fty gen) ty kids) x e' →
      (∀ k ∈ kids, k.done.isSome) → r.rmwOpen = false → ∃ l s, CallStep L E log r c k a stk m l s)
    {l : Option Event} {s : State} (hs : Step L E log (.expr r c k a stk m) l s) :
    (l = none ∧ ∃ r₀ x r' m', Plug r r₀ x r' ∧ Inert L a m r₀ ∧ Red ⟨L, a⟩ r₀ m x m' ∧ s = .expr r' c k a stk m') ∨
      CallStep L E log r c k a stk m l s :=
  step_callsA (fun _ _ _ h => (hp _ _ _ h).imp id (·.toAt)) (fun _ _ _ h => (hpr _ _ _ h).imp id (·.toAt)) hnc hd hc
    hcs hs

/-- `step_calls` with the preconditions of the ready calls proved
(`PreOK`) in place of `EnvSpec.PreTrue`. -/
theorem step_callsP {L : Linked} {E : EnvSpec} {log : List Event} {r : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} (hpre : PreOK L E log r a m)
    (hp : ∀ r₀ x r', Plug r r₀ x r' → InertOrCall L a m r₀)
    (hpr : ∀ r₀ x r', PlugRet r r₀ x r' → InertOrCall L a m r₀)
    (hnc : ¬ ExprConflict r) (hd : r.done = none) (hc : NotAsm c)
    (hcs : ∀ fn args fty gen ty kids x e', Plug r (.op (.call fn args fty gen) ty kids) x e' →
      (∀ k ∈ kids, k.done.isSome) → r.rmwOpen = false → ∃ l s, CallStep L E log r c k a stk m l s)
    {l : Option Event} {s : State} (hs : Step L E log (.expr r c k a stk m) l s) :
    (l = none ∧ ∃ r₀ x r' m', Plug r r₀ x r' ∧ Inert L a m r₀ ∧ Red ⟨L, a⟩ r₀ m x m' ∧ s = .expr r' c k a stk m') ∨
      CallStep L E log r c k a stk m l s :=
  step_callsAP hpre (fun _ _ _ h => (hp _ _ _ h).imp id (·.toAt)) (fun _ _ _ h => (hpr _ _ _ h).imp id (·.toAt))
    hnc hd hc hcs hs

/-- The callee of every ready call in `r` is a non-variadic definition of
the units with no volatile parameter, whose result is not returned in
memory. -/
def CallsInternal (L : Linked) (m : Mem) (r : RExpr) : Prop :=
  ∀ fn args fty gen ty kids x e' p vs fps b blk, Plug r (.op (.call fn args fty gen) ty kids) x e' →
    valsOf kids = some (.ptr p :: vs, fps) → (∃ s, m.norm p = .blk b 0 s) → m.blocks b = some blk →
    ∃ u sym d body, blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧
      d.type.variadic = false ∧ hasVolParam body = false ∧ retInMem L.target (L.comps u) (L.enums u) d.type.ret.ty = false

/-- **A call into the units** (`CallStep.internal`): the only call steps
of an expression whose ready calls are all internal. -/
theorem callStep_internal {L : Linked} {E : EnvSpec} {log : List Event} {r : RExpr} {c : ExprCont} {k : Cont}
    {a : Act} {stk : List Frame} {m : Mem} {l : Option Event} {s : State}
    (hi : CallsInternal L m r) (hs : CallStep L E log r c k a stk m l s) :
    l = none ∧ ∃ fn args fty gen ty kids e' p vs fps b blk u sym d body a' m' bs,
      Plug r (.op (.call fn args fty gen) ty kids) (.hole fps.flatten) e' ∧
      valsOf kids = some (.ptr p :: vs, fps) ∧ (∃ s, m.norm p = .blk b 0 s) ∧ m.blocks b = some blk ∧
      blk.kind = .function (some u) sym ∧ L.funDefIn u sym = some (d, body) ∧
      BindParams L (Act.start u d body) m body.params.toList vs a' m' bs ∧
      s = .stmt body.body (.endBlock bs .stop) a' (.internal e' c k a :: stk) m' := by
  cases hs with
  | internal hp hv _ hn hb _ hk hf _ _ _ _ _ _ hbind =>
    exact ⟨rfl, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hp, hv, ⟨_, hn⟩, hb, hk, hf, hbind, rfl⟩
  | internalVol hp hv _ hn hb _ hk hf _ _ _ _ hvol =>
    obtain ⟨u, sym, d, body, hk', hf', -, hvol', -⟩ := hi _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv ⟨_, hn⟩ hb
    rw [hk] at hk'; cases hk'; rw [hf] at hf'; cases hf'; simp [hvol'] at hvol
  | internalMem hp hv _ hn hb _ hk hf _ _ _ _ _ hrm | internalMemVol hp hv _ hn hb _ hk hf _ _ _ _ _ hrm =>
    obtain ⟨u, sym, d, body, hk', hf', -, -, hrm'⟩ := hi _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv ⟨_, hn⟩ hb
    rw [hk] at hk'; cases hk'; rw [hf] at hf'; cases hf'; simp [hrm'] at hrm
  | internalVa hp hv _ hn hb _ hk hf hva =>
    obtain ⟨u, sym, d, body, hk', hf', hva', -⟩ := hi _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv ⟨_, hn⟩ hb
    rw [hk] at hk'; cases hk'; rw [hf] at hf'; cases hf'; simp [hva'] at hva
  | external hp hv _ hn hb _ hk | placeRefused hp hv _ hn hb _ hk | externalMem hp hv _ hn hb _ hk
  | placeMemRefused hp hv _ hn hb _ hk =>
    obtain ⟨u, sym, d, body, hk', -⟩ := hi _ _ _ _ _ _ _ _ _ _ _ _ _ hp hv ⟨_, hn⟩ hb
    rw [hk] at hk'; cases hk'
/-- The block a parameter `p` gets, allocated in `m`. -/
abbrev paramAlloc (L : Linked) (a : Act) (m : Mem) (p : Param) (n : Nat) : Mem × BlockId :=
  m.alloc n p.var.align (L.declTy a.unit p.var.type) (.object true) .unit false

/-- **Binding one integer parameter**: a fresh block, holding the
argument converted to the parameter's type. -/
theorem bindParams_one {L : Linked} {a : Act} {m : Mem} {p : Param} {v x : Int} {a' : Act} {m' : Mem}
    {bs : List BlockId} {sz n : Nat} {sg : Bool} {al : Nat}
    (h : BindParams L a m [p] [.int v] a' m' bs) (hsz : sizeOf L.target (L.enums a.unit) p.var.type.ty = some sz)
    (hacc : accessOf L.target (L.enums a.unit) p.var.type = some (.int n sg, al))
    (hev : entryVal L.target (L.enums a.unit) p.incoming.ty p.var.type.ty (.int v) = .int x)
    (hcell : CellAt (paramAlloc L a m p sz).1 m.next n al) :
    bs = [m.next] ∧ a' = a.bind p.var.name m.next ∧ m' = storeMem (paramAlloc L a m p sz).1 m.next n x := by
  cases h with
  | cons hsz' hacc' _ hin hrest =>
    rw [hsz] at hsz'; cases hsz'
    rw [hacc] at hacc'; cases hacc'
    rw [hev] at hin
    cases hrest
    exact ⟨rfl, rfl, initialise_cell_inv hcell hin⟩
  | consFlt => cases ‹FltConv _ _ _ _›

/-- The parameter binding of `bindParams_one` exists, given a placement. -/
theorem bindParams_one_exists {L : Linked} {a : Act} {m : Mem} {p : Param} {v x : Int}
    {sz n : Nat} {sg : Bool} {al : Nat} (hsz : sizeOf L.target (L.enums a.unit) p.var.type.ty = some sz)
    (hacc : accessOf L.target (L.enums a.unit) p.var.type = some (.int n sg, al))
    (hev : entryVal L.target (L.enums a.unit) p.incoming.ty p.var.type.ty (.int v) = .int x)
    (hcell : CellAt (paramAlloc L a m p sz).1 m.next n al)
    (hpl : ∃ pl, Mem.Consistent (paramAlloc L a m p sz).1 pl) :
    BindParams L a m [p] [.int v] (a.bind p.var.name m.next) (storeMem (paramAlloc L a m p sz).1 m.next n x)
      [m.next] := by
  have hin := initialise_cell (s := sg) hcell x
  rw [← hev] at hin
  exact .cons hsz hacc hpl hin .nil
/-! ### Returns -/

/-- **A return into a caller of the units** (`Step.retInternal`): the
callee's blocks die and the value fills the caller's hole. -/
theorem step_retInternal {L : Linked} {E : EnvSpec} {log : List Event} {v : Val} {k : Cont} {a : Act} {e : RExpr}
    {c : ExprCont} {k' : Cont} {a' : Act} {stk : List Frame} {m : Mem} {l : Option Event} {s : State}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = false) (hpass : Passable m v) (hnr : ¬ L.NoreturnFn a.fn)
    (hs : Step L E log (.ret v k a (.internal e c k' a' :: stk) m) l s) :
    l = none ∧ ∃ fp e', PlugRet e (.hole fp) (.val v fp.settleCall) e' ∧ s = .expr e' c k' a' stk (m.freeAll k.scopes) := by
  cases hs with
  | retInternal _ _ hp => exact ⟨rfl, _, _, hp, rfl⟩
  | retInternalMem h | retInternalMemMissing h | retInternalMemRefused h | retInternalMemShareUB h =>
    rw [hrm] at h; cases h
  | retIndetUB h => exact absurd hpass h
  | retOut hne => exact absurd rfl (hne _ _ _ _ _)
  | retOutUB hne => exact absurd rfl (hne _ _ _ _ _)
  | retOutShareUB hne | retOutRefused hne | retOutMem hne | retOutMemMissing hne | retOutMemShareUB hne
    | retOutMemMissingShareUB hne | retOutMemGone hne | retOutMemRefused hne | retOutMemMissingRefused hne =>
    exact absurd rfl (hne _ _ _ _ _)
  | retNoreturnUB h => exact absurd h hnr

theorem exec_retInternal {L : Linked} {E : EnvSpec} {log : List Event} {Q : State → Prop} {v : Val} {k : Cont}
    {a : Act} {e : RExpr} {c : ExprCont} {k' : Cont} {a' : Act} {stk : List Frame} {m : Mem}
    (hrm : retInMem L.target (L.comps a.unit) (L.enums a.unit) a.fn.type.ret.ty = false) (hpass : Passable m v) (hnr : ¬ L.NoreturnFn a.fn)
    (hex : ∃ fp e', PlugRet e (.hole fp) (.val v fp.settleCall) e')
    (h : ∀ fp e', PlugRet e (.hole fp) (.val v fp.settleCall) e' → Exec L E log Q (.expr e' c k' a' stk (m.freeAll k.scopes))) :
    Exec L E log Q (.ret v k a (.internal e c k' a' :: stk) m) := by
  obtain ⟨fp, e', hp⟩ := hex
  refine .step ⟨_, .retInternal hrm hpass hp⟩ (fun l s hs => (step_retInternal hrm hpass hnr hs).1) fun s hs => ?_
  obtain ⟨-, fp', e'', hp', rfl⟩ := step_retInternal hrm hpass hnr hs
  exact h _ _ hp'
/-! ### Expressions with calls -/

/-- **An expression with calls runs to its value** (the cut rule for
expressions): from every expression state whose expression meets `P`,
every execution reaches `Q`, if a done expression's state does, every
redex of an expression not done is inert or a call, a step exists, an
ordinary step keeps `P` and decreases `μ` (the call premise, as in
`step_calls`, is a `CallStep` of the whole expression, not of the ready
call it is given), and every call either
returns, its execution reaching an expression state that meets `P` with
a smaller `μ`, or reaches `Q` itself, inside the callee (so an execution
may end at `Q` before the expression is done); the steps through either
are silent. Unsequenced operands that both call are covered: each call is one
of these steps, in whichever order they come. -/
theorem exec_calls {L : Linked} {E : EnvSpec} [E.PreTrue] {log : List Event} {Q : State → Prop} {c : ExprCont} {k : Cont}
    {a : Act} {stk : List Frame} (P : Mem → RExpr → Prop) (μ : RExpr → Nat) (hc : NotAsm c)
    (hdone : ∀ m r, P m r → r.done.isSome → Exec L E log Q (.expr r c k a stk m))
    (hshape : ∀ m r, P m r → r.done = none →
      (∀ r₀ x r', Plug r r₀ x r' → InertOrCall L a m r₀) ∧ (∀ r₀ x r', PlugRet r r₀ x r' → InertOrCall L a m r₀) ∧
      ¬ ExprConflict r ∧
      (∀ fn args fty gen ty kids x e', Plug r (.op (.call fn args fty gen) ty kids) x e' →
        (∀ k ∈ kids, k.done.isSome) → r.rmwOpen = false → ∃ l s, CallStep L E log r c k a stk m l s))
    (hprog : ∀ m r, P m r → r.done = none → ∃ s, Step L E log (.expr r c k a stk m) none s)
    (hred : ∀ m r, P m r → r.done = none → ∀ r₀ x r' m', Plug r r₀ x r' → Inert L a m r₀ → Red ⟨L, a⟩ r₀ m x m' →
      P m' r' ∧ μ r' < μ r)
    (hcall : ∀ m r, P m r → r.done = none → ∀ l s, CallStep L E log r c k a stk m l s →
      l = none ∧ Exec L E log (fun s' => Q s' ∨ ∃ m' r', s' = .expr r' c k a stk m' ∧ P m' r' ∧ μ r' < μ r) s) :
    ∀ m r, P m r → Exec L E log Q (.expr r c k a stk m) := by
  intro m r
  induction hμ : μ r using Nat.strongRecOn generalizing m r with
  | _ n ih =>
    intro hP
    cases hd : r.done with
    | some fp => exact hdone m r hP (by simp [hd])
    | none =>
      obtain ⟨hp, hpr, hnc, hcs⟩ := hshape m r hP hd
      have hcls := fun {l s} (hs : Step L E log (.expr r c k a stk m) l s) => step_calls hp hpr hnc hd hc hcs hs
      refine .step (hprog m r hP hd) (fun l s hs => ?_) fun s hs => ?_
      · rcases hcls hs with ⟨hl, -⟩ | hcs'
        · exact hl
        · exact (hcall m r hP hd l s hcs').1
      · rcases hcls hs with ⟨-, r₀, x, r', m', hpl, hi, hr, rfl⟩ | hcs'
        · obtain ⟨hP', hlt⟩ := hred m r hP hd r₀ x r' m' hpl hi hr
          exact ih _ (hμ ▸ hlt) m' r' rfl hP'
        · refine (hcall m r hP hd none s hcs').2.bind fun s' hs' => ?_
          rcases hs' with hq | ⟨m', r', rfl, hP', hlt⟩
          · exact .done hq
          · exact ih _ (hμ ▸ hlt) m' r' rfl hP'

end VerifiedCC.Logic
