/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.Admit
import VerifiedCC.Proof.Progress.Unit

/-!
# `PathTyped` of a C state (c-2a-ii settled item 26)

Every source expression a C state holds, in its statement, its
continuation, its expression context, its runtime expression (the
sources of `.src` and of the nodes of `.op` and `.seqd`) and its call
stack's suspended ones, in its activation's unit `u`:

* its member accesses' operands are typed where their root is a used
  global with a volatile part (`MemberTyped`, through `exprMems`), and,
  where their root is a local of the activation's body, that local's
  declared type passes `C.hasVolatile = false` (`LocalMembersOK`);
* the globals it names are used by the unit (`exprRefs ⊆ usedSyms`), so
  that the global an access's root names is a kept declaration of the
  unit (`Admit.globals`); and
* the operands of its lvalue conversions (`exprReads`) are not the
  entry read of a volatile parameter of the body (`LocalNoEntryRead`,
  `C.EntryRead`).

All are read off the function bodies (`Admit.paths`, `Admit.localPaths`
and `usedSyms` itself), and C's steps keep them (`statePT_step`). A
volatile parameter's entry prefix (`C.volEntry`) does hold entry reads:
`statePT_step` enters the body only (`stmtPT_volEntry` under
`hasVolParam = false`). Exactly three of the raw volatile entries,
`internalVol`, `callInVol` and `internalVa` with a volatile parameter,
are dismissed by the transitional `AutoNoVol` of the units (labels
17–19, `generalised by c-2a-iii-2d`); the fourth, `internalMemVol`, is
excluded by `no_internalMem` (the slice makes no internal call whose
result is in memory).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The member operands `ms` are typed (`MemberTyped`) and their local
roots' declared types pass `C.hasVolatile = false` (`LocalMembersOK`),
the globals `rs` used, in
unit `u` of `L`, and the operands `cs` of the lvalue conversions are no
entry reads (`LocalNoEntryRead`), for the activation's body `B`. -/
def SrcPT (L : C.Linked) (u : Nat) (B : FunctionBody) (ms : List Ast.Expr) (rs : List String)
    (cs : List Ast.Expr) : Prop :=
  (∀ e ∈ ms, MemberTyped L u e ∧ LocalMembersOK B e) ∧ (∀ s ∈ rs, ∃ P, L.units[u]? = some P ∧ s ∈ usedSyms P) ∧
    ∀ e ∈ cs, LocalNoEntryRead B e

/-- `SrcPT` of a source expression. -/
def ExprPT (L : C.Linked) (u : Nat) (B : FunctionBody) (e : Ast.Expr) : Prop :=
  SrcPT L u B (exprMems e) (exprRefs e) (exprReads e)

/-- `SrcPT` of an optional source expression. -/
def OptPT (L : C.Linked) (u : Nat) (B : FunctionBody) (e : Option Ast.Expr) : Prop :=
  SrcPT L u B (optMems e) (optRefs e) (optReads e)

/-- `SrcPT` of a statement. -/
def StmtPT (L : C.Linked) (u : Nat) (B : FunctionBody) (s : Stmt) : Prop :=
  SrcPT L u B (stmtMems s) (stmtRefs s) (stmtReads s)

/-- `SrcPT` of an initialisation step (its stored expression). -/
def StepPT (L : C.Linked) (u : Nat) (B : FunctionBody) : InitStep → Prop
  | .store _ e => ExprPT L u B e
  | _ => True

/-- `SrcPT` of an initialisation slot. -/
def SlotPT (L : C.Linked) (u : Nat) (B : FunctionBody) : InitSlot → Prop
  | .step st => StepPT L u B st
  | .held _ e _ _ => ExprPT L u B e

mutual
/-- `SrcPT` of a runtime expression: its sources not yet evaluated and
its nodes' (`nodeMems`, `nodeRefs`, `nodeReads`), evaluated operands
included. -/
def RPT (L : C.Linked) (u : Nat) (B : FunctionBody) : RExpr → Prop
  | .src e => ExprPT L u B e
  | .op n _ kids => SrcPT L u B (nodeMems n) (nodeRefs n) (nodeReads n) ∧ RPTs L u B kids
  | .seqd n _ _ rest => SrcPT L u B (nodeMems n) (nodeRefs n) (nodeReads n) ∧ RPT L u B rest
  | .pend _ e => RPT L u B e
  | .val .. | .loc .. | .hole _ => True

/-- `RPT` of each runtime expression of a list. -/
def RPTs (L : C.Linked) (u : Nat) (B : FunctionBody) : List RExpr → Prop
  | [] => True
  | k :: ks => RPT L u B k ∧ RPTs L u B ks
end

/-- `SrcPT` of an expression context: the statements it will run, the
initialisation it holds. The contexts outside the slice (`asmOp`,
`initBF`, `vlaBound`, `vlaAlloc`, `stmtVal`; `Progress.GoodCAt`) are
left out: `SInvAt` excludes them. -/
def CPT (L : C.Linked) (u : Nat) (B : FunctionBody) : ExprCont → Prop
  | .ite t e => StmtPT L u B t ∧ StmtPT L u B e
  | .whileCond c body => StmtPT L u B (.while c body)
  | .doCond body c => StmtPT L u B (.doWhile body c)
  | .forCond cond step body i | .forStep cond step body i => StmtPT L u B (.for cond step body i)
  | .switchCond body => StmtPT L u B body
  | .initHold _ _ pre _ e post => (∀ sl ∈ pre ++ post, SlotPT L u B sl) ∧ ExprPT L u B e
  | .tmps _ c => CPT L u B c
  | _ => True

/-- `SrcPT` of a continuation. -/
def KPT (L : C.Linked) (u : Nat) (B : FunctionBody) : Cont → Prop
  | .stop => True
  | .seq rest k => (∀ s ∈ rest, StmtPT L u B s) ∧ KPT L u B k
  | .endBlock _ k | .endSwitch k => KPT L u B k
  | .loopWhile c body k => StmtPT L u B (.while c body) ∧ KPT L u B k
  | .loopDo body c k => StmtPT L u B (.doWhile body c) ∧ KPT L u B k
  | .loopFor cond step body i k => StmtPT L u B (.for cond step body i) ∧ KPT L u B k
  | .initRest _ _ steps k => (∀ st ∈ steps, StepPT L u B st) ∧ KPT L u B k
  | .initSlots _ _ slots k => (∀ sl ∈ slots, SlotPT L u B sl) ∧ KPT L u B k
  | .stmtExpr _ v body e c k => OptPT L u B v ∧ (∀ s ∈ body, StmtPT L u B s) ∧ RPT L u B e ∧ CPT L u B c ∧ KPT L u B k

/-- `SrcPT` of a suspended caller, in its activation's unit. -/
def FramePT (L : C.Linked) : Frame → Prop
  | .internal e c k a | .pending _ _ _ _ e c k a => RPT L a.unit a.body e ∧ CPT L a.unit a.body c ∧ KPT L a.unit a.body k
  | .asm .. => True

/-- **`PathTyped` of a state** (`InvAt.paths`): every source expression
it holds, in its activation's unit. -/
def StatePT (L : C.Linked) : State → Prop
  | .stmt s k a stk _ => StmtPT L a.unit a.body s ∧ KPT L a.unit a.body k ∧ ∀ f ∈ stk, FramePT L f
  | .expr e c k a stk _ => RPT L a.unit a.body e ∧ CPT L a.unit a.body c ∧ KPT L a.unit a.body k ∧ ∀ f ∈ stk, FramePT L f
  | .ret _ k a stk _ => KPT L a.unit a.body k ∧ ∀ f ∈ stk, FramePT L f
  | .wait stk _ => ∀ f ∈ stk, FramePT L f
  | .emit _ s => StatePT L s
  | .wrong | .envWrong | .halted | .trapped | .refused => True

/-- The bodies of the linked definitions have `StmtPT` (from
`Admit.paths` and `Admit.localPaths`, `bodiesPT_of_admit`). -/
def BodiesPT (L : C.Linked) : Prop :=
  ∀ u sym d body, L.funDefIn u sym = some (d, body) → StmtPT L u body body.body

/-- Units that `Admit` have `BodiesPT`. -/
theorem bodiesPT_of_admit {L : C.Linked} (hA : ∀ (u : Nat) P, L.units[u]? = some P → Admit P) : BodiesPT L := by
  intro u sym d body hd
  obtain ⟨P, hP⟩ := Progress.funDefIn_unit hd
  obtain ⟨hmem, hb⟩ := Progress.funDefIn_mem hP hd
  obtain ⟨hlm, hlr⟩ := (hA u P hP).localPaths d hmem body hb
  refine ⟨fun e he => ⟨(hA u P hP).paths L u hP d hmem body hb e he, hlm e he⟩, fun s hs => ⟨P, hP, ?_⟩, hlr⟩
  simp only [usedSyms, List.mem_append, List.mem_flatMap]
  exact .inl ⟨d, hmem, by simp [hb, hs]⟩

end VerifiedCC.Proof.Lower
