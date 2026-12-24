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

* its member accesses' operands are typed where their root is volatile
  (`MemberTyped`, through `exprMems`), and
* the globals it names are used by the unit (`exprRefs ⊆ usedSyms`), so
  that the global an access's root names is a kept declaration of the
  unit (`Admit.globals`).

Both are read off the function bodies (`Admit.paths`, and `usedSyms`
itself), and C's steps keep them (`statePT_step`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

/-- The member operands `ms` are typed (`MemberTyped`) and the globals
`rs` used, in unit `u` of `L`. -/
def SrcPT (L : C.Linked) (u : Nat) (ms : List Ast.Expr) (rs : List String) : Prop :=
  (∀ e ∈ ms, MemberTyped L u e) ∧ ∀ s ∈ rs, ∃ P, L.units[u]? = some P ∧ s ∈ usedSyms P

/-- `SrcPT` of a source expression. -/
def ExprPT (L : C.Linked) (u : Nat) (e : Ast.Expr) : Prop := SrcPT L u (exprMems e) (exprRefs e)

/-- `SrcPT` of an optional source expression. -/
def OptPT (L : C.Linked) (u : Nat) (e : Option Ast.Expr) : Prop := SrcPT L u (optMems e) (optRefs e)

/-- `SrcPT` of a statement. -/
def StmtPT (L : C.Linked) (u : Nat) (s : Stmt) : Prop := SrcPT L u (stmtMems s) (stmtRefs s)

/-- `SrcPT` of an initialisation step (its stored expression). -/
def StepPT (L : C.Linked) (u : Nat) : InitStep → Prop
  | .store _ e => ExprPT L u e
  | _ => True

/-- `SrcPT` of an initialisation slot. -/
def SlotPT (L : C.Linked) (u : Nat) : InitSlot → Prop
  | .step st => StepPT L u st
  | .held _ e _ _ => ExprPT L u e

mutual
/-- `SrcPT` of a runtime expression: its sources not yet evaluated and
its nodes' (`nodeMems`, `nodeRefs`), evaluated operands included. -/
def RPT (L : C.Linked) (u : Nat) : RExpr → Prop
  | .src e => ExprPT L u e
  | .op n _ kids => SrcPT L u (nodeMems n) (nodeRefs n) ∧ RPTs L u kids
  | .seqd n _ _ rest => SrcPT L u (nodeMems n) (nodeRefs n) ∧ RPT L u rest
  | .pend _ e => RPT L u e
  | .val .. | .loc .. | .hole _ => True

/-- `RPT` of each runtime expression of a list. -/
def RPTs (L : C.Linked) (u : Nat) : List RExpr → Prop
  | [] => True
  | k :: ks => RPT L u k ∧ RPTs L u ks
end

/-- `SrcPT` of an expression context: the statements it will run, the
initialisation it holds. The contexts outside the slice (`asmOp`,
`initBF`, `vlaBound`, `vlaAlloc`, `stmtVal`; `Progress.GoodCAt`) are
left out: `SInvAt` excludes them. -/
def CPT (L : C.Linked) (u : Nat) : ExprCont → Prop
  | .ite t e => StmtPT L u t ∧ StmtPT L u e
  | .whileCond c body => StmtPT L u (.while c body)
  | .doCond body c => StmtPT L u (.doWhile body c)
  | .forCond cond step body i | .forStep cond step body i => StmtPT L u (.for cond step body i)
  | .switchCond body => StmtPT L u body
  | .initHold _ _ pre _ e post => (∀ sl ∈ pre ++ post, SlotPT L u sl) ∧ ExprPT L u e
  | .tmps _ c => CPT L u c
  | _ => True

/-- `SrcPT` of a continuation. -/
def KPT (L : C.Linked) (u : Nat) : Cont → Prop
  | .stop => True
  | .seq rest k => (∀ s ∈ rest, StmtPT L u s) ∧ KPT L u k
  | .endBlock _ k | .endSwitch k => KPT L u k
  | .loopWhile c body k => StmtPT L u (.while c body) ∧ KPT L u k
  | .loopDo body c k => StmtPT L u (.doWhile body c) ∧ KPT L u k
  | .loopFor cond step body i k => StmtPT L u (.for cond step body i) ∧ KPT L u k
  | .initRest _ _ steps k => (∀ st ∈ steps, StepPT L u st) ∧ KPT L u k
  | .initSlots _ _ slots k => (∀ sl ∈ slots, SlotPT L u sl) ∧ KPT L u k
  | .stmtExpr _ v body e c k => OptPT L u v ∧ (∀ s ∈ body, StmtPT L u s) ∧ RPT L u e ∧ CPT L u c ∧ KPT L u k

/-- `SrcPT` of a suspended caller, in its activation's unit. -/
def FramePT (L : C.Linked) : Frame → Prop
  | .internal e c k a | .pending _ _ _ _ e c k a => RPT L a.unit e ∧ CPT L a.unit c ∧ KPT L a.unit k
  | .asm .. => True

/-- **`PathTyped` of a state** (`InvAt.paths`): every source expression
it holds, in its activation's unit. -/
def StatePT (L : C.Linked) : State → Prop
  | .stmt s k a stk _ => StmtPT L a.unit s ∧ KPT L a.unit k ∧ ∀ f ∈ stk, FramePT L f
  | .expr e c k a stk _ => RPT L a.unit e ∧ CPT L a.unit c ∧ KPT L a.unit k ∧ ∀ f ∈ stk, FramePT L f
  | .ret _ k a stk _ => KPT L a.unit k ∧ ∀ f ∈ stk, FramePT L f
  | .wait stk _ => ∀ f ∈ stk, FramePT L f
  | .emit _ s => StatePT L s
  | .wrong | .envWrong | .halted | .trapped | .refused => True

/-- The bodies of the linked definitions have `StmtPT` (from
`Admit.paths`, `paths_of_admit`). -/
def BodiesPT (L : C.Linked) : Prop :=
  ∀ u sym d body, L.funDefIn u sym = some (d, body) → StmtPT L u body.body

/-- Units that `Admit` have `BodiesPT`. -/
theorem bodiesPT_of_admit {L : C.Linked} (hA : ∀ (u : Nat) P, L.units[u]? = some P → Admit P) : BodiesPT L := by
  intro u sym d body hd
  obtain ⟨P, hP⟩ := Progress.funDefIn_unit hd
  obtain ⟨hmem, hb⟩ := Progress.funDefIn_mem hP hd
  refine ⟨(hA u P hP).paths L u hP d hmem body hb, fun s hs => ⟨P, hP, ?_⟩⟩
  simp only [usedSyms, List.mem_append, List.mem_flatMap]
  exact .inl ⟨d, hmem, by simp [hb, hs]⟩

end VerifiedCC.Proof.Lower
