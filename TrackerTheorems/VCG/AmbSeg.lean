/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbRun

/-!
# A segment of a body, cut from its continuation

The view (`SimR`, `reach_of_view`) runs a statement of the fragment to
its end with the continuation of a whole function body. A segment of a
body is a statement run with the rest of the body after it: a real
state `.stmt st k a stk m` whose `k` goes on past the segment, perhaps
outside the fragment (calls, `libc`). `ContCut kv k` cuts `k` to a
continuation `kv` of the segment alone: `.stop` (the segment is all
that is left to run, `cut`), or the first statements `pre` of the
remaining list of a compound statement, then `.stop` (`seqCut`), below
frames the two have alike (the congruences). `TruncSt` relates a real
state to its cut state: the same but for the cut continuation.

A derivation of the cut state, stopped when the segment is done
(`CutEnd`: `.stmt .null` with `.stop` or `.seq [] .stop` left), is one
of the real state (`reach_of_cut`), provided the segment leaves only
the way it ends:
* no `return` (`stmtNE`), whose return would leave the cut function body
  in the cut state but not in the real one;
* `break` and `continue` only where the cut continuation has their loop
  (`NE`, read through `Cont.breakOut` and `Cont.continueAt`), not one
  past the cut;
* no `goto` and no `switch`: the fragment has none (`sfragOK`).
The cut state's steps are the fragment's (`SFragS`), which make no call,
so the frames stay as they are and the cut is in the activation's own
continuation.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open TrackerTheorems.Run

/-! ### Cut continuations -/

/-- **A continuation cut to a segment's** (module documentation): `kv`
is `k` with its frames past the segment removed. -/
inductive ContCut : Cont → Cont → Prop
  | cut (k : Cont) : ContCut .stop k
  | seqCut (pre post : List Stmt) (k : Cont) : ContCut (.seq pre .stop) (.seq (pre ++ post) k)
  | seq {kv k} (rest : List Stmt) : ContCut kv k → ContCut (.seq rest kv) (.seq rest k)
  | endBlock {kv k} (bs : List BlockId) : ContCut kv k → ContCut (.endBlock bs kv) (.endBlock bs k)
  | loopWhile {kv k} (c : Ast.Expr) (body : Stmt) : ContCut kv k → ContCut (.loopWhile c body kv) (.loopWhile c body k)
  | loopDo {kv k} (body : Stmt) (c : Ast.Expr) : ContCut kv k → ContCut (.loopDo body c kv) (.loopDo body c k)
  | loopFor {kv k} (cond step : Option Ast.Expr) (body : Stmt) (i : ForInit) :
      ContCut kv k → ContCut (.loopFor cond step body i kv) (.loopFor cond step body i k)
  | initRest {kv k} (b : BlockId) (ty : QualType) (steps : List InitStep) :
      ContCut kv k → ContCut (.initRest b ty steps kv) (.initRest b ty steps k)

/-- The cut continuations the segment ends at. -/
def CutEnd (kv : Cont) : Prop := kv = .stop ∨ kv = .seq [] .stop

/-- **A real state against its cut state**: the same, but for the cut
continuation of a statement or expression state. -/
inductive TruncSt : State → State → Prop
  | stmt {s k kv a stk m} : ContCut kv k → TruncSt (.stmt s k a stk m) (.stmt s kv a stk m)
  | expr {e c k kv a stk m} : ContCut kv k → TruncSt (.expr e c k a stk m) (.expr e c kv a stk m)
  | same {s} : TruncSt s s

/-- A real configuration against its cut one: related states, the same trace. -/
def TruncR (c cv : State × List Event) : Prop := c.2 = cv.2 ∧ TruncSt c.1 cv.1

/-- The cut state is done with its segment. -/
def CutNull (c : State × List Event) : Prop := ∃ kv a stk m, c.1 = .stmt .null kv a stk m ∧ CutEnd kv

theorem ContCut.breakOut : ∀ {kv k : Cont}, ContCut kv k → ∀ {bs kv'}, kv.breakOut = some (bs, kv') →
    ∃ k', k.breakOut = some (bs, k') ∧ ContCut kv' k'
  | _, _, .cut _, _, _, h => by simp [Cont.breakOut] at h
  | _, _, .seqCut .., _, _, h => by simp [Cont.breakOut] at h
  | _, _, .seq _ hc, _, _, h => by simp only [Cont.breakOut] at h ⊢; exact hc.breakOut h
  | _, _, .initRest _ _ _ hc, _, _, h => by simp only [Cont.breakOut] at h ⊢; exact hc.breakOut h
  | _, _, .endBlock _ hc, _, _, h => by
    simp only [Cont.breakOut, Option.map_eq_some_iff] at h ⊢
    obtain ⟨⟨bs', kv''⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨k', hk, hc'⟩ := hc.breakOut h'
    exact ⟨k', ⟨_, hk, rfl⟩, hc'⟩
  | _, _, .loopWhile _ _ hc, _, _, h => by simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, ⟨rfl, rfl⟩, hc⟩
  | _, _, .loopDo _ _ hc, _, _, h => by simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, ⟨rfl, rfl⟩, hc⟩
  | _, _, .loopFor _ _ _ _ hc, _, _, h => by simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h; exact ⟨_, ⟨rfl, rfl⟩, hc⟩

theorem ContCut.continueAt : ∀ {kv k : Cont}, ContCut kv k → ∀ {bs kv'}, kv.continueAt = some (bs, kv') →
    ∃ k', k.continueAt = some (bs, k') ∧ ContCut kv' k'
  | _, _, .cut _, _, _, h => by simp [Cont.continueAt] at h
  | _, _, .seqCut .., _, _, h => by simp [Cont.continueAt] at h
  | _, _, .seq _ hc, _, _, h => by simp only [Cont.continueAt] at h ⊢; exact hc.continueAt h
  | _, _, .initRest _ _ _ hc, _, _, h => by simp only [Cont.continueAt] at h ⊢; exact hc.continueAt h
  | _, _, .endBlock _ hc, _, _, h => by
    simp only [Cont.continueAt, Option.map_eq_some_iff] at h ⊢
    obtain ⟨⟨bs', kv''⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    obtain ⟨k', hk, hc'⟩ := hc.continueAt h'
    exact ⟨k', ⟨_, hk, rfl⟩, hc'⟩
  | _, _, .loopWhile c b hc, _, _, h => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, ⟨rfl, rfl⟩, .loopWhile c b hc⟩
  | _, _, .loopDo b c hc, _, _, h => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, ⟨rfl, rfl⟩, .loopDo b c hc⟩
  | _, _, .loopFor c st b i hc, _, _, h => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h ⊢; obtain ⟨rfl, rfl⟩ := h
    exact ⟨_, ⟨rfl, rfl⟩, .loopFor c st b i hc⟩

/-! ### Leaving only the way it ends -/

mutual
/-- A statement with no `return`, whose `break` (`br`) and `continue`
(`co`) have their loop. -/
def stmtNE (br co : Bool) : Stmt → Bool
  | .ret _ => false
  | .break => br
  | .continue => co
  | .block _ body => stmtNEArr br co body
  | .ite _ t e => stmtNE br co t && stmtNE br co e
  | .while _ b | .doWhile b _ | .for _ _ b _ => stmtNE true true b
  | _ => true

def stmtNEArr (br co : Bool) : Array Stmt → Bool
  | ⟨ss⟩ => stmtNEList br co ss

def stmtNEList (br co : Bool) : List Stmt → Bool
  | [] => true
  | s :: ss => stmtNE br co s && stmtNEList br co ss
end

/-- The flags of a position with continuation `k`. -/
def brOf (k : Cont) : Bool := k.breakOut.isSome
def coOf (k : Cont) : Bool := k.continueAt.isSome

/-- Every statement a continuation holds leaves only the way it ends. -/
def ContNE : Cont → Bool
  | .stop => true
  | .seq rest k => stmtNEList (brOf k) (coOf k) rest && ContNE k
  | .endBlock _ k | .initRest _ _ _ k => ContNE k
  | .loopWhile _ body k | .loopDo body _ k | .loopFor _ _ body _ k => stmtNE true true body && ContNE k
  | _ => false

/-- Every statement an expression continuation holds leaves only the way
it ends, with the statement continuation `k`. -/
def ECNE (k : Cont) : ExprCont → Bool
  | .discard | .init .. => true
  | .ite t e => stmtNE (brOf k) (coOf k) t && stmtNE (brOf k) (coOf k) e
  | .whileCond _ body | .doCond body _ | .forCond _ _ body _ | .forStep _ _ body _ => stmtNE true true body
  | .ret | .switchCond _ | .tmps .. | .stmtVal | .asmOp .. => false
  | _ => true

/-- **A state that leaves only the way it ends.** -/
def NE : State → Prop
  | .stmt s k _ _ _ => stmtNE (brOf k) (coOf k) s = true ∧ ContNE k = true
  | .expr _ c k _ _ _ => ECNE k c = true ∧ ContNE k = true
  | .ret .. | .wait .. | .emit .. => False
  | _ => True

theorem ContNE.breakOut : ∀ {k : Cont}, ContNE k = true → ∀ {bs k'}, k.breakOut = some (bs, k') → ContNE k' = true
  | .stop, _, _, _, h => by simp [Cont.breakOut] at h
  | .seq _ k, hk, _, _, h => by
    simp only [Cont.breakOut] at h; simp only [ContNE, Bool.and_eq_true] at hk; exact ContNE.breakOut hk.2 h
  | .initRest _ _ _ k, hk, _, _, h => by
    simp only [Cont.breakOut] at h; simp only [ContNE] at hk; exact ContNE.breakOut hk h
  | .endBlock _ k, hk, _, _, h => by
    simp only [Cont.breakOut, Option.map_eq_some_iff] at h; simp only [ContNE] at hk
    obtain ⟨⟨bs', k''⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    exact ContNE.breakOut hk h'
  | .loopWhile .., hk, _, _, h | .loopDo .., hk, _, _, h | .loopFor .., hk, _, _, h => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    simp only [ContNE, Bool.and_eq_true] at hk; exact hk.2
  | .initSlots .., hk, _, _, _ | .endSwitch _, hk, _, _, _ | .stmtExpr .., hk, _, _, _ => by simp [ContNE] at hk

theorem ContNE.continueAt : ∀ {k : Cont}, ContNE k = true → ∀ {bs k'}, k.continueAt = some (bs, k') →
    ContNE k' = true
  | .stop, _, _, _, h => by simp [Cont.continueAt] at h
  | .seq _ k, hk, _, _, h => by
    simp only [Cont.continueAt] at h; simp only [ContNE, Bool.and_eq_true] at hk; exact ContNE.continueAt hk.2 h
  | .initRest _ _ _ k, hk, _, _, h => by
    simp only [Cont.continueAt] at h; simp only [ContNE] at hk; exact ContNE.continueAt hk h
  | .endBlock _ k, hk, _, _, h => by
    simp only [Cont.continueAt, Option.map_eq_some_iff] at h; simp only [ContNE] at hk
    obtain ⟨⟨bs', k''⟩, h', he⟩ := h
    simp only [Prod.mk.injEq] at he; obtain ⟨rfl, rfl⟩ := he
    exact ContNE.continueAt hk h'
  | .loopWhile .., hk, _, _, h | .loopDo .., hk, _, _, h | .loopFor .., hk, _, _, h => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; exact hk
  | .initSlots .., hk, _, _, _ | .endSwitch _, hk, _, _, _ | .stmtExpr .., hk, _, _, _ => by simp [ContNE] at hk

/-! ### The real state's steps are the cut state's -/

/-- Relate a real successor to the cut one. -/
macro "cut_rel" : tactic =>
  `(tactic| first
    | exact TruncSt.same
    | (apply TruncSt.stmt; first | assumption | (constructor <;> first | assumption | (constructor <;> assumption)))
    | (apply TruncSt.expr; first | assumption | (constructor <;> first | assumption | (constructor <;> assumption))))

/-- Make a real step in the cut state by the same rule. -/
macro "cut_any" : tactic =>
  `(tactic| first
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.nullSeq <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.nullSeqEnd <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.nullEnd <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.nullWhile <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.nullDo <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.nullForStep <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.nullFor <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.exprS <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.block <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.blockUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initS <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initAgg <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initNil <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initStore <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initZero <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initZeroVol <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initZeroVolUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initZeroSplit <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initString <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initStoreBF <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initZeroBF <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initZeroBFUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initBFV <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initBFIndet <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initBFUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.iteS <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.whileS <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.doS <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.forS <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.forNone <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.pragmaS <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initIndet <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initNullptr <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initNullptrUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.exprStep <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.exprUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.exprUBSome <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.exprConflictUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.trap <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.vol <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.volUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.atomic <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.atomicVol <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.atomicUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.atomicVolUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.atomicHitUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.atomicUBSome <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.callUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.callPreUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.callPreCompUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.discardV <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.discardL <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.forStepV <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.switchSkip <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.switchUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.condUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initV <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initVol <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initVolUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initVolCplxUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initAggV <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initAggUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.exprAggUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.volRMW <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.volRMWReadConflictUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.volRMWUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.allocaUB <;> assumption); cut_rel)
    | (apply Exists.intro; refine ⟨?_, ?_⟩; (apply Step.initEarly <;> assumption); cut_rel))

/-- Make a cut state's step in the real state by the same rule. -/
macro "cut_prog_any" : tactic =>
  `(tactic| first
    | (apply Exists.intro; apply Exists.intro; apply Step.nullSeq <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.nullSeqEnd <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.nullEnd <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.nullWhile <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.nullDo <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.nullForStep <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.nullFor <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.exprS <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.block <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.blockUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initS <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initAgg <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initNil <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initStore <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initZero <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initZeroVol <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initZeroVolUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initZeroSplit <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initString <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initStoreBF <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initZeroBF <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initZeroBFUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initBFV <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initBFIndet <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initBFUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.iteS <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.whileS <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.doS <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.forS <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.forNone <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.pragmaS <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initIndet <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initNullptr <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initNullptrUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.exprStep <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.exprUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.exprUBSome <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.exprConflictUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.trap <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.vol <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.volUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.atomic <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.atomicVol <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.atomicUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.atomicVolUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.atomicHitUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.atomicUBSome <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.callUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.callPreUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.callPreCompUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.discardV <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.discardL <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.forStepV <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.switchSkip <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.switchUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.condUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initV <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initVol <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initVolUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initVolCplxUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initAggV <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initAggUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.exprAggUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.volRMW <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.volRMWReadConflictUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.volRMWUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.allocaUB <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.initEarly <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.iteV <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.whileV <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.doV <;> assumption)
    | (apply Exists.intro; apply Exists.intro; apply Step.forV <;> assumption))

section
variable {L : Linked} {E : EnvSpec} {log : List Event} {a : Act} {stk : List Frame} {m : Mem} {l : Option Event}
  {s' : State}

set_option maxHeartbeats 4000000 in
/-- **A real step of a statement of the segment, made by the cut state**
(not `.null`, which steps by its continuation: `stmt_cut_null`). -/
theorem stmt_cut {st : Stmt} {k kv : Cont} (hc : ContCut kv k) (hf : sfragOK st = true)
    (hne : stmtNE (brOf kv) (coOf kv) st = true) (hst : st ≠ .null)
    (hs : Step L E log (.stmt st k a stk m) l s') :
    ∃ sv', Step L E log (.stmt st kv a stk m) l sv' ∧ TruncSt s' sv' := by
  cases hs
  all_goals (try (exact absurd rfl hst))
  all_goals (try (exfalso; simp_all [sfragOK, stmtNE]; done))
  case breakS bs k' hk =>
    simp only [stmtNE, brOf, Option.isSome_iff_exists] at hne
    obtain ⟨⟨bs', kv'⟩, hv⟩ := hne
    obtain ⟨k'', hk', hc'⟩ := hc.breakOut hv
    rw [hk] at hk'; simp only [Option.some.injEq, Prod.mk.injEq] at hk'; obtain ⟨rfl, rfl⟩ := hk'
    exact ⟨_, .breakS hv, .stmt hc'⟩
  case continueS bs k' hk =>
    simp only [stmtNE, coOf, Option.isSome_iff_exists] at hne
    obtain ⟨⟨bs', kv'⟩, hv⟩ := hne
    obtain ⟨k'', hk', hc'⟩ := hc.continueAt hv
    rw [hk] at hk'; simp only [Option.some.injEq, Prod.mk.injEq] at hk'; obtain ⟨rfl, rfl⟩ := hk'
    exact ⟨_, .continueS hv, .stmt hc'⟩
  all_goals cut_any

set_option maxHeartbeats 4000000 in
/-- **A real step of `.null`, made by the cut state** short of the
segment's end. -/
theorem stmt_cut_null {k kv : Cont} (hc : ContCut kv k) (hn : ¬ CutEnd kv)
    (hs : Step L E log (.stmt .null k a stk m) l s') :
    ∃ sv', Step L E log (.stmt .null kv a stk m) l sv' ∧ TruncSt s' sv' := by
  cases hc with
  | cut => exact absurd (.inl rfl) hn
  | seqCut pre post k₀ =>
    generalize hR : pre ++ post = R at hs
    cases hs with
    | nullSeq =>
      cases pre with
      | nil => exact absurd (.inr rfl) hn
      | cons p ps =>
        simp only [List.cons_append, List.cons.injEq] at hR; obtain ⟨rfl, rfl⟩ := hR
        exact ⟨_, .nullSeq, .stmt (.seqCut ps post k₀)⟩
    | nullSeqEnd =>
      cases pre with
      | nil => exact absurd (.inr rfl) hn
      | cons p ps => simp at hR
  | seq rest hc' =>
    cases hs with
    | nullSeq => exact ⟨_, .nullSeq, .stmt (.seq _ hc')⟩
    | nullSeqEnd => exact ⟨_, .nullSeqEnd, .stmt hc'⟩
  | _ => cases hs <;> cut_any

set_option maxHeartbeats 4000000 in
/-- **A real step of an expression of the segment, made by the cut state.** -/
theorem expr_cut {e : RExpr} {c : ExprCont} {k kv : Cont} (hc : ContCut kv k) (hf : rfragOK e = true)
    (hcc : ECOK c = true) (hne : ECNE kv c = true)
    (hs : Step L E log (.expr e c k a stk m) l s') :
    ∃ sv', Step L E log (.expr e c kv a stk m) l sv' ∧ TruncSt s' sv' := by
  cases hs
  all_goals (try (exfalso; simp_all [ECOK, ECNE]; done))
  all_goals (try (frag_vac hf; done))
  case iteV b hb => exact ⟨_, .iteV hb, .stmt hc⟩
  case whileV b hb => cases b <;> exact ⟨_, .whileV hb, by cut_rel⟩
  case doV b hb => cases b <;> exact ⟨_, .doV hb, by cut_rel⟩
  case forV b hb => cases b <;> exact ⟨_, .forV hb, by cut_rel⟩
  all_goals cut_any

set_option maxHeartbeats 4000000 in
/-- **The real state steps when the cut state does**, for a statement of
the segment other than `.null`. -/
theorem stmt_cut_prog {st : Stmt} {k kv : Cont} (hc : ContCut kv k) (hf : sfragOK st = true) (hst : st ≠ .null)
    (hs : Step L E log (.stmt st kv a stk m) l s') : ∃ l s', Step L E log (.stmt st k a stk m) l s' := by
  cases hs
  all_goals (try (exact absurd rfl hst))
  all_goals (try (exfalso; simp_all [sfragOK]; done))
  case breakS hk =>
    obtain ⟨k', hk', -⟩ := hc.breakOut hk
    exact ⟨_, _, .breakS hk'⟩
  case continueS hk =>
    obtain ⟨k', hk', -⟩ := hc.continueAt hk
    exact ⟨_, _, .continueS hk'⟩
  all_goals (try (exact ⟨_, _, .retNone⟩))
  all_goals (try (exact ⟨_, _, .retSome⟩))
  all_goals (try (exfalso; simp_all; done))
  all_goals cut_prog_any

set_option maxHeartbeats 4000000 in
/-- **The real state steps when the cut state does**, at `.null` short of
the segment's end. -/
theorem stmt_cut_null_prog {k kv : Cont} (hc : ContCut kv k) (hn : ¬ CutEnd kv)
    (hs : Step L E log (.stmt .null kv a stk m) l s') : ∃ l s', Step L E log (.stmt .null k a stk m) l s' := by
  cases hc with
  | cut => exact absurd (.inl rfl) hn
  | seqCut pre post k₀ =>
    cases pre with
    | nil => exact absurd (.inr rfl) hn
    | cons p ps => exact ⟨_, _, .nullSeq⟩
  | seq rest hc' => cases hs <;> cut_prog_any
  | _ => cases hs <;> cut_prog_any

set_option maxHeartbeats 4000000 in
/-- **The real state steps when the cut state does**, for an expression
of the segment. -/
theorem expr_cut_prog {e : RExpr} {c : ExprCont} {k kv : Cont} (hf : rfragOK e = true) (hcc : ECOK c = true)
    (hs : Step L E log (.expr e c kv a stk m) l s') : ∃ l s', Step L E log (.expr e c k a stk m) l s' := by
  cases hs
  all_goals (try (exfalso; simp_all [ECOK]; done))
  all_goals (try (frag_vac hf; done))
  all_goals (try (exact ⟨_, _, .retV ‹_›⟩))
  all_goals (try (exact ⟨_, _, .retMissingUB ‹_›⟩))
  all_goals cut_prog_any

theorem brOf_endBlock {bs : List BlockId} {k : Cont} : brOf (.endBlock bs k) = brOf k := by
  simp [brOf, Cont.breakOut]

theorem coOf_endBlock {bs : List BlockId} {k : Cont} : coOf (.endBlock bs k) = coOf k := by
  simp [coOf, Cont.continueAt]

set_option maxHeartbeats 4000000 in
/-- **A step of the segment's fragment keeps `NE`.** -/
theorem NE.step {sv sv' : State} (hf : SFragS sv) (hne : NE sv)
    (hn : ¬ ∃ kv a stk m, sv = .stmt .null kv a stk m ∧ CutEnd kv) (hs : Step L E log sv l sv') : NE sv' := by
  cases sv with
  | stmt st kv a stk m =>
    obtain ⟨hst, hkv⟩ := hf
    obtain ⟨h₁, h₂⟩ := hne
    cases hs
    all_goals (try (exfalso; simp_all [sfragOK, ContOK, sfragList, InitOK, stmtNE]; done))
    case breakS => exact ⟨rfl, ContNE.breakOut h₂ ‹_›⟩
    case continueS => exact ⟨rfl, ContNE.continueAt h₂ ‹_›⟩
    case nullStop => exact (hn ⟨_, _, _, _, rfl, .inl rfl⟩).elim
    case block body _ _ _ _ =>
      obtain ⟨body⟩ := body
      simp_all [NE, stmtNE, stmtNEArr, ContNE, brOf_endBlock, coOf_endBlock]
    case initEarly =>
      exfalso; simp only [ContOK, Bool.and_eq_true, decide_eq_true_eq, List.length_cons] at hkv; omega
    all_goals (try trivial)
    all_goals simp_all [NE, stmtNE, stmtNEList, ContNE, ECNE, brOf, coOf, Cont.breakOut, Cont.continueAt]
  | expr e c kv a stk m =>
    obtain ⟨he, hc, hkv⟩ := hf
    obtain ⟨h₁, h₂⟩ := hne
    cases hs
    all_goals (try (exfalso; simp_all [ECOK, ECNE]; done))
    all_goals (try (frag_vac he; done))
    all_goals (try trivial)
    all_goals (try (exact ⟨h₁, h₂⟩))
    case iteV b _ =>
      cases b <;> simp_all [NE, ECNE]
    case whileV b _ =>
      cases b <;> simp_all [NE, ECNE, ContNE, stmtNE, brOf, coOf, Cont.breakOut, Cont.continueAt]
    case doV b _ =>
      cases b <;> simp_all [NE, ECNE, stmtNE]
    case forV b _ =>
      cases b <;> simp_all [NE, ECNE, ContNE, stmtNE, brOf, coOf, Cont.breakOut, Cont.continueAt]
    all_goals simp_all [NE, stmtNE, ContNE, ECNE]
  | ret | wait | emit => exact hne.elim
  | _ => cases hs

end

/-! ### The cut derivation is the real state's -/

section
variable {σ ε : Type} {S : LTS σ ε}

/-- A derivation stopped at its first state of `Q`: no step from one. -/
theorem _root_.TrackerTheorems.Run.Reach.prune {I W Q : σ → Prop} {s : σ} (h : Reach S I W Q s) : Reach S (fun c => I c ∧ ¬ Q c) W Q s := by
  induction h with
  | done hq => exact .done hq
  | @wait s hw hi hu _ ih =>
    by_cases hq : Q s
    · exact .done hq
    · exact .wait hw ⟨hi, hq⟩ hu fun l s' hs hn he => ih l s' hs hn he
  | @step s hi hu hf he ht hfl hex _ ih =>
    by_cases hq : Q s
    · exact .done hq
    · exact .step ⟨hi, hq⟩ hu hf he ht hfl hex fun l s' hs => ih l s' hs

/-- A derivation keeps an invariant every step of it keeps. -/
theorem _root_.TrackerTheorems.Run.Reach.keep {I W Q P : σ → Prop} {s : σ} (h : Reach S I W Q s) (hp : P s)
    (hk : ∀ s l s', I s → P s → S.step s l s' → P s') : Reach S (fun c => I c ∧ P c) W Q s := by
  induction h with
  | done hq => exact .done hq
  | wait hw hi hu _ ih => exact .wait hw ⟨hi, hp⟩ hu fun l s' hs hn he => ih l s' hs hn he (hk _ _ _ hi hp hs)
  | step hi hu hf he ht hfl hex _ ih =>
    exact .step ⟨hi, hp⟩ hu hf he ht hfl hex fun l s' hs => ih l s' hs (hk _ _ _ hi hp hs)

end

section
variable {L : Linked} {E : EnvSpec}

theorem truncR_kind {s sv : State × List Event} (h : TruncR s sv) :
    (∃ st k kv a stk m, s.1 = .stmt st k a stk m ∧ sv.1 = .stmt st kv a stk m ∧ ContCut kv k) ∨
    (∃ e c k kv a stk m, s.1 = .expr e c k a stk m ∧ sv.1 = .expr e c kv a stk m ∧ ContCut kv k) ∨
    s.1 = sv.1 := by
  obtain ⟨s₁, t⟩ := s; obtain ⟨sv₁, tv⟩ := sv
  obtain ⟨-, h⟩ := h
  simp only at h ⊢
  cases h with
  | stmt hc => exact .inl ⟨_, _, _, _, _, _, rfl, rfl, hc⟩
  | expr hc => exact .inr (.inl ⟨_, _, _, _, _, _, _, rfl, rfl, hc⟩)
  | same => exact .inr (.inr rfl)

/-- The classifications of a real state are its cut state's. -/
theorem truncR_class {s sv : State × List Event} (h : TruncR s sv) (P : State → Prop)
    (hst : ∀ st k a stk m, ¬ P (.stmt st k a stk m)) (hex : ∀ e c k a stk m, ¬ P (.expr e c k a stk m))
    (hp : P s.1) : P sv.1 := by
  rcases truncR_kind h with ⟨_, _, _, _, _, _, e, -, -⟩ | ⟨_, _, _, _, _, _, _, e, -, -⟩ | e
  · rw [e] at hp; exact (hst _ _ _ _ _ hp).elim
  · rw [e] at hp; exact (hex _ _ _ _ _ _ hp).elim
  · rw [← e]; exact hp

set_option maxHeartbeats 1000000 in
/-- **A derivation of the cut state is one of the real state** (module
documentation): from a derivation of the cut state with no waiting
state, through states of the fragment (`hI`), of a cut state that
leaves only the way it ends (`NE`), one of every real state it cuts,
ending where the cut one does or where it is done with the segment
(`CutNull`). -/
theorem reach_of_cut {I W Q : State × List Event → Prop} (hW : ∀ c, ¬ W c) (hI : ∀ c, I c → SFragS c.1)
    (hQub : ∀ c, Q c → ¬ (openLTS L E).ub c)
    {sv : State × List Event} (h : Reach (openLTS L E) I W Q sv) (hne : NE sv.1) :
    ∀ s, TruncR s sv → Reach (openLTS L E) (Lift TruncR I) (Lift TruncR W)
      (Lift TruncR fun c => Q c ∨ CutNull c) s := by
  have h₁ := ((h.mono (R := fun c => Q c ∨ CutNull c) fun _ hq => .inl hq).prune).keep (P := fun c => NE c.1) hne
    fun c l c' hi hp hs => by
      obtain ⟨hs, -⟩ := hs
      exact NE.step (hI _ hi.1) hp (fun ⟨kv, a, stk, m, e, hk⟩ => hi.2 (.inr ⟨kv, a, stk, m, e, hk⟩)) hs
  intro s hr
  have := Reach.sim (S := openLTS L E) TruncR (fun _ _ _ hw => hW _ hw)
    (fun _ _ hr hu => by
      have := truncR_class hr (fun x => match x with | .wrong => True | _ => False)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h); simp only [openLTS] at hu ⊢; exact this hu)
    (fun _ _ hr hf => by
      have := truncR_class hr (fun x => match x with | .wait [] _ => True | .halted => True | _ => False)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h); simp only [openLTS] at hf ⊢; exact this hf)
    (fun _ _ hr hb => by
      have := truncR_class hr (fun x => match x with | .envWrong => True | _ => False)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h); simp only [openLTS] at hb ⊢; exact this hb)
    (fun _ _ hr ht => by
      have := truncR_class hr (fun x => match x with | .trapped => True | _ => False)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h); simp only [openLTS] at ht ⊢; exact this ht)
    (fun _ _ hr hf => by
      have := truncR_class hr (fun x => match x with | .refused => True | _ => False)
        (fun _ _ _ _ _ h => h) (fun _ _ _ _ _ _ h => h); simp only [openLTS] at hf ⊢; exact this hf)
    (fun c hq hu => by
      rcases hq with hq | ⟨kv, a, stk, m, e, -⟩
      · exact hQub c hq hu
      · obtain ⟨c₁, t⟩ := c; simp only [openLTS] at hu e; subst e; exact hu)
    (fun s sv hr hi _ _ ⟨l, sv', hs⟩ => by
      obtain ⟨⟨hi, hq⟩, hp⟩ := hi
      have hf := hI _ hi
      obtain ⟨hs, -⟩ := hs
      rcases truncR_kind hr with ⟨st, k, kv, a, stk, m, e, ev, hc⟩ | ⟨e₀, c, k, kv, a, stk, m, e, ev, hc⟩ | e
      · rw [ev] at hs hf hp
        by_cases hst : st = .null
        · subst hst
          obtain ⟨l', s'', h'⟩ := stmt_cut_null_prog hc (fun hk => hq (.inr ⟨kv, a, stk, m, ev, hk⟩)) hs
          exact ⟨l', (s'', s.2 ++ l'.toList), by rw [e, hr.1]; exact h', rfl⟩
        · obtain ⟨l', s'', h'⟩ := stmt_cut_prog hc hf.1 hst hs
          exact ⟨l', (s'', s.2 ++ l'.toList), by rw [e, hr.1]; exact h', rfl⟩
      · rw [ev] at hs hf
        obtain ⟨l', s'', h'⟩ := expr_cut_prog (k := k) hf.1 hf.2.1 hs
        exact ⟨l', (s'', s.2 ++ l'.toList), by rw [e, hr.1]; exact h', rfl⟩
      · exact ⟨l, (sv'.1, s.2 ++ l.toList), by rw [e, hr.1]; exact hs, rfl⟩)
    (fun s sv l s' hr hi _ _ _ ⟨hs, ht⟩ => by
      obtain ⟨⟨hi, hq⟩, hp⟩ := hi
      have hf := hI _ hi
      rcases truncR_kind hr with ⟨st, k, kv, a, stk, m, e, ev, hc⟩ | ⟨e₀, c, k, kv, a, stk, m, e, ev, hc⟩ | e
      · rw [e] at hs; rw [ev] at hf hp
        by_cases hst : st = .null
        · subst hst
          obtain ⟨sv'', h', hr'⟩ := stmt_cut_null hc (fun hk => hq (.inr ⟨kv, a, stk, m, ev, hk⟩)) hs
          exact ⟨(sv'', sv.2 ++ l.toList), ⟨by rw [ev, ← hr.1]; exact h', rfl⟩, by rw [ht, hr.1], hr'⟩
        · obtain ⟨sv'', h', hr'⟩ := stmt_cut hc hf.1 hp.1 hst hs
          exact ⟨(sv'', sv.2 ++ l.toList), ⟨by rw [ev, ← hr.1]; exact h', rfl⟩, by rw [ht, hr.1], hr'⟩
      · rw [e] at hs; rw [ev] at hf hp
        obtain ⟨sv'', h', hr'⟩ := expr_cut hc hf.1 hf.2.1 hp.1 hs
        exact ⟨(sv'', sv.2 ++ l.toList), ⟨by rw [ev, ← hr.1]; exact h', rfl⟩, by rw [ht, hr.1], hr'⟩
      · exact ⟨(s'.1, sv.2 ++ l.toList), ⟨by rw [← e, ← hr.1]; exact hs, rfl⟩, by rw [ht, hr.1], .same⟩)
    h₁ s hr
  exact this.weaken (fun c ⟨cv, hr, hi⟩ => ⟨cv, hr, hi.1.1⟩) fun _ h => h

end

end VerifiedCC.Logic.VCG
