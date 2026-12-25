/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Step

/-!
# Code without calls (#913, premise (B))

`exprNC`, `stmtNC` and the rest: the code contains no function call node
(`ExprNode.call`), at any depth, including inside statement expressions
and initialisers. `Linked.NoCalls L` asks it of every function body of
every unit of `L`. `stNC` asks it of everything a state can still run:
the current expression or statement, the continuations, the activation's
body (which jumps search) and the internal frames above the first frame
that is not internal. A loop's `ForInit` is a record that no rule runs,
and is not checked.

The bridge-only `link` (`LinkBridge.lean`) takes `Linked.NoCalls L` as premise (B).
-/

namespace VerifiedCC.Logic.NoCall

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.C

mutual
/-- No call node in the expression. -/
def exprNC : Ast.Expr → Bool
  | .mk n _ _ _ => nodeNC n

/-- No call node in the node, or in its operands. -/
def nodeNC : ExprNode → Bool
  | .call .. => false
  | .var _ | .intConst _ | .floatConst _ | .complexConst .. | .stringLit _ | .sizeofType ..
  | .alignofType .. | .atomicFence _ | .atomicSignalFence _ | .labelAddr .. => true
  | .vlaSizeof _ e | .conv _ e _ _ _ | .unary _ _ e | .logNot e | .deref e _ | .addrOf e | .member e _ _
  | .bitField e _ _ | .complexPart _ e | .incDec _ _ e _ _ _ | .ptrIncDec _ _ e _ | .vaArg e
  | .atomicLoad e _ _ => exprNC e
  | .arith _ _ a b _ | .cmp _ _ a b _ | .ptrAdd a b _ _ | .ptrDiff a b _ | .logAnd a b | .logOr a b
  | .comma a b | .assign a b | .compoundAssign _ _ a b _ _ _ _ | .ptrCompoundAssign a b _ _
  | .intPtrAddAssign a b _ _ | .atomicStore a b _ _ | .atomicExchange a b _ _ | .atomicRMW _ a b _ _
  | .vlaBoundExpr _ a b | .vmPtrIncDec _ _ a b =>
      exprNC a && exprNC b
  | .cond a b c | .vmPtrAdd a b c _ | .vmPtrDiff a b c | .atomicCompareExchange a b c _ _ _ _ _
  | .vmPtrCompoundAssign a b c _ =>
      exprNC a && exprNC b && exprNC c
  | .builtin _ args _ _ => exprArrNC args
  | .compoundLit _ steps => stepArrNC steps
  | .stmtExpr _ body v => stmtArrNC body && optNC v

def exprArrNC : Array Ast.Expr → Bool
  | ⟨es⟩ => exprListNC es

def exprListNC : List Ast.Expr → Bool
  | [] => true
  | e :: es => exprNC e && exprListNC es

def optNC : Option Ast.Expr → Bool
  | none => true
  | some e => exprNC e

def stepArrNC : Array InitStep → Bool
  | ⟨st⟩ => stepListNC st

def stepListNC : List InitStep → Bool
  | [] => true
  | .store _ e :: st => exprNC e && stepListNC st
  | _ :: st => stepListNC st

def stmtNC : Stmt → Bool
  | .expr e => exprNC e
  | .init _ steps => stepArrNC steps
  | .block _ body => stmtArrNC body
  | .ite c t e => exprNC c && stmtNC t && stmtNC e
  | .while c b | .switch c b => exprNC c && stmtNC b
  | .doWhile b c => stmtNC b && exprNC c
  | .for c st b _ => optNC c && optNC st && stmtNC b
  | .case _ _ b | .default b | .label _ b => stmtNC b
  | .ret e => optNC e
  | .vlaBound _ e | .vlaAlloc _ e _ => exprNC e
  | .vlaExit _ j => stmtNC j
  | .asm _ outs ins => exprArrNC outs && exprArrNC ins
  | .computedGoto e => exprNC e
  | .goto _ | .break | .continue | .null | .vlaFree _ | .vmDecl _ | .vmStatic .. | .pragma _ => true

def stmtArrNC : Array Stmt → Bool
  | ⟨ss⟩ => stmtListNC ss

def stmtListNC : List Stmt → Bool
  | [] => true
  | st :: ss => stmtNC st && stmtListNC ss
end

/-- **Premise (B)**: no function body of any unit of `L` contains a call. -/
def _root_.VerifiedCC.C.Linked.NoCalls (L : Linked) : Prop :=
  ∀ P ∈ L.units, ∀ f ∈ P.functions.toList, ∀ b, f.body = some b → stmtNC b.body = true

/-! ### Runtime expressions, continuations and states -/

mutual
/-- No call node in the runtime expression (a node's own operands
included, evaluated or not). -/
def rNC : RExpr → Bool
  | .src e => exprNC e
  | .val .. | .loc .. | .hole _ => true
  | .op n _ kids => nodeNC n && rListNC kids
  | .seqd n _ _ rest => nodeNC n && rNC rest
  | .pend _ e => rNC e

def rListNC : List RExpr → Bool
  | [] => true
  | r :: rs => rNC r && rListNC rs
end

def optRNC : Option RExpr → Bool
  | none => true
  | some r => rNC r

def slotNC : InitSlot → Bool
  | .step s => stepListNC [s]
  | .held _ e _ _ => exprNC e

def ecNC : ExprCont → Bool
  | .ite t e => stmtNC t && stmtNC e
  | .whileCond c b => exprNC c && stmtNC b
  | .doCond b c => stmtNC b && exprNC c
  | .forCond c st b _ | .forStep c st b _ => optNC c && optNC st && stmtNC b
  | .switchCond b => stmtNC b
  | .asmOp _ outs ins res _ => exprArrNC outs && exprArrNC ins && res.all optRNC
  | .initHold _ _ pre _ e post => pre.all slotNC && exprNC e && post.all slotNC
  | .tmps _ c => ecNC c
  | .discard | .ret | .init .. | .stmtVal | .initBF .. | .vlaBound .. | .vlaAlloc .. => true

def kNC : Cont → Bool
  | .stop => true
  | .seq rest k => stmtListNC rest && kNC k
  | .endBlock _ k | .endSwitch k => kNC k
  | .loopWhile c b k => exprNC c && stmtNC b && kNC k
  | .loopDo b c k => stmtNC b && exprNC c && kNC k
  | .loopFor c st b _ k => optNC c && optNC st && stmtNC b && kNC k
  | .initRest _ _ steps k => stepListNC steps && kNC k
  | .initSlots _ _ slots k => slots.all slotNC && kNC k
  | .stmtExpr _ v body e c k => optNC v && stmtListNC body && rNC e && ecNC c && kNC k

/-- The activation's body has no call. -/
def actNC (a : Act) : Bool := stmtNC a.body.body

/-- The internal frames above the first frame that is not internal have
no call. -/
def stkNC : List Frame → Bool
  | .internal e c k a :: stk => rNC e && ecNC c && kNC k && actNC a && stkNC stk
  | _ => true

/-- **Nothing the state can still run has a call** (no waiting state:
the steps this is kept by are the silent ones of an execution inside
the units). -/
def stNC : State → Bool
  | .stmt s k a stk _ => stmtNC s && kNC k && actNC a && stkNC stk
  | .expr e c k a stk _ => rNC e && ecNC c && kNC k && actNC a && stkNC stk
  | .ret _ k a stk _ => kNC k && actNC a && stkNC stk
  | .emit _ s => stNC s
  | .wait .. => false
  | .wrong | .envWrong | .halted | .trapped | .refused => true

/-! ### A call node at an evaluable position -/

theorem rListNC_iff : ∀ {rs : List RExpr}, rListNC rs = true ↔ ∀ r ∈ rs, rNC r = true
  | [] => by simp [rListNC]
  | r :: rs => by simp [rListNC, rListNC_iff]

theorem rNC_plug {e r r' e' : RExpr} (h : Plug e r r' e') (he : rNC e = true) : rNC r = true := by
  induction h with
  | here => exact he
  | kid hk _ ih =>
    simp only [rNC, Bool.and_eq_true, rListNC_iff] at he
    exact ih (he.2 _ (List.mem_of_getElem? hk))
  | seqd _ ih => simp only [rNC, Bool.and_eq_true] at he; exact ih he.2
  | pend _ ih => simp only [rNC] at he; exact ih he

theorem not_plug_call {e r' e' : RExpr} {f args fty gen ty kids} (he : rNC e = true)
    (h : Plug e (.op (.call f args fty gen) ty kids) r' e') : False := by
  have := rNC_plug h he
  simp [rNC, nodeNC] at this

/-! ### Steps keep it -/

theorem exprListNC_iff : ∀ {es : List Ast.Expr}, exprListNC es = true ↔ ∀ e ∈ es, exprNC e = true
  | [] => by simp [exprListNC]
  | e :: es => by simp [exprListNC, exprListNC_iff]

theorem exprArrNC_iff {es : Array Ast.Expr} : exprArrNC es = true ↔ ∀ e ∈ es.toList, exprNC e = true := by
  cases es; simp [exprArrNC, exprListNC_iff]

theorem stmtListNC_iff : ∀ {ss : List Stmt}, stmtListNC ss = true ↔ ∀ s ∈ ss, stmtNC s = true
  | [] => by simp [stmtListNC]
  | s :: ss => by simp [stmtListNC, stmtListNC_iff]

theorem stmtArrNC_iff {ss : Array Stmt} : stmtArrNC ss = true ↔ ∀ s ∈ ss.toList, stmtNC s = true := by
  cases ss; simp [stmtArrNC, stmtListNC_iff]

theorem stepArrNC_eq {st : Array InitStep} : stepArrNC st = stepListNC st.toList := by
  cases st; rfl

theorem stepListNC_store : ∀ {sts : List InitStep} {i : Nat} {path e}, stepListNC sts = true →
    sts[i]? = some (.store path e) → exprNC e = true
  | [], _, _, _, _, h => by simp at h
  | s :: sts, 0, _, _, hs, h => by
    simp at h; subst h; simp only [stepListNC, Bool.and_eq_true] at hs; exact hs.1
  | s :: sts, i + 1, _, _, hs, h => by
    have : stepListNC sts = true := by cases s <;> simp_all [stepListNC]
    exact stepListNC_store this (by simpa using h)

theorem stepListNC_tail {s : InitStep} {sts : List InitStep} (h : stepListNC (s :: sts) = true) :
    stepListNC sts = true := by
  cases s <;> simp_all [stepListNC]

theorem builtinKids_sub {b : Builtin} {args : Array Ast.Expr} {es : List Ast.Expr} (h : builtinKids b args = some es) :
    ∀ e ∈ es, e ∈ args.toList := by
  unfold builtinKids at h
  split at h
  all_goals first
    | (cases h; exact fun _ h => h)
    | (split at h <;> (try split at h) <;> simp_all <;>
        (subst_vars; intro e he; simp only [List.mem_cons, List.not_mem_nil, or_false] at he
         rcases he with rfl | rfl <;> simp))

theorem kidsOf_nc {n : ExprNode} {es : List Ast.Expr} (h : kidsOf n = some es) (hn : nodeNC n = true) :
    ∀ e ∈ es, exprNC e = true := by
  unfold kidsOf at h
  split at h
  all_goals first
    | (cases h; simp_all [nodeNC])
    | (simp only [nodeNC, exprArrNC_iff] at hn; exact fun e he => hn e (builtinKids_sub h e he))
    | simp_all

theorem vmKids_nc {n : ExprNode} {es : List Ast.Expr} (h : vmKids n = some es) (hn : nodeNC n = true) :
    ∀ e ∈ es, exprNC e = true := by
  unfold vmKids at h
  split at h <;> first | (cases h; simp_all [nodeNC]) | simp_all

theorem vmStride_nc {n : ExprNode} {e : Ast.Expr} (h : vmStride n = some e) (hn : nodeNC n = true) :
    exprNC e = true := by
  unfold vmStride at h
  split at h <;> first | (cases h; simp_all [nodeNC]) | simp_all

theorem rList_set {kids : List RExpr} {i : Nat} {k : RExpr} (h : ∀ r ∈ kids, rNC r = true) (hk : rNC k = true) :
    ∀ r ∈ kids.set i k, rNC r = true := by
  intro r hr
  rcases List.mem_or_eq_of_mem_set hr with hr | rfl
  · exact h r hr
  · exact hk

theorem litSlots_nc {x : String} {ty : QualType} {sts : List InitStep} : ∀ r ∈ litSlots x ty sts, rNC r = true := by
  simp [litSlots, litOpen, rNC, nodeNC, rListNC, stepArrNC, stepListNC]

theorem litHold_nc {v : Val} {e : Ast.Expr} : ∀ {sts : List InitStep} {hs : List RExpr}, (∀ r ∈ hs, rNC r = true) →
    ∀ r ∈ litHold v e sts hs, rNC r = true
  | .store _ e' :: sts, h :: hs, hh => by
    intro r hr
    simp only [litHold, List.mem_cons] at hr
    rcases hr with rfl | hr
    · split <;> simp_all [rNC]
    · exact litHold_nc (fun r hr => hh r (List.mem_cons_of_mem _ hr)) r hr
  | .zero _ :: sts, h :: hs, hh | .string .. :: sts, h :: hs, hh => by
    intro r hr
    simp only [litHold, List.mem_cons] at hr
    rcases hr with rfl | hr
    · exact hh _ List.mem_cons_self
    · exact litHold_nc (fun r hr => hh r (List.mem_cons_of_mem _ hr)) r hr
  | [], hs, hh | _ :: _, [], hh => by simp_all [litHold]

set_option maxHeartbeats 8000000 in
theorem red_nc {X : Ctx} {r : RExpr} {m : Mem} {r' : RExpr} {m' : Mem} (h : Red X r m r' m') (hr : rNC r = true) :
    rNC r' = true := by
  induction h
  all_goals simp_all [rNC, nodeNC, rListNC_iff, exprNC, stepArrNC_eq]
  all_goals first
    | exact kidsOf_nc ‹_› hr
    | exact vmKids_nc ‹_› hr
    | exact vmStride_nc ‹_› hr.1
    | exact vmStride_nc ‹_› hr
    | exact stepListNC_tail hr.1
    | (have he := stepListNC_store hr.1 (by rw [Array.getElem?_toList]; assumption)
       simp [stepListNC, he])
    | exact rList_set hr.2 (by have := hr.2 _ (List.mem_of_getElem? ‹_›); simpa [rNC] using this)
    | (intro a ha; exact exprArrNC_iff.1 hr a (by simpa using ha))
    | exact litSlots_nc
    | exact litHold_nc hr.2.2
    | exact rList_set hr.2 ‹_›
    | (simp only [exprArrNC_iff] at hr; exact hr)
    | (split <;> simp_all [rNC, nodeNC])

theorem rNC_plug_fill {e r r' e' : RExpr} (h : Plug e r r' e') (he : rNC e = true) (hr : rNC r' = true) :
    rNC e' = true := by
  induction h with
  | here => exact hr
  | kid hk _ ih =>
    simp only [rNC, Bool.and_eq_true, rListNC_iff] at he ⊢
    exact ⟨he.1, rList_set he.2 (ih (he.2 _ (List.mem_of_getElem? hk)) hr)⟩
  | seqd _ ih => simp only [rNC, Bool.and_eq_true] at he ⊢; exact ⟨he.1, ih he.2 hr⟩
  | pend _ ih => simp only [rNC] at he ⊢; exact ih he hr

theorem rNC_plugRet_fill {e r r' e' : RExpr} (h : PlugRet e r r' e') (he : rNC e = true) (hr : rNC r' = true) :
    rNC e' = true := by
  induction h with
  | here => exact hr
  | kid hk _ ih =>
    simp only [rNC, Bool.and_eq_true, rListNC_iff] at he ⊢
    exact ⟨he.1, rList_set he.2 (ih (he.2 _ (List.mem_of_getElem? hk)) hr)⟩
  | seqd _ ih => simp only [rNC, Bool.and_eq_true] at he ⊢; exact ⟨he.1, ih he.2 hr⟩
  | pend _ ih => simp only [rNC] at he ⊢; exact ih he hr

theorem rNC_plugRet {e r r' e' : RExpr} (h : PlugRet e r r' e') (he : rNC e = true) : rNC r = true := by
  induction h with
  | here => exact he
  | kid hk _ ih =>
    simp only [rNC, Bool.and_eq_true, rListNC_iff] at he
    exact ih (he.2 _ (List.mem_of_getElem? hk))
  | seqd _ ih => simp only [rNC, Bool.and_eq_true] at he; exact ih he.2
  | pend _ ih => simp only [rNC] at he; exact ih he

theorem rNC_plug2 {e r a ea b eb : RExpr} (h : Plug2 e r a ea b eb) (he : rNC e = true) (ha : rNC a = true)
    (hb : rNC b = true) : rNC ea = true ∧ rNC eb = true := by
  induction h with
  | here => exact ⟨ha, hb⟩
  | kid hk _ ih =>
    simp only [rNC, Bool.and_eq_true, rListNC_iff] at he ⊢
    have := ih (he.2 _ (List.mem_of_getElem? hk)) ha hb
    exact ⟨⟨he.1, rList_set he.2 this.1⟩, ⟨he.1, rList_set he.2 this.2⟩⟩
  | seqd _ ih =>
    simp only [rNC, Bool.and_eq_true] at he ⊢; have := ih he.2 ha hb; exact ⟨⟨he.1, this.1⟩, he.1, this.2⟩
  | pend _ ih => simp only [rNC] at he ⊢; exact ih he ha hb

theorem rNC_plugRed_fill {e r r' e' : RExpr} (h : PlugRed e r r' e') (he : rNC e = true) (hr : rNC r' = true) :
    rNC e' = true := by
  unfold PlugRed at h; split at h
  · exact rNC_plugRet_fill h he hr
  · exact rNC_plug_fill h he hr

theorem rNC_plugRed {e r r' e' : RExpr} (h : PlugRed e r r' e') (he : rNC e = true) : rNC r = true := by
  unfold PlugRed at h; split at h
  · exact rNC_plugRet h he
  · exact rNC_plug h he

set_option maxHeartbeats 8000000 in
theorem atomicStep_nc {X : Ctx} {r : RExpr} {m : Mem} {acc : AtomicAcc} {r' : RExpr} {m' : Mem}
    (h : AtomicStep X r m acc r' m') (hr : rNC r = true) : rNC r' = true := by
  cases h <;> simp_all [rNC, nodeNC, rListNC_iff]

/-- No call in one initialisation step. -/
def stepNC : InitStep → Bool
  | .store _ e => exprNC e
  | _ => true

theorem stepListNC_iff : ∀ {sts : List InitStep}, stepListNC sts = true ↔ ∀ s ∈ sts, stepNC s = true
  | [] => by simp [stepListNC]
  | .store _ e :: sts => by simp [stepListNC, stepNC, stepListNC_iff]
  | .zero _ :: sts => by simp [stepListNC, stepNC, stepListNC_iff]
  | .string .. :: sts => by simp [stepListNC, stepNC, stepListNC_iff]

theorem allocLocals_body {L : Linked} {a a' : Act} {m m' : Mem} {xs bs} (h : AllocLocals L a m xs a' m' bs) :
    a'.body = a.body := by
  induction h with
  | nil => rfl
  | cons _ _ _ _ ih => exact ih

theorem enter_body {L : Linked} {a a' : Act} {m m' : Mem} {fs k k'} (h : Enter L a m fs k a' m' k') :
    a'.body = a.body := by
  induction h with
  | nil => rfl
  | block hal _ ih => exact ih.trans (allocLocals_body hal)
  | _ _ ih => exact ih

/-! ### Jumps -/

/-- No call in a frame of a jump's path. -/
def pfNC : PathFrame → Bool
  | .seq rest => stmtListNC rest
  | .loopWhile c b => exprNC c && stmtNC b
  | .loopDo b c => stmtNC b && exprNC c
  | .loopFor c st b _ => optNC c && optNC st && stmtNC b
  | .block _ | .endSwitch => true

mutual
theorem seek_nc (J : JumpTo) : ∀ (s : Stmt) {fs t}, seek J s = some (fs, t) → stmtNC s = true →
    (∀ f ∈ fs, pfNC f = true) ∧ stmtNC t = true
  | .label l t', fs, t, h, hs => by
    simp only [seek] at h; split at h
    · cases h; simpa [stmtNC] using hs
    · exact seek_nc J t' h (by simpa [stmtNC] using hs)
  | .case lo hi t', fs, t, h, hs => by
    simp only [seek] at h; split at h
    · cases h; simpa [stmtNC] using hs
    · exact seek_nc J t' h (by simpa [stmtNC] using hs)
  | .default t', fs, t, h, hs => by
    simp only [seek] at h; split at h
    · cases h; simpa [stmtNC] using hs
    · exact seek_nc J t' h (by simpa [stmtNC] using hs)
  | .block xs body, fs, t, h, hs => by
    simp only [seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    cases he
    have := seekArr_nc J body h' (by simpa [stmtNC] using hs)
    exact ⟨by simpa [pfNC] using this.1, this.2⟩
  | .ite c a b, fs, t, h, hs => by
    simp only [seek] at h
    simp only [stmtNC, Bool.and_eq_true] at hs
    cases ha : seek J a with
    | some x => rw [ha] at h; cases h; exact seek_nc J a ha hs.1.2
    | none => rw [ha] at h; exact seek_nc J b h hs.2
  | .while c b, fs, t, h, hs => by
    simp only [seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    cases he
    simp only [stmtNC, Bool.and_eq_true] at hs
    have := seek_nc J b h' hs.2
    exact ⟨by simpa [pfNC, hs] using this.1, this.2⟩
  | .doWhile b c, fs, t, h, hs => by
    simp only [seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    cases he
    simp only [stmtNC, Bool.and_eq_true] at hs
    have := seek_nc J b h' hs.1
    exact ⟨by simpa [pfNC, hs] using this.1, this.2⟩
  | .for c st b i, fs, t, h, hs => by
    simp only [seek, Option.map_eq_some_iff] at h
    obtain ⟨⟨fs', t'⟩, h', he⟩ := h
    cases he
    simp only [stmtNC, Bool.and_eq_true] at hs
    have := seek_nc J b h' hs.2
    exact ⟨by simpa [pfNC, hs] using this.1, this.2⟩
  | .switch c b, fs, t, h, hs => by
    simp only [seek] at h
    split at h
    · simp only [Option.map_eq_some_iff] at h
      obtain ⟨⟨fs', t'⟩, h', he⟩ := h
      cases he
      simp only [stmtNC, Bool.and_eq_true] at hs
      have := seek_nc _ b h' hs.2
      exact ⟨by simpa [pfNC] using this.1, this.2⟩
    · cases h
  | .expr _, _, _, h, _ | .init .., _, _, h, _ | .goto _, _, _, h, _ | .computedGoto _, _, _, h, _
  | .break, _, _, h, _ | .continue, _, _, h, _ | .ret _, _, _, h, _ | .null, _, _, h, _
  | .vlaBound .., _, _, h, _ | .vlaAlloc .., _, _, h, _ | .vlaFree _, _, _, h, _ | .vlaExit .., _, _, h, _
  | .vmDecl _, _, _, h, _ | .vmStatic .., _, _, h, _ | .asm .., _, _, h, _ | .pragma _, _, _, h, _ => by
    simp [seek] at h

theorem seekArr_nc (J : JumpTo) : ∀ (ss : Array Stmt) {fs t}, seekArr J ss = some (fs, t) → stmtArrNC ss = true →
    (∀ f ∈ fs, pfNC f = true) ∧ stmtNC t = true
  | ⟨ss⟩, _, _, h, hs => seekList_nc J ss h hs

theorem seekList_nc (J : JumpTo) : ∀ (ss : List Stmt) {fs t}, seekList J ss = some (fs, t) →
    stmtListNC ss = true → (∀ f ∈ fs, pfNC f = true) ∧ stmtNC t = true
  | [], _, _, h, _ => by simp [seekList] at h
  | s :: ss, fs, t, h, hs => by
    simp only [stmtListNC, Bool.and_eq_true] at hs
    simp only [seekList] at h
    split at h
    · rename_i fs' t' hk
      cases h
      have := seek_nc J s hk hs.1
      exact ⟨by simpa [pfNC, hs.2] using this.1, this.2⟩
    · exact seekList_nc J ss h hs.2
end

theorem selectCase_nc {v : Int} {body : Stmt} {fs t} (h : selectCase v body = some (fs, t)) (hb : stmtNC body = true) :
    (∀ f ∈ fs, pfNC f = true) ∧ stmtNC t = true := by
  unfold selectCase at h
  cases hc : seek (.case v) body with
  | some x => rw [hc] at h; cases h; exact seek_nc _ body hc hb
  | none => rw [hc] at h; exact seek_nc _ body h hb

theorem breakOut_nc : ∀ {k : Cont} {bs k'}, k.breakOut = some (bs, k') → kNC k = true → kNC k' = true
  | .stop, _, _, h, _ => by simp [Cont.breakOut] at h
  | .seq _ k, _, _, h, hk | .initRest _ _ _ k, _, _, h, hk | .initSlots _ _ _ k, _, _, h, hk => by
    simp only [Cont.breakOut] at h; simp only [kNC, Bool.and_eq_true] at hk; exact breakOut_nc h hk.2
  | .endBlock _ k, _, _, h, hk => by
    simp only [Cont.breakOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, h, he⟩ := h; cases he; exact breakOut_nc h hk
  | .stmtExpr _ _ _ _ _ k, _, _, h, hk => by
    simp only [Cont.breakOut, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, h, he⟩ := h; cases he
    simp only [kNC, Bool.and_eq_true] at hk; exact breakOut_nc h hk.2
  | .loopWhile .., _, _, h, hk | .loopDo .., _, _, h, hk | .loopFor .., _, _, h, hk => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h
    simp only [kNC, Bool.and_eq_true] at hk; exact hk.2
  | .endSwitch k, _, _, h, hk => by
    simp only [Cont.breakOut, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hk

theorem continueAt_nc : ∀ {k : Cont} {bs k'}, k.continueAt = some (bs, k') → kNC k = true → kNC k' = true
  | .stop, _, _, h, _ => by simp [Cont.continueAt] at h
  | .seq _ k, _, _, h, hk | .initRest _ _ _ k, _, _, h, hk | .initSlots _ _ _ k, _, _, h, hk => by
    simp only [Cont.continueAt] at h; simp only [kNC, Bool.and_eq_true] at hk; exact continueAt_nc h hk.2
  | .endSwitch k, _, _, h, hk => by simp only [Cont.continueAt] at h; exact continueAt_nc h hk
  | .endBlock _ k, _, _, h, hk => by
    simp only [Cont.continueAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, h, he⟩ := h; cases he; exact continueAt_nc h hk
  | .stmtExpr _ _ _ _ _ k, _, _, h, hk => by
    simp only [Cont.continueAt, Option.map_eq_some_iff] at h
    obtain ⟨⟨_, _⟩, h, he⟩ := h; cases he
    simp only [kNC, Bool.and_eq_true] at hk; exact continueAt_nc h hk.2
  | .loopWhile .., _, _, h, hk | .loopDo .., _, _, h, hk | .loopFor .., _, _, h, hk => by
    simp only [Cont.continueAt, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨-, rfl⟩ := h; exact hk

theorem base_nc (k : Cont) (h : kNC k = true) : kNC k.base = true := by
  fun_induction Cont.base k <;> simp_all [kNC]

theorem addBase_nc (b : BlockId) (k : Cont) : kNC (k.addBase b) = kNC k := by
  fun_induction Cont.addBase b k <;> simp_all [kNC]

theorem dropBase_nc (bs : List BlockId) (k : Cont) : kNC (k.dropBase bs) = kNC k := by
  fun_induction Cont.dropBase bs k <;> simp_all [kNC]

theorem addTmp_nc (b : BlockId) (c : ExprCont) : ecNC (c.addTmp b) = ecNC c := by
  cases c <;> simp [ExprCont.addTmp, ecNC]

theorem keptPart_nc (a : Act) (keep : List BlockId) : ∀ {fs : List PathFrame} {k : Cont}, (∀ f ∈ fs, pfNC f = true) →
    kNC k = true → kNC (keptPart a keep fs k).1 = true ∧ ∀ f ∈ (keptPart a keep fs k).2, pfNC f = true
  | [], k, _, hk => by simp [keptPart, hk]
  | .seq rest :: fs, k, hf, hk | .loopWhile _ _ :: fs, k, hf, hk | .loopDo _ _ :: fs, k, hf, hk
  | .loopFor .. :: fs, k, hf, hk | .endSwitch :: fs, k, hf, hk => by
    simp only [keptPart]
    refine keptPart_nc a keep (fun f h => hf f (List.mem_cons_of_mem _ h)) ?_
    have := hf _ List.mem_cons_self
    simp_all [kNC, pfNC]
  | .block xs :: fs, k, hf, hk => by
    simp only [keptPart]
    split
    · exact keptPart_nc a keep (fun f h => hf f (List.mem_cons_of_mem _ h)) (by simpa [kNC] using hk)
    · exact ⟨hk, hf⟩

theorem seekIn_nc (l : String) : ∀ {k : Cont} {fs t f}, k.seekIn l = some (fs, t, f) → kNC k = true →
    (∀ x ∈ fs, pfNC x = true) ∧ stmtNC t = true ∧ kNC f = true
  | .stop, _, _, _, h, _ => by simp [Cont.seekIn] at h
  | .seq _ k, _, _, _, h, hk | .loopWhile _ _ k, _, _, _, h, hk | .loopDo _ _ k, _, _, _, h, hk
  | .loopFor _ _ _ _ k, _, _, _, h, hk | .initRest _ _ _ k, _, _, _, h, hk | .initSlots _ _ _ k, _, _, _, h, hk => by
    simp only [Cont.seekIn] at h; simp only [kNC, Bool.and_eq_true] at hk; exact seekIn_nc l h hk.2
  | .endBlock _ k, _, _, _, h, hk | .endSwitch k, _, _, _, h, hk => by
    simp only [Cont.seekIn] at h; exact seekIn_nc l h hk
  | .stmtExpr bs v body e c k, _, _, _, h, hk => by
    simp only [Cont.seekIn] at h
    simp only [kNC, Bool.and_eq_true] at hk
    split at h
    · rename_i fs' t' hs
      cases h
      have := seekList_nc _ body hs hk.1.1.1.2
      exact ⟨this.1, this.2, by simp_all [kNC]⟩
    · exact seekIn_nc l h hk.2

theorem enter_nc {L : Linked} {a a' : Act} {m m' : Mem} {fs k k'} (h : Enter L a m fs k a' m' k')
    (hf : ∀ f ∈ fs, pfNC f = true) (hk : kNC k = true) : kNC k' = true := by
  induction h with
  | nil => exact hk
  | block _ _ ih => exact ih (fun f h => hf f (List.mem_cons_of_mem _ h)) hk
  | _ _ ih =>
    refine ih (fun f h => hf f (List.mem_cons_of_mem _ h)) ?_
    have := hf _ List.mem_cons_self
    simp_all [kNC, pfNC]

theorem stkNC_recordEv : ∀ {stk : List Frame} (ev : Event), stkNC stk = true → stkNC (recordEv stk ev) = true
  | [], _, h => h
  | .internal e c k a :: stk, ev, h => by
    simp only [recordEv, stkNC, Bool.and_eq_true] at h ⊢; exact ⟨h.1, stkNC_recordEv ev h.2⟩
  | .pending .. :: _, _, _ | .asm .. :: _, _, _ => by simp [recordEv, stkNC]

theorem stkNC_recordEvs {stk : List Frame} : ∀ (evs : List Event), stkNC stk = true → stkNC (evs.foldl recordEv stk) = true
  | [], h => h
  | ev :: evs, h => stkNC_recordEvs (stk := recordEv stk ev) evs (stkNC_recordEv ev h)

set_option maxHeartbeats 8000000 in
theorem volRMW_nc {T : Target} {es : Array LeanCFrontend.Ast.EnumInfo} {P : Program} {r : RExpr} {m : Mem} {evs} {r' : RExpr} {m' : Mem}
    (h : VolRMW T es P r m evs r' m') : rNC r' = true := by
  cases h <;> simp [rNC]

theorem rmwAfterRead_nc {r : RExpr} (h : rNC r = true) : rNC (rmwAfterRead r) = true := by
  unfold rmwAfterRead; split <;> simp_all [rNC]

theorem callStep_plug {L : Linked} {E : EnvSpec} {log : List Event} {e : RExpr} {c : ExprCont} {k : Cont} {a : Act}
    {stk : List Frame} {m : Mem} {l : Option Event} {s : State} (h : CallStep L E log e c k a stk m l s) :
    ∃ f args fty gen ty kids x e', Plug e (.op (.call f args fty gen) ty kids) x e' := by
  cases h <;> exact ⟨_, _, _, _, _, _, _, _, ‹_›⟩

@[simp] theorem stepNC_store {p : Array SubobjectStep} {e : Ast.Expr} : stepNC (.store p e) = exprNC e := rfl
@[simp] theorem stepNC_zero {p : Array SubobjectStep} : stepNC (.zero p) = true := rfl
@[simp] theorem stepNC_string {p : Array SubobjectStep} {u c} : stepNC (.string p u c) = true := rfl

/-- The simp set of the `NC` invariant. -/
macro "nc_simp" : tactic => `(tactic| simp_all [stNC, kNC, ecNC, stkNC, actNC, rNC, nodeNC, rListNC_iff, exprNC,
    stmtNC, optNC, stmtArrNC_iff, stmtListNC_iff, stepArrNC_eq, stepListNC_iff, slotNC, allocLocals_body,
    enter_body, addBase_nc, dropBase_nc, addTmp_nc, Act.bind, stkNC_recordEvs, exprArrNC_iff, optRNC])

/-- The statement a function runs (`Step`'s `goto` rules seek in it)
has no call when its body has none: `volEntry`'s initialisations read
the parameters (`paramRead`), calling nothing. -/
theorem entry_nc (b : FunctionBody) (h : stmtNC b.body = true) :
    stmtNC (if hasVolParam b then volEntry b else b.body) = true := by
  split
  · rw [volEntry, stmtNC, stmtArrNC_iff]
    intro s hs
    simp only [Array.toList_push, List.toList_toArray, List.mem_append, List.mem_filterMap, List.mem_singleton] at hs
    rcases hs with ⟨p, -, hp⟩ | rfl
    · split at hp
      · cases hp; simp [stmtNC, stepArrNC_eq, stepListNC, paramRead, exprNC, nodeNC]
      · cases hp
    · exact h
  · exact h

set_option maxHeartbeats 8000000 in
/-- **Every silent step keeps `stNC`.** -/
theorem step_nc {L : Linked} {E : EnvSpec} {log : List Event} {s s' : State} (h : Step L E log s none s')
    (hs : stNC s = true) : stNC s' = true := by
  have hS : ∀ {st k a stk m}, stNC (.stmt st k a stk m) = true →
      stmtNC st = true ∧ kNC k = true ∧ actNC a = true ∧ stkNC stk = true := by
    intro st k a stk m h; simp only [stNC, Bool.and_eq_true] at h; exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩
  have hX : ∀ {e c k a stk m}, stNC (.expr e c k a stk m) = true →
      rNC e = true ∧ ecNC c = true ∧ kNC k = true ∧ actNC a = true ∧ stkNC stk = true := by
    intro e c k a stk m h; simp only [stNC, Bool.and_eq_true] at h
    exact ⟨h.1.1.1.1, h.1.1.1.2, h.1.1.2, h.1.2, h.2⟩
  cases h
  case breakS => have := breakOut_nc ‹_› (hS hs).2.1; nc_simp
  case continueS => have := continueAt_nc ‹_› (hS hs).2.1; nc_simp
  case gotoLeave l k a stk m fs t k₁ rest hseek hkept _ =>
    have h1 := seek_nc _ _ hseek (entry_nc a.body (hS hs).2.2.1)
    have h2 := keptPart_nc a k.scopes h1.1 (base_nc _ (hS hs).2.1)
    rw [hkept] at h2
    nc_simp
  case gotoS l k a stk m fs t k₁ rest a' m' k' hseek hkept _ hent =>
    have h1 := seek_nc _ _ hseek (entry_nc a.body (hS hs).2.2.1)
    have h2 := keptPart_nc a k.scopes h1.1 (base_nc _ (hS hs).2.1)
    rw [hkept] at h2
    have h3 := enter_nc hent h2.2 h2.1
    have h4 := enter_body hent
    nc_simp
  case gotoInLeave l k a stk m fs t f k₁ rest hseek hkept _ =>
    have h1 := seekIn_nc _ hseek (hS hs).2.1
    have h2 := keptPart_nc a k.scopes h1.1 h1.2.2
    rw [hkept] at h2
    nc_simp
  case gotoInS l k a stk m fs t f k₁ rest a' m' k' hseek hkept _ hent =>
    have h1 := seekIn_nc _ hseek (hS hs).2.1
    have h2 := keptPart_nc a k.scopes h1.1 h1.2.2
    rw [hkept] at h2
    have h3 := enter_nc hent h2.2 h2.1
    have h4 := enter_body hent
    nc_simp
  case switchV =>
    have hx := hX hs
    have h1 := selectCase_nc ‹_› (by simpa [ecNC] using hx.2.1)
    have h3 := enter_nc ‹_› h1.1 (by simpa [kNC] using hx.2.2.1)
    have h4 := enter_body ‹Enter _ _ _ _ _ _ _ _›
    nc_simp
  case exprStep =>
    have hx := hX hs
    have h1 := rNC_plugRed_fill ‹_› hx.1 (red_nc ‹_› (rNC_plugRed ‹_› hx.1))
    nc_simp
  case atomic =>
    have hx := hX hs
    have h1 := rNC_plugRet_fill ‹_› hx.1 (atomicStep_nc ‹_› (rNC_plugRet ‹_› hx.1))
    nc_simp
  case call =>
    exfalso
    obtain ⟨_, _, _, _, _, _, _, _, hp⟩ := callStep_plug ‹CallStep _ _ _ _ _ _ _ _ _ _ _›
    exact not_plug_call (hX hs).1 hp
  case alloca =>
    have h1 := rNC_plugRet_fill ‹_› (hX hs).1 (show rNC (.val _ _) = true from rfl)
    nc_simp
  case retInternal =>
    simp only [stNC, stkNC, Bool.and_eq_true] at hs
    have h1 := rNC_plugRet_fill ‹_› hs.2.1.1.1.1 (show rNC (.val _ _) = true from rfl)
    nc_simp
  case retInternalMem =>
    simp only [stNC, stkNC, Bool.and_eq_true] at hs
    have h1 := rNC_plugRet_fill ‹PlugRet _ _ _ _› hs.2.1.1.1.1 (show rNC (.val _ _) = true from rfl)
    nc_simp
  case retInternalMemMissing =>
    simp only [stNC, stkNC, Bool.and_eq_true] at hs
    have h1 := rNC_plugRet_fill ‹_› hs.2.1.1.1.1 (show rNC (.val _ _) = true from rfl)
    nc_simp
  case stmtExprS =>
    have hx := hX hs
    have h0 := rNC_plug ‹_› hx.1
    have h1 := rNC_plug_fill ‹_› hx.1 (show rNC (.hole _) = true from rfl)
    have h4 := allocLocals_body ‹AllocLocals _ _ _ _ _ _ _›
    simp only [rNC, exprNC, nodeNC, Bool.and_eq_true] at h0
    nc_simp
  case stmtExprVal =>
    have h1 := rNC_plug_fill ‹_› (by simp_all [stNC, kNC]) (show rNC (.val _ _) = true from rfl)
    nc_simp
  case stmtExprLoc =>
    have h1 := rNC_plug_fill ‹_› (by simp_all [stNC, kNC]) (show rNC (.loc _ _) = true from rfl)
    nc_simp
  case stmtExprVoid =>
    have h1 := rNC_plug_fill ‹_› (by simp_all [stNC, kNC]) (show rNC (.val _ _) = true from rfl)
    nc_simp
  case asmS info outs ins k a stk m j e hj =>
    have hx := hS hs
    simp only [stmtNC, Bool.and_eq_true, exprArrNC_iff] at hx
    have h1 : exprNC e = true := by
      have hm := List.mem_of_getElem? hj
      rcases List.mem_append.1 hm with hm | hm
      · exact hx.1.1 _ hm
      · exact hx.1.2 _ hm
    nc_simp
  case asmNext r fp info outs ins res i k a stk m j e _ _ _ hj =>
    have hx := hX hs
    simp only [ecNC, Bool.and_eq_true, exprArrNC_iff] at hx
    have h1 : exprNC e = true := by
      have hm := List.mem_of_getElem? hj
      rcases List.mem_append.1 hm with hm | hm
      · exact hx.2.1.1.1 _ hm
      · exact hx.2.1.1.2 _ hm
    have h2 : (res.set i (some r)).all optRNC = true := by
      rw [List.all_eq_true]
      intro o ho
      rcases List.mem_or_eq_of_mem_set ho with ho | rfl
      · exact List.all_eq_true.1 hx.2.1.2 o ho
      · exact hx.1
    nc_simp
  case volRMW =>
    have hx := hX hs
    have h0 := rNC_plug2 ‹_› hx.1 (volRMW_nc ‹_›) (rmwAfterRead_nc (volRMW_nc ‹_›))
    nc_simp
  case initEarly b ty s₀ s₁ rest pre path e post k a stk m heq _ _ _ =>
    simp only [stNC, kNC, Bool.and_eq_true, stepListNC_iff] at hs
    have h1 := hs.1.1.2.1 (.store path e) (by rw [heq]; simp)
    simp only [stepNC_store] at h1
    nc_simp
  case block => have := allocLocals_body ‹AllocLocals _ _ _ _ _ _ _›; nc_simp
  case initZeroSplit =>
    nc_simp
    intro s hs'
    rcases hs' with ⟨_, _, rfl⟩ | hs'
    · rfl
    · simp_all
  all_goals nc_simp
  all_goals (split <;> nc_simp)

end VerifiedCC.Logic.NoCall
