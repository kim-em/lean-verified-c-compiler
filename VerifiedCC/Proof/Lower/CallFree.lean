/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.CodeStmt

/-!
# The lowered code of an expression of no effect has no call

`St.callFree`: a statement has no `Instr.call`, at any depth (a
`callMem` is no `Instr.call`). `CallFree code`: every statement of the
code is call-free. The lowered code of an expression with no effect
(`noEffect`: no call, builtin, store or volatile read at any node) is
call-free (`lowR_cf`, `lowL_cf`, `calleeR_cf`, `lowArgs_cf`, by
induction on the relations, as `lowR_jf`; only `callVoid` and `callVal`
lower to an `Instr.call`, and their node is no `noEffect` node), and so
is the code of a call returned in memory but for its `callMem`
(`memCall_cf`).

`MemMRAt` (Quake Q5 PR C2-low-1b-iii) keeps the call-freedom of the
code it still has to run before its `callMem`: a state of its match is
at no `Instr.call` of the target.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower

/-- The statement has no `Instr.call`, at any depth. -/
def St.callFree : St → Bool
  | .instr (.call ..) => false
  | .skip | .instr _ | .callMem .. | .endFull | .exit _ | .ret _ | .trap | .dynAlloc .. | .dynFree _ | .alloca ..
  | .goto .. => true
  | .seq a b | .ite _ a b => St.callFree a && St.callFree b
  | .block b | .loop b | .scope _ b | .dynExit _ b | .label _ b | .case _ _ _ b | .dflt _ b | .switch _ b => St.callFree b

/-- Every statement of the code has no `Instr.call`, at any depth. -/
def CallFree (code : List St) : Prop := code.all St.callFree = true

theorem CallFree.nil : CallFree [] := rfl

theorem CallFree.append {a b : List St} (ha : CallFree a) (hb : CallFree b) : CallFree (a ++ b) := by
  simp only [CallFree, List.all_append, Bool.and_eq_true] at *; exact ⟨ha, hb⟩

theorem CallFree.cons {s : St} {l : List St} (hs : St.callFree s = true) (hl : CallFree l) : CallFree (s :: l) := by
  simp only [CallFree, List.all_cons, Bool.and_eq_true] at *; exact ⟨hs, hl⟩

theorem CallFree.head {s : St} {l : List St} (h : CallFree (s :: l)) : St.callFree s = true := by
  simp only [CallFree, List.all_cons, Bool.and_eq_true] at h; exact h.1

theorem CallFree.tail {s : St} {l : List St} (h : CallFree (s :: l)) : CallFree l := by
  simp only [CallFree, List.all_cons, Bool.and_eq_true] at h; exact h.2

theorem CallFree.left {a b : List St} (h : CallFree (a ++ b)) : CallFree a := by
  simp only [CallFree, List.all_append, Bool.and_eq_true] at h; exact h.1

theorem CallFree.right {a b : List St} (h : CallFree (a ++ b)) : CallFree b := by
  simp only [CallFree, List.all_append, Bool.and_eq_true] at h; exact h.2

theorem callFree_seqList : ∀ l : List St, St.callFree (seqList l) = l.all St.callFree
  | [] => rfl
  | [s] => by simp [seqList]
  | s :: t :: l => by
    show St.callFree (Lc.Stmt.seq s (seqList (t :: l))) = _
    rw [St.callFree, callFree_seqList (t :: l)]; simp

theorem CallFree.seqCF {l : List St} (h : CallFree l) : St.callFree (seqList l) = true := by
  rw [callFree_seqList]; exact h

theorem CallFree.ite {w s} (c : Expr (.int w s)) {a b : St} (ha : St.callFree a = true) (hb : St.callFree b = true) :
    CallFree [.ite c a b] := by
  simp [CallFree, St.callFree, ha, hb]

theorem condR_cf {fl v n cc cv n'} (h : CondRAt fl v n cc cv n') : CallFree cc := by
  cases h <;> rfl

theorem truthR_cf {fl x v st} (h : TruthRAt x fl v st) : CallFree [st] := by
  cases h <;> rfl

theorem fltConvR_cf {v t n st} (h : FltConvR v t n st) : CallFree [st] := by
  cases h <;> rfl

theorem ptrAddR_cf {p sc v sub n c x n'} (h : PtrAddR p sc v sub n c x n') : CallFree c := by
  cases h <;> rfl

theorem offR_cf {base off n c a n'} (h : OffR base off n c a n') : CallFree c := by
  cases h <;> rfl

theorem setsFrom_cf : ∀ (n : Nat) (es : List AExpr), CallFree (Overflow.setsFrom n es)
  | _, [] => .nil
  | n, ⟨_, _⟩ :: es => CallFree.cons rfl (setsFrom_cf (n + 1) es)

theorem ovfCode_cf (n : Nat) (es : List AExpr) (wk sk rk ep al) : CallFree (Overflow.code n es wk sk rk ep al) :=
  (setsFrom_cf n es).append rfl

/-- `noEffect` of a node, by its own form and its operands'. -/
theorem noEffect_mk {node : ExprNode} {ty c l} :
    noEffect (.mk node ty c l) =
      (Frontend.Slice.ExprNode.noEffect node && !Frontend.Slice.ExprNode.anyKid (fun n => !Frontend.Slice.ExprNode.noEffect n) node) := by
  simp [noEffect, Frontend.Slice.Expr.anyNode]

theorem noEffect_iff {e : Ast.Expr} :
    noEffect e = true ↔ Frontend.Slice.Expr.anyNode (fun n => !Frontend.Slice.ExprNode.noEffect n) e = false := by
  simp [noEffect]

/-- The operands of a node of no effect have none, from `noEffect`'s
unfolding at the node. -/
macro "ne_kid" hn:ident : tactic =>
  `(tactic| (revert $hn:ident
             simp only [noEffect_mk, Frontend.Slice.ExprNode.anyKid, Bool.and_eq_true,
               Bool.not_eq_true', Bool.or_eq_false_iff, Bool.true_and, Bool.not_false]
             intro hn
             simp only [noEffect_iff]
             simp_all))

/-- A node no `noEffect` node. -/
macro "ne_bad" hn:ident : tactic =>
  `(tactic| (revert $hn:ident
             simp [noEffect_mk, Frontend.Slice.ExprNode.noEffect]))

mutual
/-- **The lowered code of an expression of no effect has no call.** -/
theorem lowR_cf {fl : Bool} {X : ECtx} {e n code r n'} : LowRAt X fl e n code r n' → noEffect e = true → CallFree code
  | .intConst _, _ | .sizeofType _, _ | .alignofType _, _ => .nil
  | .load h _ _ _ _, hn => (lowL_cf h (by ne_kid hn)).append rfl
  | .arrayDecay h, hn | .funDecay h, hn => lowL_cf h (by ne_kid hn)
  | .toVoid h, hn | .nullPtr h _, hn | .nullKeep h, hn | .ptrPtr h, hn => lowR_cf h (by ne_kid hn)
  | .ptrToInt h _, hn => (lowR_cf h (by ne_kid hn)).append rfl
  | .intToPtr h, hn => (lowR_cf h (by ne_kid hn)).append rfl
  | .convInt _ h _, hn => (lowR_cf h (by ne_kid hn)).append rfl
  | .convPtr _ h _, hn => lowR_cf h (by ne_kid hn)
  | .unary h _, hn => (lowR_cf h (by ne_kid hn)).append rfl
  | .builtin _ _, hn => by ne_bad hn
  | .vaStart _, hn | .vaEnd _, hn => by ne_bad hn
  | .vaArg _ _ _, hn => by ne_bad hn
  | .unreachable, hn => by ne_bad hn
  | .trap, hn => by ne_bad hn
  | .overflow _ _ _ _ _, hn => by ne_bad hn
  | .memcpyLen _, _ => .nil
  | .memcpy _ _, hn => by ne_bad hn
  | .vaCopy _, hn => by ne_bad hn
  | .logNot h hc, hn => ((lowR_cf h (by ne_kid hn)).append (condR_cf hc)).append rfl
  | .toBool h hc, hn => ((lowR_cf h (by ne_kid hn)).append (condR_cf hc)).append rfl
  | .arith ha hb _ _, hn => ((lowR_cf ha (by ne_kid hn)).append (lowR_cf hb (by ne_kid hn))).append rfl
  | .cmpPtr ha hb, hn => ((lowR_cf ha (by ne_kid hn)).append (lowR_cf hb (by ne_kid hn))).append rfl
  | .cmpInt _ ha hb, hn => ((lowR_cf ha (by ne_kid hn)).append (lowR_cf hb (by ne_kid hn))).append rfl
  | .ptrAdd ha hb hx, hn => ((lowR_cf ha (by ne_kid hn)).append (lowR_cf hb (by ne_kid hn))).append (ptrAddR_cf hx)
  | .ptrDiff ha hb _, hn => ((lowR_cf ha (by ne_kid hn)).append (lowR_cf hb (by ne_kid hn))).append rfl
  | .logAnd ha hc hb ht, hn =>
    ((lowR_cf ha (by ne_kid hn)).append (condR_cf hc)).append
      (.ite _ ((lowR_cf hb (by ne_kid hn)).append (truthR_cf ht)).seqCF rfl)
  | .logOr ha hc hb ht, hn =>
    ((lowR_cf ha (by ne_kid hn)).append (condR_cf hc)).append
      (.ite _ rfl ((lowR_cf hb (by ne_kid hn)).append (truthR_cf ht)).seqCF)
  | .condVoid _ hc hct ha hb, hn =>
    ((lowR_cf hc (by ne_kid hn)).append (condR_cf hct)).append
      (.ite _ (lowR_cf ha (by ne_kid hn)).seqCF (lowR_cf hb (by ne_kid hn)).seqCF)
  | .condVal _ hc hct _ ha hb, hn =>
    ((lowR_cf hc (by ne_kid hn)).append (condR_cf hct)).append
      (.ite _ ((lowR_cf ha (by ne_kid hn)).append (by rfl)).seqCF ((lowR_cf hb (by ne_kid hn)).append (by rfl)).seqCF)
  | .comma ha hb, hn => (lowR_cf ha (by ne_kid hn)).append (lowR_cf hb (by ne_kid hn))
  | .addrOf h, hn => lowL_cf h (by ne_kid hn)
  | .assign _ _ _ _ _, hn => by ne_bad hn
  | .assignAgg _ _ _ _ _, hn => by ne_bad hn
  | .compound _ _ _ _ _ _ _, hn => by ne_bad hn
  | .ptrCompound _ _ _ _, hn => by ne_bad hn
  | .incDec _ _ _ _ _, hn => by ne_bad hn
  | .ptrIncDec _ _, hn => by ne_bad hn
  | .vload h _ _ _ _, hn => (lowL_cf h (by ne_kid hn)).append rfl
  | .vassign _ _ _ _ _ _, hn => by ne_bad hn
  | .vcompound _ _ _ _ _ _ _ _, hn => by ne_bad hn
  | .vptrCompound _ _ _ _ _ _, hn => by ne_bad hn
  | .vincDec _ _ _ _ _ _, hn => by ne_bad hn
  | .vptrIncDec _ _ _ _, hn => by ne_bad hn
  | .aload _ _ _, hn => by ne_bad hn
  | .astore _ _ _ _, hn | .axchg _ _ _, hn => by ne_bad hn
  | .armwOld _ _ _ _ _ _ _ _, hn | .armwNew _ _ _ _ _ _ _ _ _, hn => by ne_bad hn
  | .afence, hn => by ne_bad hn
  | .asfence, hn => by ne_bad hn
  | .bfload _ _, hn => by
    revert hn
    simp [noEffect_mk, Frontend.Slice.ExprNode.noEffect, Frontend.Slice.ExprNode.anyKid, Frontend.Slice.Expr.anyNode]
  | .bfassign _ _ _, hn => by ne_bad hn
  | .bfcompound _ _ _ _ _ _, hn | .bfincDec _ _ _ _, hn => by ne_bad hn
  | .vlaSizeof _, hn => by ne_bad hn
  | .vlaBoundExpr _ _ _ _, hn => by ne_bad hn
  | .vmPtrAdd _ _ _, hn => by ne_bad hn
  | .vmPtrDiff _ _ _ _, hn => by ne_bad hn
  | .vmPtrCompound _ _ _ _ _, hn => by ne_bad hn
  | .vmPtrIncDec _ _ _ _, hn => by ne_bad hn
  | .callVoid _ _ _ _, hn => by ne_bad hn
  | .callVal _ _ _ _, hn => by ne_bad hn
  | .fconst32 _, _ | .fconst64 _, _ => .nil
  | .fltConv _ h _ _ hst, hn => (lowR_cf h (by ne_kid hn)).append (fltConvR_cf hst)
  | .fneg h _, hn => (lowR_cf h (by ne_kid hn)).append rfl
  | .farith ha hb _ _, hn => ((lowR_cf ha (by ne_kid hn)).append (lowR_cf hb (by ne_kid hn))).append rfl
  | .fcmp _ ha hb _, hn => ((lowR_cf ha (by ne_kid hn)).append (lowR_cf hb (by ne_kid hn))).append rfl
  | .fcompound _ _ _ _ _ _ _ _ _ _, hn => by ne_bad hn
  | .fincDec _ _ _ _ _, hn => by ne_bad hn
theorem lowL_cf {fl : Bool} {X : ECtx} {e n code a n'} : LowLAt X fl e n code a n' → noEffect e = true → CallFree code
  | .local _, _ | .global _, _ | .str _ _, _ => .nil
  | .deref h, hn => lowR_cf h (by ne_kid hn)
  | .member h _, hn => (lowL_cf h (by ne_kid hn)).append rfl
theorem calleeR_cf {fl : Bool} {X : ECtx} {e n code c n'} : CalleeRAt X fl e n code c n' → noEffect e = true → CallFree code
  | .direct _ _, _ => .nil
  | .indirect _ h, hn => lowR_cf h hn
theorem lowArgs_cf {fl : Bool} {X : ECtx} {es n code vs n'} : LowArgsAt X fl es n code vs n' →
    (∀ x ∈ es, noEffect x = true) → CallFree code
  | .nil, _ => .nil
  | .cons h hs, hn => (lowR_cf h (hn _ (List.mem_cons_self ..))).append (lowArgs_cf hs fun x hx => hn x (List.mem_cons_of_mem _ hx))
end

/-- **The code of a call returned in memory is call-free**: its callee
and arguments, of no effect, then its `callMem`. -/
theorem memCall_cf {fl : Bool} {X : ECtx} {fn args fty n code p n'} (h : MemCallAt X fl fn args fty n code p n') :
    CallFree code := by
  cases h with
  | mk ha hf hc hs _ _ _ _ => exact ((calleeR_cf hc hf).append (lowArgs_cf hs ha)).append rfl

end VerifiedCC.Proof.Lower
