/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimStmtCtl

/-!
# Step lemmas: statements that start a full expression

A statement that starts a full expression (`C.Step.exprS`, `iteS`,
`retSome`, `initStore`, `whileS`) moves C to the expression state, which
matches the target's code (`Start`, `ExprFacts.start`). The target's
step from there is the expression match's (`ExprFacts.step`, or, at a
call instruction, `CallH`), whose hand-offs back to the statements
(`Handoff`) reach C states of smaller measure (`CMeas`), where the
statement step lemmas apply again (`StmtIH`): `expr_dispatch`,
`start_stay`. A `while` starts its condition with the target's `loop`
step (`while_step`); `return;` returns with it (`retNone_step`).

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {ps : List Program} {us : List Lc.Unit} {E : C.EnvSpec}

/-- The step lemma of a call instruction ready in C (`StmtFacts.call`). -/
def CallH (EM : EMatch) (ps : List Program) (us : List Lc.Unit) (E : C.EnvSpec) : Prop :=
  ∀ {log i dst f sig args K a' stk' m' e c k a stk m l t'},
    MS EM ps us i (.stmt (.instr (.call dst f sig args)) K a' stk' m') (.expr e c k a stk m) →
    Inv ps (.expr e c k a stk m) → CallReady EM ps us E log dst f sig args K a' m' e c k a stk m →
    Lc.Step us E log (.stmt (.instr (.call dst f sig args)) K a' stk' m') l t' →
    Reach EM ps us E i (.expr e c k a stk m, log) l t'

/-- **The target's step from a state matched to a C expression**: the
expression match's, then the statements' after a hand-off. -/
theorem expr_dispatch (F : ExprFacts) (hS : Setting ps us) (hcall : CallH (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIH (F.EM ps us) ps us E n) {log i S K a' stk' m' e c k a stk m l t'}
    (hms : MS (F.EM ps us) ps us i (.stmt S K a' stk' m') (.expr e c k a stk m)) (hinv : Inv ps (.expr e c k a stk m))
    (hlt : CMeas (.expr e c k a stk m) < n) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    Reach (F.EM ps us) ps us E i (.expr e c k a stk m, log) l t' := by
  rcases notCall_or (S := S) with hn | ⟨dst, f, sig, args, rfl⟩
  · rcases F.step hS hms hinv hn h with hr | ⟨s₂, hs₂, hms₂, ⟨s, k₂, a₂, stk₂, m₂, he⟩, hlt₂⟩
    · exact hr
    · obtain ⟨c₂, l₂⟩ := s₂
      dsimp only at he hms₂ hlt₂; subst he
      have hl₂ : l₂ = log := by simpa using star_log hs₂
      subst hl₂
      exact Reach.prepend hs₂ (IH (by omega) hms₂ (Inv.star hS.units hS.objs hs₂ hinv) h)
  · rcases F.call hS hms hinv with hr | ⟨s₂, hs₂, hms₂, ⟨s, k₂, a₂, stk₂, m₂, he⟩, hlt₂⟩
    · exact hcall hms hinv hr h
    · obtain ⟨c₂, l₂⟩ := s₂
      dsimp only at he hms₂ hlt₂; subst he
      have hl₂ : l₂ = log := by simpa using star_log hs₂
      subst hl₂
      exact Reach.prepend hs₂ (IH (by omega) hms₂ (Inv.star hS.units hS.objs hs₂ hinv) h)

/-- **C starts a full expression, the target stays**: C's silent step to
the expression state, which matches the target's code; then the target's
step from there. -/
theorem start_stay (F : ExprFacts) (hS : Setting ps us) (hcall : CallH (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIH (F.EM ps us) ps us E n) {log i S K a' stk' m' s₀ e c k a stk m l t' P X}
    (hst : C.Step (srcL ps) E log s₀ none (.expr (.src e) c k a stk m)) (hA : ActR ps us P a a')
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body) (hs : Start (a'.ctx us) X e c k (cfg S K).1 (cfg S K).2)
    (hm : MemEq m m') (hi : meas S K ≤ i) (hstk : StkR (F.EM ps us) ps us stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.expr (.src e) c k a stk m) < n) (hinv : Inv ps s₀)
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') : Reach (F.EM ps us) ps us E i (s₀, log) l t' := by
  have hinv' := Inv.cstep hS.units hS.objs hst hinv
  have hms : MS (F.EM ps us) ps us i (.stmt S K a' stk' m') (.expr (.src e) c k a stk m) :=
    .expr hA hX hV (F.start hS hA hX hinv' hs hm) hi hstk hd
  exact Reach.prepend (cstar1 hst) (expr_dispatch F hS hcall IH hms hinv' hlt h)

theorem cfg_eq_parts {S K} {L : List St} {B : Lc.Cont} (h : cfg S K = (L, B)) : (cfg S K).1 = L ∧ (cfg S K).2 = B := by
  rw [h]; exact ⟨rfl, rfl⟩

/-- **An expression statement.** -/
theorem expr_run (F : ExprFacts) (hS : Setting ps us) (hcall : CallH (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIH (F.EM ps us) ps us E n) {log i S K a' stk' m' ex k a stk m l t' P X n₀ code r n₁ L B}
    (hA : ActR ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body)
    (hl : LowR X.E ex n₀ code r n₁) (hk : LowK X k L B) (hc : cfg S K = (flatS (seqList code) ++ L, B))
    (hm : MemEq m m') (hi : meas S K ≤ i) (hstk : StkR (F.EM ps us) ps us stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.stmt (.expr ex) k a stk m) ≤ n) (hinv : Inv ps (.stmt (.expr ex) k a stk m))
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    Reach (F.EM ps us) ps us E i (.stmt (.expr ex) k a stk m, log) l t' := by
  rw [(lowR_atoms hl).seqList] at hc
  obtain ⟨h1, h2⟩ := cfg_eq_parts hc
  refine start_stay F hS hcall IH .exprS hA hX hV (by rw [h1, h2]; exact .discard hl hk) hm hi hstk hd ?_ hinv h
  have : 0 < sizeOf ex := by cases ex; simp; omega
  simp only [CMeas, cMeas] at hlt ⊢; simp at hlt; omega

/-- **The condition of `if`.** -/
theorem ite_run (F : ExprFacts) (hS : Setting ps us) (hcall : CallH (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIH (F.EM ps us) ps us E n) {log i S K a' stk' m' cnd t e k a stk m l t' P X n₀ sc cv n₁ st n₂ se n₃ L B}
    (hA : ActR ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body)
    (hcs : CondS X cnd n₀ sc cv n₁) (ht : LowS X t n₁ st n₂) (he : LowS X e n₂ se n₃) (hk : LowK X k L B)
    (hc : cfg S K = (flatS (.seq sc (.ite cv.2.2 st se)) ++ L, B))
    (hm : MemEq m m') (hi : meas S K ≤ i) (hstk : StkR (F.EM ps us) ps us stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.stmt (.ite cnd t e) k a stk m) ≤ n) (hinv : Inv ps (.stmt (.ite cnd t e) k a stk m))
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    Reach (F.EM ps us) ps us E i (.stmt (.ite cnd t e) k a stk m, log) l t' := by
  obtain ⟨h1, h2⟩ := cfg_eq_parts hc
  refine start_stay F hS hcall IH .iteS hA hX hV (by rw [h1, h2]; simpa [flatS] using Start.ite hcs ht he hk) hm hi hstk
    hd ?_ hinv h
  have : 0 < sizeOf cnd := by cases cnd; simp; omega
  simp only [CMeas, cMeas] at hlt ⊢; simp at hlt; omega

/-- **The value of `return`.** -/
theorem retSome_run (F : ExprFacts) (hS : Setting ps us) (hcall : CallH (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIH (F.EM ps us) ps us E n) {log i S K a' stk' m' ex k a stk m l t' P X n₀ code r n₁ L B}
    (hA : ActR ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body)
    (hl : LowR X.E ex n₀ code r n₁) (hk : LowK X k L B) (hc : cfg S K = (flatS (.seq (seqList code) (.ret r)) ++ L, B))
    (hm : MemEq m m') (hi : meas S K ≤ i) (hstk : StkR (F.EM ps us) ps us stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.stmt (.ret (some ex)) k a stk m) ≤ n) (hinv : Inv ps (.stmt (.ret (some ex)) k a stk m))
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    Reach (F.EM ps us) ps us E i (.stmt (.ret (some ex)) k a stk m, log) l t' := by
  rw [flatS, (lowR_atoms hl).seqList] at hc
  obtain ⟨h1, h2⟩ := cfg_eq_parts hc
  refine start_stay F hS hcall IH .retSome hA hX hV (by rw [h1, h2]; simpa [flatS] using Start.ret (G := a'.ctx us) hl hk)
    hm hi hstk hd ?_ hinv h
  simp only [CMeas, cMeas] at hlt ⊢; simp at hlt; omega

/-- **`return;`**: both return no value. -/
theorem retNone_run {EM : EMatch} {log i S K a' stk' m' k a stk m l t' P X L B}
    (hA : ActR ps us P a a') (hk : LowK X k L B) (hc : cfg S K = (.ret none :: L, B))
    (hm : MemEq m m') (hstk : StkR EM ps us stk stk') (hd : DstChain a'.fn.sig.ret stk') (hn : ¬ Stutter S K)
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    Reach EM ps us E i (.stmt (.ret none) k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  cases h
  have hsc : k.scopes = K.scopes := by rw [lowK_scopes hk, scopes_kflat K, hK]
  exact reach_step .retNone (.ret (i := 0) hA hsc (retVal_void _) hstk hd hm)

/-- **`while`**: the target enters its `loop`, C starts the condition. -/
theorem while_run (F : ExprFacts) (hS : Setting ps us) {log i S K a' stk' m' cnd body k a stk m l t' P X n₀ test n₁ b n₂ L B}
    (hA : ActR ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body)
    (ht : TestS X cnd n₀ test n₁) (hb : LowS X.loopBody body n₁ b n₂) (hk : LowK X k L B)
    (hc : cfg S K = (.loop (.seq test (.block b)) :: L, B))
    (hm : MemEq m m') (hstk : StkR (F.EM ps us) ps us stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hinv : Inv ps (.stmt (.while cnd body) k a stk m)) (hn : ¬ Stutter S K)
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    Reach (F.EM ps us) ps us E i (.stmt (.while cnd body) k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  cases h
  have hst : C.Step (srcL ps) E log (.stmt (.while cnd body) k a stk m) none (.expr (.src cnd) (.whileCond cnd body) k a stk m) :=
    .whileS
  have hk' : LowK X k (kflat K).1 (kflat K).2 := by rw [hK]; exact hk
  have hs : Start (a'.ctx us) X.loopBody cnd (.whileCond cnd body) k
      (cfg (.seq test (.block b)) (.loop (.seq test (.block b)) K)).1
      (cfg (.seq test (.block b)) (.loop (.seq test (.block b)) K)).2 := by
    simpa [cfg, flatS, kflat] using Start.whileCond (G := a'.ctx us) ht hb hk'
  exact reach_step hst (.expr (i := meas (.seq test (.block b)) (.loop (.seq test (.block b)) K)) (X := X.loopBody) hA hX hV
    (F.start hS hA hX (Inv.cstep hS.units hS.objs hst hinv) hs hm) (Nat.le_refl _) hstk hd)

end VerifiedCC.Proof.Lower
