/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.SimStmtCtl
import VerifiedCC.Proof.Lower.RetTy

/-!
# Step lemmas: statements that start a full expression

A statement that starts a full expression (`C.Step.exprS`, `iteS`,
`retSome`, `initStore`, `whileS`, `switchS`) moves C to the expression state, which
matches the target's code (`Start`, `ExprFacts.start`). The target's
step from there is the expression match's (`ExprFacts.step`, or, at a
call instruction, `CallH`), whose hand-offs back to the statements
(`Handoff`) reach C states of smaller measure (`CMeas`), where the
statement step lemmas apply again (`StmtIH`): `expr_dispatch`,
`start_stay`. A `while` starts its condition with the target's `loop`
step (`while_step`); `return;` returns with it (`retNone_step`). The
other loops (`doWhile_run`, `forTest_run`, `forNone_run`, `enter_run`,
`null_ahead`), `break` and `continue` (`brk_run`, `cont_run`) and the
`case` and `default` labels (`case_run`, `dflt_run`) are here too.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {fl : Bool}
variable {bf : Bool}

/-- The step lemma of a call instruction ready in C (the calls of `stmtAt_reach`). -/
def CallHAt (F : Progress.Flags) (bf : Bool) (EM : EMatch) (ps : List Program) [Profiles ps] (us : List Lc.Unit) (E : C.EnvSpec) : Prop :=
  ∀ {log i dst f sig args K a' stk' m' e c k a stk m l t'},
    MSAt EM ps us F.fl i (.stmt (.instr (.call dst f sig args)) K a' stk' m') (.expr e c k a stk m) →
    InvAt F ps (.expr e c k a stk m) bf → CallReadyAt ((srcL ps).enums a.unit) F.fl EM ps us E log dst f sig args K a' m' e c k a stk m →
    Lc.Step us E log (.stmt (.instr (.call dst f sig args)) K a' stk' m') l t' →
    ReachAt F.fl EM ps us E i (.expr e c k a stk m, log) l t'

/-- `CallHAt` without the floats slice. -/
abbrev CallH := CallHAt ⟨false, false, false, false, false⟩ false

/-- **The target's step from a state matched to a C expression**: the
expression match's, then the statements' after a hand-off. -/
theorem expr_dispatch {am : Bool} {vo : Bool} (F : ExprFactsAt fl am bf) (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) (hcall : CallHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E n) {log i S K a' stk' m' e c k a stk m l t'}
    (hms : MSAt (F.EM ps us) ps us fl i (.stmt S K a' stk' m') (.expr e c k a stk m)) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf)
    (hbs : bf = true → BfSafeFrom (srcL ps) E (.expr e c k a stk m, log)) (hlt : CMeas (.expr e c k a stk m) < n) (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (F.EM ps us) ps us E i (.expr e c k a stk m, log) l t' := by
  rcases notCall_or (S := S) with hn | ⟨dst, f, sig, args, rfl⟩
  · rcases F.step hS hms hinv (fun hb => (hbs hb).here) hn hlr h with hr | ⟨s₂, hs₂, hms₂, ⟨s, k₂, a₂, stk₂, m₂, he⟩, hlt₂⟩
    · exact hr
    · obtain ⟨c₂, l₂⟩ := s₂
      dsimp only at he hms₂ hlt₂; subst he
      have hl₂ : l₂ = log := by simpa using star_log hs₂
      subst hl₂
      exact Reach.prepend hs₂ (IH (by omega) hms₂ (InvAt.star hS.units hS.objs (SettingAt.novol hS) hs₂ hinv)
        (fun hb => (hbs hb).star hs₂) hlr h)
  · rcases F.call hS hms hinv with hr | ⟨s₂, hs₂, hms₂, ⟨s, k₂, a₂, stk₂, m₂, he⟩, hlt₂⟩
    · exact hcall hms hinv hr h
    · obtain ⟨c₂, l₂⟩ := s₂
      dsimp only at he hms₂ hlt₂; subst he
      have hl₂ : l₂ = log := by simpa using star_log hs₂
      subst hl₂
      exact Reach.prepend hs₂ (IH (by omega) hms₂ (InvAt.star hS.units hS.objs (SettingAt.novol hS) hs₂ hinv)
        (fun hb => (hbs hb).star hs₂) hlr h)

/-- **C starts a full expression, the target stays**: C's silent step to
the expression state, which matches the target's code; then the target's
step from there. -/
theorem start_stay {am : Bool} {vo : Bool} (F : ExprFactsAt fl am bf) (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) (hcall : CallHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E n) {log i S K a' stk' m' s₀ e c k a stk m l t' P X}
    (hst : C.Step (srcL ps) E log s₀ none (.expr (.src e) c k a stk m)) (hA : ActRAt fl ps us P a a')
    (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body) (hs : StartAt fl (a'.ctx us) X e c k (cfg S K).1 (cfg S K).2)
    (hm : MemEq m m') (hi : meas S K ≤ i) (hstk : StkRAt (F.EM ps us) ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.expr (.src e) c k a stk m) < n) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps s₀ bf) (hbs : bf = true → BfSafeFrom (srcL ps) E (s₀, log))
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t')
    (hrn : c = .ret → a.resDest = none := by nofun) : ReachAt fl (F.EM ps us) ps us E i (s₀, log) l t' := by
  have hinv' := InvAt.cstep hS.units hS.objs (SettingAt.novol hS) hst hinv
  have hms : MSAt (F.EM ps us) ps us fl i (.stmt S K a' stk' m') (.expr (.src e) c k a stk m) :=
    .expr hA hX hV (F.start hS hA hX hinv' hs hm) hi hstk hd hrn
  exact Reach.prepend (cstar1 hst) (expr_dispatch F hS hcall IH hms hinv' (fun hb => (hbs hb).star (cstar1 hst)) hlt hlr h)

theorem cfg_eq_parts {S K} {L : List St} {B : Lc.Cont} (h : cfg S K = (L, B)) : (cfg S K).1 = L ∧ (cfg S K).2 = B := by
  rw [h]; exact ⟨rfl, rfl⟩

/-- **An expression statement.** -/
theorem expr_run {am : Bool} {vo : Bool} (F : ExprFactsAt fl am bf) (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) (hcall : CallHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E n) {log i S K a' stk' m' ex k a stk m l t' P X n₀ code r n₁ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body)
    (hl : LowRAt X.E fl ex n₀ code r n₁) (hk : LowKAt fl X k L B) (hc : cfg S K = (flatS (seqList code) ++ L, B))
    (hm : MemEq m m') (hi : meas S K ≤ i) (hstk : StkRAt (F.EM ps us) ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.stmt (.expr ex) k a stk m) ≤ n) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt (.expr ex) k a stk m) bf) (hbs : bf = true → BfSafeFrom (srcL ps) E ((.stmt (.expr ex) k a stk m), log))
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (F.EM ps us) ps us E i (.stmt (.expr ex) k a stk m, log) l t' := by
  rw [(lowR_atoms hl).seqList] at hc
  obtain ⟨h1, h2⟩ := cfg_eq_parts hc
  refine start_stay F hS hcall IH .exprS hA hX hV (by rw [h1, h2]; exact .discard hl hk) hm hi hstk hd ?_ hinv hbs hlr h
  have : 0 < sizeOf ex := by cases ex; simp; omega
  simp only [CMeas, cMeas] at hlt ⊢; simp at hlt; omega

/-- **The condition of `if`.** -/
theorem ite_run {am : Bool} {vo : Bool} (F : ExprFactsAt fl am bf) (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) (hcall : CallHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E n) {log i S K a' stk' m' cnd t e k a stk m l t' P X n₀ sc cv n₁ st n₂ se n₃ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body)
    (hcs : CondSAt fl X cnd n₀ sc cv n₁) (ht : LowSAt fl X t n₁ st n₂) (he : LowSAt fl X e n₂ se n₃) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (flatS (.seq sc (.ite cv.2.2 st se)) ++ L, B))
    (hm : MemEq m m') (hi : meas S K ≤ i) (hstk : StkRAt (F.EM ps us) ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.stmt (.ite cnd t e) k a stk m) ≤ n) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt (.ite cnd t e) k a stk m) bf) (hbs : bf = true → BfSafeFrom (srcL ps) E ((.stmt (.ite cnd t e) k a stk m), log))
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (F.EM ps us) ps us E i (.stmt (.ite cnd t e) k a stk m, log) l t' := by
  obtain ⟨h1, h2⟩ := cfg_eq_parts hc
  refine start_stay F hS hcall IH .iteS hA hX hV (by rw [h1, h2]; simpa [flatS] using StartAt.ite hcs ht he hk) hm hi hstk
    hd ?_ hinv hbs hlr h
  have : 0 < sizeOf cnd := by cases cnd; simp; omega
  simp only [CMeas, cMeas] at hlt ⊢; simp at hlt; omega

/-- A `return e;` whose value is no structure or union is of an
activation with no result object: its function's result type is no
structure or union either (`ret_notComp_of_val`), so not returned in
memory (`ActOK.resDest`). -/
theorem InvAt.retNone_of_val {am mem : Bool} {vo : Bool} {ex k a stk m} (hinv : InvAt ⟨fl, vo, false, am, mem⟩ ps (.stmt (.ret (some ex)) k a stk m) bf)
    (hnc : ∀ k, ex.ty.ty ≠ .composite k) : a.resDest = none := by
  obtain ⟨⟨_, _, ht, -⟩, -⟩ := hinv.typed
  have hr := C.retInMem_of_notComp (T := (srcL ps).target) (cs := (srcL ps).comps a.unit) (es := (srcL ps).enums a.unit) (ret_notComp_of_val ht hnc)
  have h := hinv.sinv.2.1.resDest
  rw [hr] at h
  cases hd : a.resDest with
  | none => rfl
  | some p => rw [hd] at h; cases h

/-- **The value of `return`.** -/
theorem retSome_run {am : Bool} {vo : Bool} (F : ExprFactsAt fl am bf) (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) (hcall : CallHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E n) {log i S K a' stk' m' ex k a stk m l t' P X n₀ code r n₁ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body)
    (hnc : ∀ k, ex.ty.ty ≠ .composite k)
    (hl : LowRAt X.E fl ex n₀ code r n₁) (hk : LowKAt fl X k L B) (hc : cfg S K = (flatS (.seq (seqList code) (.ret r)) ++ L, B))
    (hm : MemEq m m') (hi : meas S K ≤ i) (hstk : StkRAt (F.EM ps us) ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.stmt (.ret (some ex)) k a stk m) ≤ n) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt (.ret (some ex)) k a stk m) bf) (hbs : bf = true → BfSafeFrom (srcL ps) E ((.stmt (.ret (some ex)) k a stk m), log))
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (F.EM ps us) ps us E i (.stmt (.ret (some ex)) k a stk m, log) l t' := by
  rw [flatS, (lowR_atoms hl).seqList] at hc
  obtain ⟨h1, h2⟩ := cfg_eq_parts hc
  refine start_stay F hS hcall IH .retSome hA hX hV (by rw [h1, h2]; simpa [flatS] using StartAt.ret (G := a'.ctx us) hnc hl hk)
    hm hi hstk hd ?_ hinv hbs hlr h (fun _ => InvAt.retNone_of_val hinv hnc)
  simp only [CMeas, cMeas] at hlt ⊢; simp at hlt; omega

/-- **`switch`**: C starts the controlling expression, whose lowered
code is followed by the lowered `switch`. -/
theorem switch_run {am : Bool} {vo : Bool} (F : ExprFactsAt fl am bf) (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) (hcall : CallHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E n) {log i S K a' stk' m' ex body k a stk m l t' P X n₀ sc v n₁ b n₂ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body)
    (hv : SwVAt fl X ex n₀ sc v n₁) (hb : LowSAt fl X.switchBody body n₁ b n₂) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (flatS (.seq sc (.switch v.2.2 b)) ++ L, B))
    (hm : MemEq m m') (hi : meas S K ≤ i) (hstk : StkRAt (F.EM ps us) ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.stmt (.switch ex body) k a stk m) ≤ n) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt (.switch ex body) k a stk m) bf) (hbs : bf = true → BfSafeFrom (srcL ps) E ((.stmt (.switch ex body) k a stk m), log))
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (F.EM ps us) ps us E i (.stmt (.switch ex body) k a stk m, log) l t' := by
  cases hv with
  | mk hl =>
  rw [flatS, (lowR_atoms hl).seqList] at hc
  obtain ⟨h1, h2⟩ := cfg_eq_parts hc
  refine start_stay F hS hcall IH .switchS hA hX hV
    (by rw [h1, h2]; simpa [flatS] using StartAt.switchCond (G := a'.ctx us) hl hb hk) hm hi hstk hd ?_ hinv hbs hlr h
  simp only [CMeas, cMeas] at hlt ⊢; simp at hlt; omega

/-- **A `case` label**: both go on with the labelled statement. -/
theorem case_run {EM : EMatch} {log i S K a' stk' m' lo hi t k a stk m l t' P X n₀ b n₁ lb L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body) (ht : LowSAt fl X t n₀ b n₁) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (.case lb lo hi b :: L, B)) (hm : MemEq m m') (hstk : StkRAt EM ps us fl stk stk')
    (hd : DstChain a'.fn.sig.ret stk') (hn : ¬ Stutter S K) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt (.case lo hi t) k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  cases h
  exact reach_step .caseS (.stmt (i := meas b K) hA hX hV (.run ht hk (by rw [cfg, hK]) hm) (Nat.le_refl _) hstk hd)

/-- **A `default` label**: both go on with the labelled statement. -/
theorem dflt_run {EM : EMatch} {log i S K a' stk' m' t k a stk m l t' P X n₀ b n₁ lb L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body) (ht : LowSAt fl X t n₀ b n₁) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (.dflt lb b :: L, B)) (hm : MemEq m m') (hstk : StkRAt EM ps us fl stk stk')
    (hd : DstChain a'.fn.sig.ret stk') (hn : ¬ Stutter S K) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt (.default t) k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  cases h
  exact reach_step .defaultS (.stmt (i := meas b K) hA hX hV (.run ht hk (by rw [cfg, hK]) hm) (Nat.le_refl _) hstk hd)

/-- **`return;`**: both return no value. -/
theorem retNone_run {EM : EMatch} {log i S K a' stk' m' k a stk m l t' P X L B}
    (hA : ActRAt fl ps us P a a') (hk : LowKAt fl X k L B) (hc : cfg S K = (.ret none :: L, B))
    (hm : MemEq m m') (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk') (hn : ¬ Stutter S K)
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt (.ret none) k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  cases h
  have hsc : k.scopes = K.scopes := by rw [lowK_scopes hk, scopes_kflat K, hK]
  exact reach_step .retNone (.ret (i := 0) hA hsc (retVal_void _) hstk hd hm (.inr rfl))

/-- **`while`**: the target enters its `loop`, C starts the condition. -/
theorem while_run {am : Bool} {vo : Bool} (F : ExprFactsAt fl am bf) (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {log i S K a' stk' m' cnd body k a stk m l t' P X n₀ test n₁ b n₂ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body)
    (ht : TestSAt fl X cnd n₀ test n₁) (hb : LowSAt fl X.loopBody body n₁ b n₂) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (.loop (.seq test (.block b)) :: L, B))
    (hm : MemEq m m') (hstk : StkRAt (F.EM ps us) ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt (.while cnd body) k a stk m) bf) (hn : ¬ Stutter S K)
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (F.EM ps us) ps us E i (.stmt (.while cnd body) k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  cases h
  have hst : C.Step (srcL ps) E log (.stmt (.while cnd body) k a stk m) none (.expr (.src cnd) (.whileCond cnd body) k a stk m) :=
    .whileS
  have hk' : LowKAt fl X k (kflat K).1 (kflat K).2 := by rw [hK]; exact hk
  have hs : StartAt fl (a'.ctx us) X.loopBody cnd (.whileCond cnd body) k
      (cfg (.seq test (.block b)) (.loop (.seq test (.block b)) K)).1
      (cfg (.seq test (.block b)) (.loop (.seq test (.block b)) K)).2 := by
    simpa [cfg, flatS, kflat] using StartAt.whileCond (G := a'.ctx us) ht hb hk'
  exact reach_step hst (.expr (i := meas (.seq test (.block b)) (.loop (.seq test (.block b)) K)) (X := X.loopBody) hA hX hV
    (F.start hS hA hX (InvAt.cstep hS.units hS.objs (SettingAt.novol hS) hst hinv) hs hm) (Nat.le_refl _) hstk hd nofun)

/-- **`do … while`**: the target enters its `loop`, C starts the body;
the target is then about to enter the `block` around it (`StRAt.enter`). -/
theorem doWhile_run {EM : EMatch} {log i S K a' stk' m' body cnd k a stk m l t' P X n₀ b n₁ test n₂ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body)
    (hb : LowSAt fl X.loopBody body n₀ b n₁) (ht : TestSAt fl X cnd n₁ test n₂) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (.loop (.seq (.block b) test) :: L, B))
    (hm : MemEq m m') (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk') (hn : ¬ Stutter S K)
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt (.doWhile body cnd) k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  cases h
  have hk' : LowKAt fl X k (kflat K).1 (kflat K).2 := by rw [hK]; exact hk
  exact reach_step .doS (.stmt (X := X.loopBody) (i := meas (.seq (.block b) test) (.loop (.seq (.block b) test) K))
    hA hX hV (.enter hb (.loopDo hk' hb ht (K₀ := .seq test (.loop (.seq (.block b) test) K)) (by simp [kflat]))
      (by simp [cfg, flatS, kflat]) hm) (Nat.le_refl _) hstk hd)

/-- **`for` with a condition**: the target enters its `loop`, C starts
the condition. -/
theorem forTest_run {am : Bool} {vo : Bool} {fi : ForInit} (F : ExprFactsAt fl am bf) (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf)
    {log i S K a' stk' m' cnd step body k a stk m l t' P X n₀ test n₁ b n₂ st n₃ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body)
    (ht : TestSAt fl X cnd n₀ test n₁) (hb : LowSAt fl X.loopBody body n₁ b n₂) (hst : LowStepAt fl X step n₂ st n₃)
    (hk : LowKAt fl X k L B) (hc : cfg S K = (.loop (.seq test (.seq (.block b) st)) :: L, B))
    (hm : MemEq m m') (hstk : StkRAt (F.EM ps us) ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt (.for (some cnd) step body fi) k a stk m) bf) (hn : ¬ Stutter S K)
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (F.EM ps us) ps us E i (.stmt (.for (some cnd) step body fi) k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  cases h
  have hc₀ : C.Step (srcL ps) E log (.stmt (.for (some cnd) step body fi) k a stk m) none
      (.expr (.src cnd) (.forCond (some cnd) step body fi) k a stk m) := .forS
  have hk' : LowKAt fl X k (kflat K).1 (kflat K).2 := by rw [hK]; exact hk
  have hs : StartAt fl (a'.ctx us) X.loopBody cnd (.forCond (some cnd) step body fi) k
      (cfg (.seq test (.seq (.block b) st)) (.loop (.seq test (.seq (.block b) st)) K)).1
      (cfg (.seq test (.seq (.block b) st)) (.loop (.seq test (.seq (.block b) st)) K)).2 := by
    simpa [cfg, flatS, kflat] using StartAt.forCond (G := a'.ctx us) ht hb hst hk'
  exact reach_step hc₀ (.expr (i := meas (.seq test (.seq (.block b) st)) (.loop (.seq test (.seq (.block b) st)) K))
    (X := X.loopBody) hA hX hV (F.start hS hA hX (InvAt.cstep hS.units hS.objs (SettingAt.novol hS) hc₀ hinv) hs hm) (Nat.le_refl _) hstk hd nofun)

/-- **`for` without a condition**: the target enters its `loop`, C
starts the body; the target is then about to enter the `block` around it
(`StRAt.enter`). -/
theorem forNone_run {fi : ForInit} {EM : EMatch} {log i S K a' stk' m' step body k a stk m l t' P X n₀ b n₂ st n₃ L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body)
    (hb : LowSAt fl X.loopBody body n₀ b n₂) (hst : LowStepAt fl X step n₂ st n₃) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (.loop (.seq .skip (.seq (.block b) st)) :: L, B))
    (hm : MemEq m m') (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk') (hn : ¬ Stutter S K)
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt (.for none step body fi) k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  cases h
  have hk' : LowKAt fl X k (kflat K).1 (kflat K).2 := by rw [hK]; exact hk
  exact reach_step .forNone (.stmt (X := X.loopBody)
    (i := meas (.seq .skip (.seq (.block b) st)) (.loop (.seq .skip (.seq (.block b) st)) K))
    hA hX hV (.enter hb (.loopForNone hk' hb hst (K₀ := .seq st (.loop (.seq .skip (.seq (.block b) st)) K))
      (by simp [kflat])) (by simp [cfg, flatS, kflat]) hm) (Nat.le_refl _) hstk hd)

/-- **Entering the body of a `do` or of a `for` without a condition**:
the target enters the `block` around it, C has already started it. -/
theorem enter_run {EM : EMatch} {log i S K a' stk' m' s k a stk m l t' P X n₀ S₀ n₁ K₀}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body) (hs : LowSAt fl X s n₀ S₀ n₁) (hk : LowKAt fl X k [] (.block K₀))
    (hc : cfg S K = (.block S₀ :: (kflat K₀).1, (kflat K₀).2)) (hm : MemEq m m') (hi : meas S K ≤ i)
    (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk') (hn : ¬ Stutter S K)
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt s k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  cases h
  exact reach_stay (.stmt hA hX hV (.run hs (hk.block_congr (by rw [hK])) (by simp [cfg, kflat]) hm) (Nat.le_refl _)
    hstk hd) (by have := meas_block S₀ K; omega)

/-- **`break`**: both leave the same blocks, to the end of the loop. -/
theorem brk_run {EM : EMatch} {log i S K a' stk' m' k a stk m l t' P X d L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body) (hb : X.brk = some d) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (.exit d :: L, B)) (hm : MemEq m m')
    (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk') (hn : ¬ Stutter S K)
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt .break k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  have hk' : LowKAt fl X k (kflat K).1 (kflat K).2 := by rw [hK]; exact hk
  obtain ⟨bs, k', K', X', h₁, h₂, hk'', hE, hVv⟩ := lowK_break hk' hb
  cases h with
  | exit he =>
  rw [exitOut_kflat, h₂] at he; cases he
  exact reach_step (.breakS h₁) (.stmt (X := X') (i := meas .skip K') hA (hE.trans hX) (hVv.trans hV)
    (.run (LowSAt.null (n := 0)) hk'' (by simp [cfg_skip, flatS]) (hm.freeAll bs).2) (Nat.le_refl _) hstk hd)

/-- **`continue`**: both leave the same blocks, to the end of the loop's
body (`StRAt.ahead`). -/
theorem cont_run {EM : EMatch} {log i S K a' stk' m' k a stk m l t' P X d L B}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body) (hb : X.cont = some d) (hk : LowKAt fl X k L B)
    (hc : cfg S K = (.exit d :: L, B)) (hm : MemEq m m')
    (hstk : StkRAt EM ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk') (hn : ¬ Stutter S K)
    (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl EM ps us E i (.stmt .continue k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := head_of_cfg hn hc
  have hk' : LowKAt fl X k (kflat K).1 (kflat K).2 := by rw [hK]; exact hk
  obtain ⟨bs, k', K', X', h₁, h₂, hk'', hlk, hE, hVv⟩ := lowK_continue hk' hb
  cases h with
  | exit he =>
  rw [exitOut_kflat, h₂] at he; cases he
  exact reach_step (.continueS h₁) (.stmt (X := X') (i := meas .skip K') hA (hE.trans hX) (hVv.trans hV)
    (.ahead hk'' hlk (cfg_skip _) (hm.freeAll bs).2) (Nat.le_refl _) hstk hd)

/-- **The end of a loop's body, once the target has left the `block`
around it** (`StRAt.ahead`): the next iteration of a `while` (the target's
`skipLoop`, C's `nullWhile`) or of a `for` without a step (`nullFor`),
or the condition of a `do` (`nullDo`) or the step of a `for`
(`nullForStep`), which C starts while the target stays. -/
theorem null_ahead {am : Bool} {vo : Bool} (F : ExprFactsAt fl am bf) (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) (hcall : CallHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E) {n : Nat}
    (IH : StmtIHAt ⟨fl, vo, false, am, false⟩ bf (F.EM ps us) ps us E n) {log i S K a' stk' m' k a stk m l t' P X K₀}
    (hA : ActRAt fl ps us P a a') (hX : X.E = (funcCtx Target.x86_64_linux P a.body).E)
    (hV : X.vars = funcVars a.body)
    (hk : LowKAt fl X k [] (.block K₀)) (hlk : LoopK k) (hc : cfg S K = kflat K₀) (hm : MemEq m m') (hi : meas S K ≤ i)
    (hstk : StkRAt (F.EM ps us) ps us fl stk stk') (hd : DstChain a'.fn.sig.ret stk')
    (hlt : CMeas (.stmt .null k a stk m) ≤ n) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.stmt .null k a stk m) bf) (hbs : bf = true → BfSafeFrom (srcL ps) E ((.stmt .null k a stk m), log)) (hn : ¬ Stutter S K)
    (hlr : LcRes (.stmt S K a' stk' m')) (h : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (F.EM ps us) ps us E i (.stmt .null k a stk m, log) l t' := by
  generalize hL : ([] : List St) = L at hk
  generalize hB : Lc.Cont.block K₀ = B at hk
  cases hk with
  | seq | endSwitch | stmtExpr => exact hlk.elim
  | stop | endBlock => cases hB
  | @loopWhile X₀ _ _ _ n₀ test n₁ b n₂ K' _ hk' ht hb hK₀ =>
    cases hB
    rw [hK₀] at hc
    obtain ⟨rfl, rfl⟩ := skip_of_cfg_nil hn hc
    cases h
    exact reach_step .nullWhile (.stmt (X := X₀) (i := meas (.loop (.seq test (.block b))) K') hA hX hV
      (.run (.while ht hb) hk' (by simp [cfg, flatS]) hm) (Nat.le_refl _) hstk hd)
  | loopDo hk' hb ht hK₀ =>
    cases hB
    rw [hK₀] at hc
    obtain ⟨h1, h2⟩ := cfg_eq_parts hc
    refine start_stay F hS hcall IH .nullDo hA hX hV (by rw [h1, h2]; exact StartAt.doCond hb ht hk') hm hi hstk hd
      ?_ hinv hbs hlr h
    simp only [CMeas, cMeas, kMeas] at hlt ⊢; omega
  | @loopForTest X₀ _ _ _ _ _ test _ b _ st _ K' _ _ hk' ht hb hs hK₀ =>
    cases hB
    cases hs with
    | some hl =>
      rw [hK₀, (lowR_atoms hl).seqList] at hc
      obtain ⟨h1, h2⟩ := cfg_eq_parts hc
      refine start_stay F hS hcall IH (X := X₀) .nullForStep hA hX hV
        (by rw [h1, h2]; exact StartAt.forStep hl (.forTest ht hb (.some hl)) hk') hm hi hstk hd ?_ hinv hbs hlr h
      simp only [CMeas, cMeas, kMeas] at hlt ⊢; omega
    | none =>
      rw [hK₀] at hc
      obtain ⟨rfl, rfl⟩ := skip_of_cfg_nil hn (by simpa [flatS] using hc)
      cases h
      exact reach_step .nullFor (.stmt (X := X₀) (i := meas (.loop (.seq test (.seq (.block b) .skip))) K') hA hX hV
        (.run (.forTest ht hb .none) hk' (by simp [cfg, flatS]) hm) (Nat.le_refl _) hstk hd)
  | @loopForNone X₀ _ _ _ _ b _ st _ K' _ _ hk' hb hs hK₀ =>
    cases hB
    cases hs with
    | some hl =>
      rw [hK₀, (lowR_atoms hl).seqList] at hc
      obtain ⟨h1, h2⟩ := cfg_eq_parts hc
      refine start_stay F hS hcall IH (X := X₀) .nullForStep hA hX hV
        (by rw [h1, h2]; exact StartAt.forStep hl (.forNone hb (.some hl)) hk') hm hi hstk hd ?_ hinv hbs hlr h
      simp only [CMeas, cMeas, kMeas] at hlt ⊢; omega
    | none =>
      rw [hK₀] at hc
      obtain ⟨rfl, rfl⟩ := skip_of_cfg_nil hn (by simpa [flatS] using hc)
      cases h
      exact reach_step .nullFor (.stmt (X := X₀) (i := meas (.loop (.seq .skip (.seq (.block b) .skip))) K') hA hX hV
        (.run (.forNone hb .none) hk' (by simp [cfg, flatS]) hm) (Nat.le_refl _) hstk hd)

end VerifiedCC.Proof.Lower
