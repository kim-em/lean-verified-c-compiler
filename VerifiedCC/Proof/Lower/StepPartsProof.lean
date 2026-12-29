/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprIte
import VerifiedCC.Proof.Lower.ExprPtrConv
import VerifiedCC.Proof.Lower.ExprOverflow
import VerifiedCC.Proof.Lower.ExprMemcpy
import VerifiedCC.Proof.Lower.ExprVa
import VerifiedCC.Proof.Lower.ExprInit
import VerifiedCC.Proof.Lower.ExprRet
import VerifiedCC.Proof.Lower.ExprStuck
import VerifiedCC.Proof.Lower.ExprSwitch

/-!
# The parts of the expression-step theorem

`stepPartsAt fl : StepPartsAt fl`, at either flag. The full-expression
step once the expression's code has run (`done_step`) is split by what
is done with the value (`FullRAt`): an expression statement (`done_discard`), a condition
(`done_cond`), `return` (`fullRet_step`), an initialiser (`done_init`), the step of a
`for` (`done_forStep`), the controlling expression of a `switch` (`done_switch`). The other parts are `dec_step`, `ready_step`, `cond_headsAt`,
`ptrConv_headsAt`, `ovf_headsAt`, `copy_headsAt` and the stuck lemmas of `ExprStuck.lean`.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool}
variable {bf : Bool}

/-- **The step of a `for` has run**: the target starts the next
iteration of its `loop` (`skipLoop`); C, after a successful catch-up,
runs the `for` statement again (`forStepV`), or goes wrong. -/
theorem done_forStep {am : Bool} {vo : Bool} {fi : ForInit} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {i S K a' stk' m' e cond st body k a stk m l t' P X n r n' n₀ body' n₁ K₁}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X (.forStep cond st body fi)) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e (.forStep cond st body fi) k a stk m) bf)
    (hns : NoStutter S K) (hmr : MRAt X.E (a'.ctx us) a'.temps m fl e n [] r n')
    (hl : LowSAt fl X (.for cond st body fi) n₀ (.loop body') n₁) (hk : LowKAt fl X k (kflat K₁).1 (kflat K₁).2)
    (hT : (cfg S K).1 = []) (hB : (cfg S K).2 = .loop body' K₁)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr e (.forStep cond st body fi) k a stk m, log) l t' := by
  obtain ⟨rfl, hK⟩ := cfg_nilD hT hns
  rw [hB] at hK
  subst hK
  cases hst with
  | skipLoop =>
    rcases full_forStep (E := E) (stk := stk) (log := log) (done_cuD hS hx hinv hmr) with hp | hb
    · exact .inr ⟨_, _, .inl hp, .inl (.stmt hx.act hx.ctx hx.vars (.run hl hk (by simp [cfg, flatS]) hx.mem)
        (Nat.le_refl _) hx.stk hx.dst)⟩
    · exact .inl hb

/-- **The expression's lowered code has run.** -/
theorem done_step {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {i S K a' stk' m' e c k a stk m l t' P X n r n'}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X c) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e c k a stk m) bf) (_hnc : NotCall S)
    (hns : NoStutter S K) (hmr : MRAt X.E (a'.ctx us) a'.temps m fl e n [] r n')
    (hf : FullRAt fl (a'.ctx us) a'.fn.sig.ret X c k r n' (cfg S K).1 (cfg S K).2)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    StepOutAt fl ps us E i e c k a stk m log S K a' stk' m' l t' := by
  have hf₀ := hf
  generalize hT : (cfg S K).1 = tl at hf
  generalize hB : (cfg S K).2 = B at hf
  cases hf with
  | discard hk => subst hT hB; exact done_discard hS hx hinv hmr hk
  | ite => exact done_cond hS hx hinv hns trivial hmr hf₀ hst
  | whileCond => exact done_cond hS hx hinv hns trivial hmr hf₀ hst
  | doCond => exact done_cond hS hx hinv hns trivial hmr hf₀ hst
  | forCond => exact done_cond hS hx hinv hns trivial hmr hf₀ hst
  | forStep hl hk => exact .inl (done_forStep hS hx hinv hns hmr hl hk hT hB hst)
  | ret => exact .inl (fullRet_step hS hx hinv hns hmr hf₀ hst)
  | init hb hst' hal ho his hk hsl hav => exact done_init hS hx hinv _hnc hns hmr hb hst' hal ho his hk hsl hav rfl hT hB hst
  | switchCond => exact .inl (done_switch hS hx hinv hns hmr hf₀ hst)

/-- **The parts of the expression-step theorem.** -/
theorem stepPartsAt (fl : Bool) : StepPartsAt fl bf where
  done := fun hS => fun hx hinv hnc hns hmr hf hst => done_step hS hx hinv hnc hns hmr hf hst
  dec := fun _ => fun hx hinv _ hns he ht hd hst => by
    subst he; exact .inl (dec_step hx hns ht hd hst)
  ready := fun _ => fun hx hinv _ hns he hr hc hcond hf hst => by
    subst he; exact .inl (ready_step hx hns hr hc hcond hf hst)
  cond := cond_headsAt
  ptrConv := ptrConv_headsAt
  ovf := ovf_headsAt
  copy := copy_headsAt
  va := va_headsAt
  loadStuck := step_load_stuck
  entryStuck := step_loadEntry_stuck
  unaryStuck := by
    intro L a G ρ m op ak e ty k w s v n₁ hn hka hk h
    cases op <;> exact step_unary_stuck hn hka hk h
  cmpIntStuck := step_cmpInt_stuck
  cmpPtrStuck := step_cmpPtr_stuck
  intToPtrStuck := step_intToPtr_stuck
  assignStuck := step_assign_stuck

end VerifiedCC.Proof.Lower
