/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprOwnMore
import VerifiedCC.Proof.Lower.ExprSteps
import VerifiedCC.Proof.Lower.CallSearch
import VerifiedCC.Proof.Lower.StepPartsProof

/-!
# The expression-step theorem from its parts

`exprMatch_step_of (h : StepParts) (hMid : MidStep) (hEnter : MidEnter)`
proves `ExprFacts.step` for `exprMatch`. From a matched expression state
(`MS.expr`) and a target step that is not a call:

* a stuttering target step keeps the match (`exprStep_stutter`);
* the mid-stage of a combined redex (`MidM`) is `hMid` (lane A21);
* `FullM`'s decided loop condition and ready condition are `h.dec` and
  `h.ready`; with the operand's code all run, `h.done`;
* otherwise the operand's code has a first statement. `MR.decomp` finds
  its head: C goes wrong on the way, or reaches the head by
  memory-preserving redex steps. A combined head's load is `hEnter`
  (lane A21: it leads to `MidM`). Every other head has `HeadOK`
  (`own_headOK`): the target's step, in the lowered memory, is one in
  C's (`codeStep_memEq`), so C goes wrong, or reaches an expression that
  matches the code after the step, which the decomposition's context
  (`MCtx`) lifts to the whole operand. The target's index decreases
  (`codeStep_meas`), so C's steps (`RStar.star`) may be none.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open CFrontend CFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep VerifiedCC.Proof.Progress VerifiedCC.Frontend

/-! ### A statement of an operand's code -/

/-- The first statements of a head's own code: an instruction or an
`ite`. -/
def CodeHead : St → Prop
  | .instr _ | .ite .. => True
  | _ => False

section
variable {X : ECtx} {G : Cfg.Ctx} {ρ : Cfg.Temps} {m : C.Mem}

/-- A list of statements starting with an instruction or an `ite`. -/
def HeadOf : List St → Prop
  | s :: _ => CodeHead s
  | [] => False

theorem HeadOf.cons {c : List St} (h : HeadOf c) : ∃ s rest, c = s :: rest ∧ CodeHead s := by
  cases c with
  | nil => exact h.elim
  | cons s rest => exact ⟨s, rest, rfl, h⟩

/-- **A head's own code starts with an instruction or an `ite`.** -/
theorem Own.headOf {k n c r n'} (ho : Own X G ρ m k n c r n') : HeadOf c := by
  cases ho with
  | cond h =>
    cases h with
    | logAnd _ hc | logOr _ hc | condVoid _ _ hc | condVal _ _ hc => cases hc <;> exact trivial
    | _ => exact trivial
  | ptrConv h =>
    cases h with
    | conv _ _ hx => cases hx <;> exact trivial
    | neg => exact trivial
  | logNot _ hc | toBool _ hc => cases hc <;> exact trivial
  | logRight _ _ _ hsb => cases hsb <;> exact trivial
  | _ => exact trivial

/-- A step of a statement of an operand's code, in the lowered memory,
is one in a C memory equal to it but for `extDefs`. -/
theorem codeStep_memEq {s s' : St} {ρ' : Cfg.Temps} {mC mL mL' : C.Mem} (hm : MemEq mC mL)
    (h : CodeStep G ρ mL s ρ' mL' s') : ∃ mC', CodeStep G ρ mC s ρ' mC' s' ∧ MemEq mC' mL' := by
  cases h with
  | instr hi =>
    obtain ⟨h₁, h₂⟩ := hi.memEq hm
    exact ⟨_, .instr h₁, h₂⟩
  | ite he hb => exact ⟨mC, .ite he (by rw [← truth_memEq_lc hm]; exact hb), hm⟩

theorem codeStuck_memEq {s : St} {mC mL : C.Mem} (hm : MemEq mC mL) (h : CodeStuck G ρ mL s) :
    CodeStuck G ρ mC s := by
  cases s with
  | instr i => exact ⟨h.1, instrStuck_memEq hm h.2⟩
  | ite c _ _ => exact fun v hv => by rw [← truth_memEq_lc hm]; exact h v hv
  | _ => exact h.elim

/-- A step of a statement setting temporaries from `lo` keeps those below. -/
theorem codeStep_agree {s s' : St} {ρ' : Cfg.Temps} {m' : C.Mem} {lo hi : Nat} (h : CodeStep G ρ m s ρ' m' s')
    (hw : WritesIn lo hi [s]) : AgreeBelow lo ρ ρ' := by
  cases h with
  | instr hi' => exact instrStep_temps hi' fun x hx => (hw _ (List.mem_singleton_self _) x (by simp [stWrites, hx])).1
  | ite => exact AgreeBelow.refl _

/-- The target's index decreases by a step of a statement. -/
theorem codeStep_meas {s s' : St} {ρ' : Cfg.Temps} {m' : C.Mem} (h : CodeStep G ρ m s ρ' m' s') (K : Lc.Cont) :
    meas s' K < meas s K := by
  cases h with
  | instr => simp [meas, stSize]
  | ite => rename_i b _ _; cases b <;> simp [meas, stSize] <;> omega

end

/-- **The target's step at a statement of an operand's code**: a step
of the statement (`CodeStep`), or none, and the target goes wrong. -/
theorem lcStep_code {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {s K a' stk' mL l t'}
    (hs : CodeHead s) (hnc : NotCall s) (hst : Lc.Step us E log (.stmt s K a' stk' mL) l t') :
    l = none ∧ ((∃ ρ' mL' s', CodeStep (a'.ctx us) a'.temps mL s ρ' mL' s' ∧
        t' = .stmt s' K { a' with temps := ρ' } stk' mL') ∨
      (CodeStuck (a'.ctx us) a'.temps mL s ∧ t' = .wrong)) := by
  cases s with
  | instr i =>
    have hi := hnc i rfl
    cases hst with
    | instr h => exact ⟨rfl, .inl ⟨_, _, _, .instr h, rfl⟩⟩
    | instrUB h₁ h₂ => exact ⟨rfl, .inr ⟨⟨h₁, h₂⟩, rfl⟩⟩
    | call h => cases h <;> simp [Cfg.isCall] at hi
    | callUB h₁ => rw [hi] at h₁; cases h₁
  | ite c s₁ s₂ =>
    cases hst with
    | ite he hb => exact ⟨rfl, .inl ⟨_, _, _, .ite he hb, rfl⟩⟩
    | iteUB h => exact ⟨rfl, .inr ⟨h, rfl⟩⟩
  | _ => exact hs.elim

/-! ### The seam of the combined redexes -/

/-- **A combined redex's load** (lane A21): at a head that is a combined
redex (`CombinedHead`), found by the decomposition of the operand, the
target's step (the head's load) is matched, through the mid-stage
`MidM`, or hands off. -/
def MidEnter : Prop :=
  ∀ {ps us}, Setting ps us → ∀ {E log i S K a' stk' m' e c k a stk m l t' P X n code₀ r n' tail Kx h n₀ c₀ r₀ n₀'
      tail₀},
    ExprAt ps us i S K a' stk' m' a stk m P X → Inv ps (.expr e c k a stk m) → NotCall S → NoStutter S K →
    MR X.E (a'.ctx us) a'.temps m e n code₀ r n' → (cfg S K).1 = code₀ ++ tail →
    FullR (a'.ctx us) a'.fn.sig.ret X c k r n' tail (cfg S K).2 →
    IsCtx Kx → RStar (srcL ps) a e m (Kx h) m → code₀ = c₀ ++ tail₀ → n ≤ n₀ →
    Own X.E (a'.ctx us) a'.temps m h n₀ c₀ r₀ n₀' → CombinedHead h →
    GR (srcL ps) a h → TR (actY P a) h →
    MCtx X.E (a'.ctx us) a'.temps Kx n₀ r₀ n₀' (fun ρ' m' e c => MR X.E (a'.ctx us) ρ' m' e n (c ++ tail₀) r n') →
    Lc.Step us E log (.stmt S K a' stk' m') l t' → StepOut ps us E i e c k a stk m log S K a' stk' m' l t'

/-! ### A step of an operand's code -/

section
variable {ps : List Program} {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event}

/-- **A step of an operand's lowered code**, other than at a combined
redex's load: the head's `HeadOK`, lifted through the decomposition. -/
theorem exprCode_step (hP : StepParts) (hEnter : MidEnter) (hS : Setting ps us)
    {i S K a' stk' m' e c k a stk m l t' P X n code₀ r n' tail}
    (hx : ExprAt ps us i S K a' stk' m' a stk m P X) (hinv : Inv ps (.expr e c k a stk m)) (hnc : NotCall S)
    (hns : NoStutter S K) (hmr : MR X.E (a'.ctx us) a'.temps m e n code₀ r n') (hne : code₀ ≠ [])
    (hcode : (cfg S K).1 = code₀ ++ tail) (hf : FullR (a'.ctx us) a'.fn.sig.ret X c k r n' tail (cfg S K).2)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    StepOut ps us E i e c k a stk m log S K a' stk' m' l t' := by
  have hAt := hx.act.atomR hS.lower
  rw [← hx.ctx] at hAt
  have hmi : MInv m := hinv.sinv.1.1
  obtain ⟨_, _, _, _, _, hg, _⟩ := hinv.sinv
  obtain ⟨⟨P', hP', ht, -⟩, -⟩ := hinv.typed
  rw [hx.act.prog] at hP'
  cases hP'
  rcases MR.decomp hAt hmr hne hg ht with hw | ⟨Kx, h, n₀, c₀, r₀, n₀', tail₀, hK, hrs, hc, hlo, ho, hgh, hth, hmc⟩
  · exact .inl (.inl hw.bad)
  by_cases hcomb : CombinedHead h
  · exact hEnter hS hx hinv hnc hns hmr hcode hf hK hrs hc hlo ho hcomb hgh hth hmc hst
  obtain ⟨s, rest, rfl, hsh⟩ := ho.headOf.cons
  rw [hc] at hcode
  obtain ⟨rfl, hK₁⟩ := cfg_consD (by simpa using hcode) hns
  have henv : NodeEnv X.E (a'.ctx us) (srcL ps) a m := ⟨hAt, rfl, hmi, hinv.pos m rfl⟩
  have hok := own_headOK hP henv hgh hth ho hcomb
  obtain ⟨-, hwr, -⟩ := MR.bounds ho.toMR
  obtain ⟨rfl, hstep | ⟨hstuck, rfl⟩⟩ := lcStep_code hsh hnc hst
  rotate_left
  · exact .inl (.inl (((hok.2 (codeStuck_memEq hx.mem hstuck)).ctx hK).pre hrs).bad)
  obtain ⟨ρ', mL', s', hcs, rfl⟩ := hstep
  obtain ⟨mC', hcs', hmem'⟩ := codeStep_memEq hx.mem hcs
  rcases hok.1 ρ' mC' s' hcs' with hw | ⟨h', hrs', hmr'⟩
  · exact .inl (.inl ((hw.ctx hK).pre hrs).bad)
  have hag := codeStep_agree hcs' (lo := n₀) (hi := n₀') fun x hx' => hwr x (by simp_all)
  have hme := hmc ρ' mC' h' (flatS s' ++ rest) hmr' hag
  rcases RStar.star (E := E) (c := c) (k := k) (stk := stk) (log := log) (hrs.trans (hrs'.ctx hK)) with
    hstar | hbad
  rotate_left
  · exact .inl (.inl hbad)
  refine .inl (.inr ⟨meas s' K, _, .inr ⟨hstar, by have := codeStep_meas hcs' K; have := hx.meas; omega⟩, .inl ?_⟩)
  refine .expr (hx.act.temps ρ') hx.ctx hx.vars (.inl ⟨.inl ⟨n, _, r, n', tail, hme, ?_, hf⟩, hmem'⟩) (Nat.le_refl _)
    hx.stk hx.dst
  simp [cfg, hK₁]


/-- **The expression-step theorem** for the expression match, from its
parts (`StepParts`) and the seams of the combined redexes (`MidStep`,
`MidEnter`, lane A21). -/
theorem exprMatch_step_of (hP : StepParts) (hMid : MidStep) (hEnter : MidEnter) {ps us} (hS : Setting ps us)
    {E log i S K a' stk' m' e c k a stk m l t'}
    (hms : MS (exprMatch us) ps us i (.stmt S K a' stk' m') (.expr e c k a stk m)) (hinv : Inv ps (.expr e c k a stk m))
    (hnc : NotCall S) (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    Reach (exprMatch us) ps us E i (.expr e c k a stk m, log) l t' ∨
      Handoff (exprMatch us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m') := by
  by_cases hstut : (∃ a b, S = .seq a b) ∨ (S = .skip ∧ ∃ s k', K = .seq s k')
  · exact .inl (exprStep_stutter hms hst hstut)
  have hns : NoStutter S K := hstut
  cases hms with
  | expr hA hX hV hcur hi hstk hdc =>
    rcases hcur with ⟨hfm, hmem⟩ | hmid
    · have hx : ExprAt ps us i S K a' stk' m' a stk m _ _ := ⟨hA, hX, hV, hi, hstk, hdc, hmem⟩
      rcases hfm with ⟨n, code₀, r, n', tail, hmr, hcode, hf⟩ | ⟨v, fp, t, he, ht, hd⟩ |
        ⟨v, fp, r, n, cc, cv, n₁, he, hr, hc, hcond, hf⟩
      · by_cases hne : code₀ = []
        · subst hne
          simp only [List.nil_append] at hcode
          exact hP.done hS hx hinv hnc hns hmr (hcode ▸ hf) hst
        · exact exprCode_step hP hEnter hS hx hinv hnc hns hmr hne hcode hf hst
      · exact hP.dec hS hx hinv hnc hns he ht hd hst
      · exact hP.ready hS hx hinv hnc hns he hr hc hcond hf hst
    · exact hMid hS hA hX hV hi hstk hdc hinv hnc hns hmid hst

end


/-- `exprMatch_step_of` with the proved parts (`stepParts`): what is left
of `ExprFacts.step` is the mid-stage of the combined redexes (lane A21). -/
theorem exprMatch_step (hMid : MidStep) (hEnter : MidEnter) {ps us} (hS : Setting ps us)
    {E log i S K a' stk' m' e c k a stk m l t'}
    (hms : MS (exprMatch us) ps us i (.stmt S K a' stk' m') (.expr e c k a stk m)) (hinv : Inv ps (.expr e c k a stk m))
    (hnc : NotCall S) (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    Reach (exprMatch us) ps us E i (.expr e c k a stk m, log) l t' ∨
      Handoff (exprMatch us) ps us E i (.expr e c k a stk m, log) (.stmt S K a' stk' m') :=
  exprMatch_step_of stepParts hMid hEnter hS hms hinv hnc hst

end VerifiedCC.Proof.Lower
