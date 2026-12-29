/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Lower.ExprDoneCond
import VerifiedCC.Proof.Lower.SwitchEnter

/-!
# Full-expression steps: the controlling expression of `switch`

The step of the target from `switch (e) body` once the expression's
lowered code has run (`FullRAt.switchCond` with no code left for the
operand match), for `StepPartsAt.done`: the lowered `switch` on the
integer result `x`. C catches up on what has no lowered code
(`MRAt.catchUp`) to the value `x` evaluates to (`ValR`), or goes wrong;
after a successful catch-up it jumps as the
lowered `switch` does: to the lowering of its target, along related
paths whose entries match (`lowS_selectCase`, `enterR`), or past the
body when neither has a target, or both are undefined: a failed
allocation of the path's objects, where the target takes
`Lc.Step.switchEnterUB` (its path `PathSized`, and no `Lc.Enter`),
`enterR_c` transfers the absence of an entry to C, and C's `PathSized`
comes from the progress invariant (`Progress.pathGood_sized`), for C's
`switchEnterUB`; or a value that is not an integer.

Owner: lane A (`Lower.correct`).
-/

namespace VerifiedCC.Proof.Lower

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.IR VerifiedCC.Compile VerifiedCC.Compile.Lower
open VerifiedCC.Sem VerifiedCC.C.Mem VerifiedCC.Proof.CStep

variable {ps : List Program} [Profiles ps] {us : List Lc.Unit} {E : C.EnvSpec} {log : List C.Event} {fl : Bool}
variable {bf : Bool}

/-- **`switch`, its controlling expression's code done**: the lowered
`switch` jumps as C's does, or C goes wrong. -/
theorem done_switch {am : Bool} {vo : Bool} (hS : SettingAt ⟨fl, vo, false, am, false⟩ ps us bf) {i S K a' stk' m' e body k a stk m l t' P X n r n'}
    (hx : ExprAtAt fl ps us i S K a' stk' m' a stk m P X (.switchCond body)) (hinv : InvAt ⟨fl, vo, false, am, false⟩ ps (.expr e (.switchCond body) k a stk m) bf)
    (hns : NoStutter S K) (hmr : MRAt X.E (a'.ctx us) a'.temps m fl e n [] r n')
    (hf : FullRAt fl (a'.ctx us) a'.fn.sig.ret X (.switchCond body) k r n' (cfg S K).1 (cfg S K).2)
    (hst : Lc.Step us E log (.stmt S K a' stk' m') l t') :
    ReachAt fl (exprMatchAt fl us) ps us E i (.expr e (.switchCond body) k a stk m, log) l t' := by
  have hcu := done_cuD hS hx hinv hmr
  obtain ⟨-, hact, P₀, B₀, -, -, -, -, -, hgc, -⟩ := hinv.sinv
  generalize hT : (cfg S K).1 = tl at hf
  generalize hB : (cfg S K).2 = B at hf
  cases hf with
  | @switchCond _ _ _ w sg x _ b _ L _ hb hk =>
    obtain ⟨rfl, hK⟩ := cfg_consD hT hns
    subst hK hB
    have hk' : LowKAt fl X k (kflat K).1 (kflat K).2 := hk
    have hok : SlotsOK (srcL ps).target ((srcL ps).comps a.unit) ((srcL ps).enums a.unit) X.switchBody.E.slotOf a'.fn.slots a := by
      rw [hS.units.target, CStep.comps_of_unit hx.act.prog, CStep.enums_of_unit hx.act.prog]; show SlotsOK _ _ _ X.E.slotOf _ _
      rw [hx.ctx]; exact hx.act.ok
    have hr : SlotR X.switchBody.E.slotOf a'.slots a.locals := by
      show SlotR X.E.slotOf _ _; rw [hx.ctx]; exact hx.act.slots
    -- The value C reaches is the lowered integer's.
    have hval : ∀ {z : C.Val} {v : C.Val}, x.eval (a'.ctx us) a'.temps = some z →
        ValR (a'.ctx us) a'.temps v (some ⟨.int w sg, x⟩) → v = z := by
      intro z v he hv
      have h₁ := hv.1
      rw [he] at h₁; cases h₁; rfl
    cases hst with
    | @switchV _ _ _ _ _ _ _ _ n₀ fs' t₀ a₂' m₂' K₂ he hsel hen =>
      have hsr := lowS_selectCase hb n₀
      rw [hsel] at hsr
      cases hc : C.selectCase n₀ body with
      | none => rw [hc] at hsr; exact hsr.elim
      | some p =>
        obtain ⟨fs, t⟩ := p
        rw [hc] at hsr
        obtain ⟨Y, n₁, n₂, hp, ht⟩ := hsr
        have hsz := Progress.pathGood_sized hact (Progress.selectCase_good (hgc.resolve_right (fun h => nomatch h.1)) hc)
        obtain ⟨a₂, m₂, k₂, heC, hr₂, hfn, hbd, hu, hm₂, hk₂⟩ :=
          enterR (L := srcL ps) hp ⟨hx.act.declTy, hok⟩ hr (fun xs h y hy => (hsz xs h y hy).imp fun _ h => h.1) hx.mem
            (LowKAt.endSwitch hk') hen
        have ha₂ := lc_enter_act hen
        have hA₂ : ActRAt fl ps us P a₂ a₂' := by
          rw [ha₂]
          exact hx.act.alloc (by rw [← hx.ctx]; exact hr₂) hfn hbd hu (enter_va heC) (C.enter_resDest heC)
        have hd₂ : DstChain a₂'.fn.sig.ret stk' := by rw [ha₂]; exact hx.dst
        have hms : MSAt (exprMatchAt fl us) ps us fl (meas t₀ K₂) (.stmt t₀ K₂ a₂' stk' m₂') (.stmt t k₂ a₂ stk m₂) :=
          .stmt hA₂ (by rw [hp.ctx.1, hbd]; exact hx.ctx) (by rw [hp.ctx.2.1, hbd]; exact hx.vars)
            (.run ht hk₂ rfl hm₂) (Nat.le_refl _) hx.stk hd₂
        rcases cu_then (E := E) (stk := stk) (log := log) (k := k) hcu
            (fun _ _ hv => .inl (by rw [hval he hv]; exact .switchV hc heC)) with hpl | hbad
        · exact .inr ⟨_, _, .inl hpl, .inl hms⟩
        · exact .inl hbad
    | @switchSkip _ _ _ _ _ _ _ _ n₀ he hsel =>
      have hsr := lowS_selectCase hb n₀
      rw [hsel] at hsr
      have hc : C.selectCase n₀ body = none := by
        cases hc : C.selectCase n₀ body with
        | none => rfl
        | some _ => rw [hc] at hsr; exact hsr.elim
      have hms : MSAt (exprMatchAt fl us) ps us fl (meas .skip K) (.stmt .skip K a' stk' m') (.stmt .null k a stk m) :=
        .stmt hx.act hx.ctx hx.vars (.run (LowSAt.null (n := 0)) hk' (by simp [cfg, flatS]) hx.mem) (Nat.le_refl _)
          hx.stk hx.dst
      rcases cu_then (E := E) (stk := stk) (log := log) (k := k) hcu
          (fun _ _ hv => .inl (by rw [hval he hv]; exact .switchSkip hc)) with hpl | hbad
      · exact .inr ⟨_, _, .inl hpl, .inl hms⟩
      · exact .inl hbad
    | @switchEnterUB _ _ _ _ _ _ _ _ n₀ fs' t₀ he hsel _ hno =>
      have hsr := lowS_selectCase hb n₀
      rw [hsel] at hsr
      cases hc : C.selectCase n₀ body with
      | none => rw [hc] at hsr; exact hsr.elim
      | some p =>
        obtain ⟨fs, t⟩ := p
        rw [hc] at hsr
        obtain ⟨Y, n₁, n₂, hp, ht⟩ := hsr
        have hsz := Progress.pathGood_sized hact (Progress.selectCase_good (hgc.resolve_right (fun h => nomatch h.1)) hc)
        have hnoC : ¬ ∃ a₂ m₂ k₂, C.Enter (srcL ps) a m fs (.endSwitch k) a₂ m₂ k₂ := by
          rintro ⟨a₂, m₂, k₂, heC⟩
          exact hno (enterR_c (K := .block K) hp ⟨hx.act.declTy, hok⟩ hx.mem heC)
        rcases cu_then (E := E) (stk := stk) (log := log) (k := k) (s' := .wrong) hcu
            (fun _ _ hv => .inl (by rw [hval he hv]; exact .switchEnterUB hc hsz hnoC)) with hpl | hbad
        · exact .inr ⟨i, _, .inl hpl, .inr (silentBad_wrong _)⟩
        · exact .inl hbad
    | switchUB hall =>
      rcases cu_then (E := E) (stk := stk) (log := log) (k := k) (s' := .wrong) hcu
          (fun v _ hv => .inl (.switchUB fun z hz => hall z (by rw [← hz]; exact hv.1))) with hpl | hbad
      · exact .inr ⟨i, _, .inl hpl, .inr (silentBad_wrong _)⟩
      · exact .inl hbad

end VerifiedCC.Proof.Lower
