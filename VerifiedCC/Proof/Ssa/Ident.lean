/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Calls

/-!
# Activations of functions left as they are

docs/design/SSA.md, section 3.3, applied to some functions only
(`Mix`). An activation of a function the construction leaves as it is
runs the same code with the same temporaries on both sides
(`SR.runId`): the output units resolve every symbol as the input's do
(`Mix.resolve`), so its instructions, edges and returns step alike
(`step_backId`, `step_fwdId`); calls start related activations
(`callStep_backId`), and a return resumes a suspended activation of
either kind (`SuspAt.resume` or `SR.runId`).
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Ssa

variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} {E : C.EnvSpec} {log : List C.Event}

theorem ctx_mix (hK : Mix En gs gs') : Act.ctx gs' = Act.ctx gs := by
  funext a; simp [Act.ctx, hK.resolve]

theorem retVal_mix (hK : Mix En gs gs') : retVal instrSem gs' = retVal instrSem gs := by
  funext a r; cases r <;> simp [retVal, ctx_mix hK]

theorem take_mix (hK : Mix En gs gs') : Take instrSem gs' = Take instrSem gs := by
  funext a e blk a₁; simp [Take, ctx_mix hK]

/-- **Every step of an activation left as it is is matched** by the
same step of the input. -/
theorem step_backId (hK : Mix En gs gs') (hG : Good) (hall : AllOk En gs) {body : List Inst} {term : Term}
    {a : Act} {stk' stk : List Frame} {m : C.Mem} (hs : StkRel stk' stk) {lb : Option C.Event} {t' : State}
    (ht : Step instrSem gs' E log (.run body term a stk' m) lb t') :
    ∃ s' j, Step instrSem gs E log (.run body term a stk m) lb s' ∧ SR j t' s' := by
  have hc := ctx_mix hK
  cases ht with
  | op h1 h2 hx => rw [hc] at hx; exact ⟨_, 0, .op h1 h2 hx, .runId hs⟩
  | opUB h1 h2 hno hna => rw [hc] at hno hna; exact ⟨_, 0, .opUB h1 h2 hno hna, .wrong⟩
  | vaArgPlacedUB h1 h2 hno => rw [hc] at hno; exact ⟨_, 0, .vaArgPlacedUB h1 h2 hno, .wrong⟩
  | vol h1 h2 hx => rw [hc] at hx; exact ⟨_, 0, .vol h1 h2 hx, .runId (recordEv_rel hs _)⟩
  | atomVol h1 h2 hx => rw [hc] at hx; exact ⟨_, 0, .atomVol h1 h2 hx, .runId (recordEv_rel hs _)⟩
  | volUB h1 hno => rw [hc] at hno; exact ⟨_, 0, .volUB h1 hno, .wrong⟩
  | call hcs =>
    obtain ⟨s', hcs', j, hj⟩ := callStep_backId hK hG hall hs hcs
    exact ⟨_, j, .call hcs', hj⟩
  | callUB hno =>
    refine ⟨_, 0, .callUB ?_, .wrong⟩
    rintro ⟨lb', s, hcs⟩
    exact hno ⟨_, _, (callStep_fwdId hK hall hcs).choose_spec⟩
  | callMem hcs =>
    obtain ⟨s', hcs', j, hj⟩ := callMemStep_backId hK hG hall hs hcs
    exact ⟨_, j, .callMem hcs', hj⟩
  | callMemUB hno =>
    refine ⟨_, 0, .callMemUB ?_, .wrong⟩
    rintro ⟨lb', s, hcs⟩
    exact hno ⟨_, _, (callMemStep_fwdId hK hall hcs).choose_spec⟩
  | endFull => exact ⟨_, 0, .endFull, .runId hs⟩
  | alloc ha => exact ⟨_, 0, .alloc ha, .runId hs⟩
  | allocUB h1 h2 => exact ⟨_, 0, .allocUB h1 h2, .wrong⟩
  | free => exact ⟨_, 0, .free, .runId hs⟩
  | dynAlloc h1 h2 h3 h4 h5 => rw [hc] at h1 h3; exact ⟨_, 0, .dynAlloc h1 h2 h3 h4 h5, .runId hs⟩
  | dynAllocUB h1 h2 => rw [hc] at h2; exact ⟨_, 0, .dynAllocUB h1 h2, .wrong⟩
  | alloca h1 h2 => rw [hc] at h1; exact ⟨_, 0, .alloca h1 h2, .runId hs⟩
  | allocaUB h1 => rw [hc] at h1; exact ⟨_, 0, .allocaUB h1, .wrong⟩
  | jump hT => rw [take_mix hK] at hT; exact ⟨_, 0, .jump hT, .runId hs⟩
  | branch h1 h2 hT => rw [hc] at h1; rw [take_mix hK] at hT; exact ⟨_, 0, .branch h1 h2 hT, .runId hs⟩
  | branchUB hno => rw [hc] at hno; exact ⟨_, 0, .branchUB hno, .wrong⟩
  | edgeUB hn => rw [hc] at hn; exact ⟨_, 0, .edgeUB hn, .wrong⟩
  | branchEdgeUB h1 h2 hn => rw [hc] at h1 hn; exact ⟨_, 0, .branchEdgeUB h1 h2 hn, .wrong⟩
  | retInternal hv hind =>
    rw [retVal_mix hK] at hv
    cases hs with
    | cons hf hs' =>
      cases hf with
      | internal hsu =>
        obtain ⟨_, _, _, hsu⟩ := hsu
        exact ⟨_, 0, .retInternal hv hind, .run ⟨_, _, _, hsu.resume hG _⟩ hs'⟩
      | internalId => exact ⟨_, 0, .retInternal hv hind, .runId hs'⟩
  | retIndetUB hv hind =>
    rw [retVal_mix hK] at hv
    cases hs with
    | cons hf hs' =>
      cases hf with
      | internal _ | internalId => exact ⟨_, 0, .retIndetUB hv hind, .wrong⟩
  | retOut hni hv hab hex hrs hsn =>
    rw [retVal_mix hK] at hv
    exact ⟨_, 0, .retOut ((notInternal_rel hs).mp hni) hv hab hex hrs hsn, .wait (recordEv_rel hs _)⟩
  | retOutRefused hni hv hab hex hno =>
    rw [retVal_mix hK] at hv
    exact ⟨_, 0, .retOutRefused ((notInternal_rel hs).mp hni) hv hab hex hno, .refused⟩
  | retOutUB hni hv hno =>
    rw [retVal_mix hK] at hv
    exact ⟨_, 0, .retOutUB ((notInternal_rel hs).mp hni) hv hno, .wrong⟩
  | retUB hv => rw [retVal_mix hK] at hv; exact ⟨_, 0, .retUB hv, .wrong⟩
  | trap => exact ⟨_, 0, .trap, .trapped⟩

/-- **An activation left as it is steps wherever the input's does.** -/
theorem step_fwdId (hK : Mix En gs gs') (hG : Good) (hall : AllOk En gs) {body : List Inst} {term : Term}
    {a : Act} {stk' stk : List Frame} {m : C.Mem} (hs : StkRel stk' stk) {lb : Option C.Event} {s' : State}
    (h : Step instrSem gs E log (.run body term a stk m) lb s') :
    ∃ t', Step instrSem gs' E log (.run body term a stk' m) lb t' := by
  have hc := (ctx_mix hK).symm
  cases h with
  | op h1 h2 hx => rw [hc] at hx; exact ⟨_, .op h1 h2 hx⟩
  | opUB h1 h2 hno hna => rw [hc] at hno hna; exact ⟨_, .opUB h1 h2 hno hna⟩
  | vaArgPlacedUB h1 h2 hno => rw [hc] at hno; exact ⟨_, .vaArgPlacedUB h1 h2 hno⟩
  | vol h1 h2 hx => rw [hc] at hx; exact ⟨_, .vol h1 h2 hx⟩
  | atomVol h1 h2 hx => rw [hc] at hx; exact ⟨_, .atomVol h1 h2 hx⟩
  | volUB h1 hno => rw [hc] at hno; exact ⟨_, .volUB h1 hno⟩
  | call hcs => exact ⟨_, .call (callStep_fwdId hK hall hcs).choose_spec⟩
  | callUB hno =>
    refine ⟨_, .callUB ?_⟩
    rintro ⟨lb', s, hcs⟩
    obtain ⟨s₁, hcs₁, -⟩ := callStep_backId (stk := stk) hK hG hall hs hcs
    exact hno ⟨_, _, hcs₁⟩
  | callMem hcs => exact ⟨_, .callMem (callMemStep_fwdId hK hall hcs).choose_spec⟩
  | callMemUB hno =>
    refine ⟨_, .callMemUB ?_⟩
    rintro ⟨lb', s, hcs⟩
    obtain ⟨s₁, hcs₁, -⟩ := callMemStep_backId (stk := stk) hK hG hall hs hcs
    exact hno ⟨_, _, hcs₁⟩
  | endFull => exact ⟨_, .endFull⟩
  | alloc ha => exact ⟨_, .alloc ha⟩
  | allocUB h1 h2 => exact ⟨_, .allocUB h1 h2⟩
  | free => exact ⟨_, .free⟩
  | dynAlloc h1 h2 h3 h4 h5 => rw [hc] at h1 h3; exact ⟨_, .dynAlloc h1 h2 h3 h4 h5⟩
  | dynAllocUB h1 h2 => rw [hc] at h2; exact ⟨_, .dynAllocUB h1 h2⟩
  | alloca h1 h2 => rw [hc] at h1; exact ⟨_, .alloca h1 h2⟩
  | allocaUB h1 => rw [hc] at h1; exact ⟨_, .allocaUB h1⟩
  | jump hT => rw [← take_mix hK] at hT; exact ⟨_, .jump hT⟩
  | branch h1 h2 hT => rw [hc] at h1; rw [← take_mix hK] at hT; exact ⟨_, .branch h1 h2 hT⟩
  | branchUB hno => rw [hc] at hno; exact ⟨_, .branchUB hno⟩
  | edgeUB hn => rw [hc] at hn; exact ⟨_, .edgeUB hn⟩
  | branchEdgeUB h1 h2 hn => rw [hc] at h1 hn; exact ⟨_, .branchEdgeUB h1 h2 hn⟩
  | retInternal hv hind =>
    rw [← retVal_mix hK] at hv
    cases hs with
    | cons hf _ => cases hf with
      | internal _ | internalId => exact ⟨_, .retInternal hv hind⟩
  | retIndetUB hv hind =>
    rw [← retVal_mix hK] at hv
    cases hs with
    | cons hf _ => cases hf with
      | internal _ | internalId => exact ⟨_, .retIndetUB hv hind⟩
  | retOut hni hv hab hex hrs hsn =>
    rw [← retVal_mix hK] at hv
    exact ⟨_, .retOut ((notInternal_rel hs).mpr hni) hv hab hex hrs hsn⟩
  | retOutRefused hni hv hab hex hno =>
    rw [← retVal_mix hK] at hv
    exact ⟨_, .retOutRefused ((notInternal_rel hs).mpr hni) hv hab hex hno⟩
  | retOutUB hni hv hno =>
    rw [← retVal_mix hK] at hv
    exact ⟨_, .retOutUB ((notInternal_rel hs).mpr hni) hv hno⟩
  | retUB hv => rw [← retVal_mix hK] at hv; exact ⟨_, .retUB hv⟩
  | trap => exact ⟨_, .trap⟩

end VerifiedCC.Proof.Ssa
