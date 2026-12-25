/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Ssa.Back

/-!
# The constructed units step wherever the originals do

docs/design/SSA.md, section 3.3. `step_fwd`: from related states (other
than an added entry, where the output's jump always steps), a step of
the originals gives one of the constructed units with the same label,
which is what the simulation's progress needs.
-/

namespace VerifiedCC.Proof.Ssa

open VerifiedCC.IR VerifiedCC.IR.Cfg VerifiedCC.Compile.Ssa
open VerifiedCC.Compile (ssa)

variable {En : Nat → Func → Bool} {gs gs' : List Cfg.Unit} {E : C.EnvSpec} {log : List C.Event}

theorem rest_eq (f : Func) (l : Label) (done : List Inst) (i : Inst) (rest : List Inst) :
    rwBody (cf f).N (σAt f l (done ++ [i])) ((cf f).baseOf l + (done ++ [i]).length) rest =
      rwBody (cf f).N (updEnv (σAt f l done) ((cf f).baseOf l + done.length) i) ((cf f).baseOf l + done.length + 1)
        rest := by
  rw [RunAt.σAt_snoc]; simp [Nat.add_assoc]

theorem step_fwd (hK : Mix En gs gs') (hG : Good) (hall : AllOk En gs) {t s : State} {lb : Option C.Event} {s' : State}
    (hr : SR 0 t s) (hs : Step instrSem gs E log s lb s') : ∃ t', Step instrSem gs' E log t lb t' := by
  cases hr with
  | run hrr hstk =>
    obtain ⟨l, b, done, h⟩ := hrr
    cases hs with
    | op hcall hvol hx =>
      rw [h.cbody]
      obtain ⟨ρ', hx', _⟩ := step_ren' (d := dRen (cf _).N ((cf _).baseOf l + done.length))
        h.uses hx
      exact ⟨_, .op (by rwa [isCall_renI]) (by rwa [isVol_renI]) (by change InstrStep _ _ _ _ _ _; rw [h.same.ctx hK.resolve]; exact hx')⟩
    | opUB hcall hvol hno hna hnf =>
      rw [h.cbody]
      refine ⟨_, .opUB (by rwa [isCall_renI]) (by rwa [isVol_renI]) ?_ ?_ ?_⟩
      · rintro ⟨ρ', m', hx⟩
        change InstrStep _ _ _ _ _ _ at hx
        rw [h.same.ctx hK.resolve] at hx
        obtain ⟨ρs', hx', _⟩ := step_ren h.uses hx
        exact hno ⟨ρs', m', hx'⟩
      · rintro ⟨ev, ρ', m', -, hx⟩
        change AtomVolInstrStep _ _ _ _ _ _ _ at hx
        rw [h.same.ctx hK.resolve] at hx
        obtain ⟨ρs', hx', _⟩ := avstep_ren h.uses hx
        exact hna ⟨ev, ρs', m', hx'.atomVolEv, hx'⟩
      · intro ht
        change ExposeFails (instrSem.eval _ _) _ _ at ht
        rw [h.same.ctx hK.resolve] at ht
        exact hnf ((exposeFails_ren h.uses).1 ht)
    | vaArgPlacedUB hva hrm hno =>
      rw [h.cbody]
      refine ⟨_, .vaArgPlacedUB (by rwa [isVaArg_renI]) hrm ?_⟩
      rintro ⟨ρ', m', hx⟩
      change InstrStep _ _ _ _ _ _ at hx
      rw [h.same.ctx hK.resolve] at hx
      obtain ⟨ρs', hx', _⟩ := step_ren h.uses hx
      exact hno ⟨ρs', m', hx'⟩
    | @exposeRefused p n _ _ _ _ _ hf =>
      rw [h.cbody]
      refine ⟨_, .exposeRefused ?_⟩
      change ExposeFails (instrSem.eval _ _) _ _
      rw [h.same.ctx hK.resolve]
      -- The renaming of definitions (`d`) does not touch an exposure.
      exact (exposeFails_ren (i := .exposeFrags p n) (d := fun _ => 0) h.uses).2 hf
    | vol hvol _ hx =>
      rw [h.cbody]
      obtain ⟨ρ', hx', _⟩ := vstep_ren' (d := dRen (cf _).N ((cf _).baseOf l + done.length))
        h.uses hx
      exact ⟨_, .vol (by rwa [isVol_renI]) hx'.volEv
        (by change VolInstrStep _ _ _ _ _ _ _; rw [h.same.ctx hK.resolve]; exact hx')⟩
    | atomVol _ _ hx =>
      rw [h.cbody]
      obtain ⟨ρ', hx', _⟩ := avstep_ren' (d := dRen (cf _).N ((cf _).baseOf l + done.length))
        h.uses hx
      exact ⟨_, .atomVol hx'.isAtomic hx'.atomVolEv
        (by change AtomVolInstrStep _ _ _ _ _ _ _; rw [h.same.ctx hK.resolve]; exact hx')⟩
    | volUB hvol hno =>
      rw [h.cbody]
      refine ⟨_, .volUB (by rwa [isVol_renI]) ?_⟩
      rintro ⟨ev, ρ', m', -, hx⟩
      change VolInstrStep _ _ _ _ _ _ _ at hx
      rw [h.same.ctx hK.resolve] at hx
      obtain ⟨ρs', hx', _⟩ := vstep_ren h.uses hx
      exact hno ⟨ev, ρs', m', hx'.volEv, hx'⟩
    | call hc =>
      rw [h.cbody]
      obtain ⟨s'', hc'⟩ := callStep_fwd hK hall h hc _ _
      exact ⟨_, .call hc'⟩
    | callUB hno =>
      rw [h.cbody]
      refine ⟨_, .callUB ?_⟩
      rintro ⟨lb', s'', hc⟩
      rw [← rest_eq, dRen_call _ (σAt _ l done)] at hc
      obtain ⟨s, hcs, _⟩ := callStep_back hK hG hall hstk h hc
      exact hno ⟨_, _, hcs⟩
    | alloc ha =>
      rw [h.cbody]
      have ha' := allocSlots_congr (func_slotDecl _).symm ha
      rw [← h.same.fn, ← h.same.slots, ← h.same.unit] at ha'
      exact ⟨_, .alloc ha'⟩
    | allocUB hsome hno =>
      rw [h.cbody]
      refine ⟨_, .allocUB (fun s hs' => by rw [h.same.fn]; exact hsome s hs') ?_⟩
      rintro ⟨σ, m', bs, ha⟩
      rw [h.same.fn, h.same.slots, h.same.unit] at ha
      exact hno ⟨σ, m', bs, allocSlots_congr (func_slotDecl _) ha⟩
    | free =>
      rw [h.cbody]; exact ⟨_, .free⟩
    | dynAlloc h1 h2 h3 h4 h5 =>
      rw [h.cbody]
      exact ⟨_, .dynAlloc (by rw [h.eval_inst hK.resolve (fun y hy => List.mem_append_left _ hy)]; exact h1)
        (by rw [h.same.fn]; exact h2)
        (by rw [evalDims_map (fun e he => h.eval_inst hK.resolve (fun y hy => List.mem_append_right _
              (List.mem_flatMap.2 ⟨e, he, hy⟩)))]; exact h3)
        (by rw [h.same.tables]; exact h4) (by rw [h.same.tables, h.same.unit]; exact h5)⟩
    | dynAllocUB h1 h2 =>
      rw [h.cbody]
      refine ⟨_, .dynAllocUB (by rw [h.same.fn]; exact h1) ?_⟩
      rintro ⟨sz, ds, t, he, hd, ht, hpl⟩
      rw [h.eval_inst hK.resolve (fun y hy => List.mem_append_left _ hy)] at he
      rw [evalDims_map (fun e he => h.eval_inst hK.resolve (fun y hy => List.mem_append_right _
        (List.mem_flatMap.2 ⟨e, he, hy⟩)))] at hd
      rw [h.same.tables] at ht hpl
      rw [h.same.unit] at hpl
      exact h2 ⟨sz, ds, t, he, hd, ht, hpl⟩
    | alloca h1 h2 =>
      rw [h.cbody]
      exact ⟨_, .alloca (by rw [h.eval_inst hK.resolve (fun y hy => hy)]; exact h1) h2⟩
    | allocaUB h1 =>
      rw [h.cbody]
      refine ⟨_, .allocaUB ?_⟩
      rintro ⟨sz, he, hpl⟩
      rw [h.eval_inst hK.resolve (fun y hy => hy)] at he
      exact h1 ⟨sz, he, hpl⟩
    | jump hT =>
      have e := h.cbody; simp only [rwBody] at e; subst e
      rw [h.cterm]
      obtain ⟨blk', a₁', hT'⟩ := h.take_fwd hK.resolve (by simp [Term.edges]) hT
      exact ⟨_, .jump hT'⟩
    | branch hc htr hT =>
      have e := h.cbody; simp only [rwBody] at e; subst e
      rw [h.cterm]
      rw [← h.cond_eq hK.resolve] at hc
      obtain ⟨blk', a₁', hT'⟩ := h.take_fwd hK.resolve (ite_mem_edges _ _ _ _) hT
      rw [← rwEdge_ite] at hT'
      exact ⟨_, .branch hc htr hT'⟩
    | branchUB hno =>
      have e := h.cbody; simp only [rwBody] at e; subst e
      rw [h.cterm]; exact ⟨_, .branchUB fun v hv => hno v (by rw [← h.cond_eq hK.resolve]; exact hv)⟩
    | edgeUB hn =>
      have e := h.cbody; simp only [rwBody] at e; subst e
      rw [h.cterm]; exact ⟨_, .edgeUB ((h.args_none hK.resolve (by simp [Term.edges])).mpr hn)⟩
    | branchEdgeUB hc htr hn =>
      have e := h.cbody; simp only [rwBody] at e; subst e
      rw [h.cterm]
      rw [← h.cond_eq hK.resolve] at hc
      have := (h.args_none hK.resolve (ite_mem_edges _ _ _ _)).mpr hn
      rw [← rwEdge_ite] at this
      exact ⟨_, .branchEdgeUB hc htr this⟩
    | retInternal hv hind =>
      have e := h.cbody; simp only [rwBody] at e; subst e
      rw [h.cterm]
      rw [← h.retVal_eq hK.resolve] at hv
      cases hstk with
      | cons hf _ =>
        cases hf with
        | internal _ | internalId => exact ⟨_, .retInternal hv hind⟩
    | retIndetUB hv hind =>
      have e := h.cbody; simp only [rwBody] at e; subst e
      rw [h.cterm]
      rw [← h.retVal_eq hK.resolve] at hv
      cases hstk with
      | cons hf _ =>
        cases hf with
        | internal _ | internalId => exact ⟨_, .retIndetUB hv hind⟩
    | retOut hni hv hab hex hrs hsn =>
      have e := h.cbody; simp only [rwBody] at e; subst e
      rw [h.cterm]
      rw [← h.retVal_eq hK.resolve] at hv
      rw [← h.retFrees_eq] at hex
      exact ⟨_, .retOut ((notInternal_rel hstk).mpr hni) hv (by rw [h.same.fn]; exact hab) hex hrs hsn⟩
    | retOutRefused hni hv hab hex hno =>
      have e := h.cbody; simp only [rwBody] at e; subst e
      rw [h.cterm]
      rw [← h.retVal_eq hK.resolve] at hv
      rw [← h.retFrees_eq] at hex hno
      exact ⟨_, .retOutRefused ((notInternal_rel hstk).mpr hni) hv (by rw [h.same.fn]; exact hab) hex
        (by rw [h.same.fn]; exact hno)⟩
    | retOutUB hni hv hno =>
      have e := h.cbody; simp only [rwBody] at e; subst e
      rw [h.cterm]
      rw [← h.retVal_eq hK.resolve] at hv
      exact ⟨_, .retOutUB ((notInternal_rel hstk).mpr hni) hv
        (fun ⟨f, m₁, x, hab⟩ => hno ⟨f, m₁, x, by rw [h.same.fn] at hab; exact hab⟩)⟩
    | retUB hv =>
      have e := h.cbody; simp only [rwBody] at e; subst e
      rw [h.cterm]
      rw [← h.retVal_eq hK.resolve] at hv
      exact ⟨_, .retUB hv⟩
    | trap =>
      have e := h.cbody; simp only [rwBody] at e; subst e
      rw [h.cterm]; exact ⟨_, .trap⟩
  | runId hstk => exact step_fwdId hK hG hall hstk hs
  | wait hstk =>
    cases hs with
    | extRet hops hof hbr =>
      cases hstk with
      | cons hf _ =>
        cases hf with
        | pending _ | pendingId => exact ⟨_, .extRet hops hof hbr⟩
    | @callIn _ _ _ _ _ _ _ u fn _ _ _ _ _ _ _ hc ht hops hof hbp heb hbr =>
      have ht' := (callInTarget_mix hK).mpr ⟨fn, ht, rfl⟩
      rw [← contractOK_rel hstk] at hc
      cases hE : En u fn with
      | false =>
        simp only [hE, swF_false] at ht'
        exact ⟨_, .callIn hc ht' hops hof hbp heb hbr⟩
      | true =>
        simp only [hE, swF_true] at ht'
        have hok : ok fn = true := by
          obtain ⟨_, _, _, _, _, _, _, _, hfi, -⟩ := ht
          exact hall _ _ _ hfi hE
        obtain ⟨eb', heb'⟩ := entry'_of_ok hok
        exact ⟨_, .callIn hc ht' hops hof (bindParams_congr (func_slotDecl fn).symm hbp) heb' hbr⟩
    | @callInUB _ _ _ _ _ _ _ u fn _ _ _ hc ht hops hof hno hbr =>
      have ht' := (callInTarget_mix hK).mpr ⟨fn, ht, rfl⟩
      rw [← contractOK_rel hstk] at hc
      cases hE : En u fn with
      | false =>
        simp only [hE, swF_false] at ht'
        exact ⟨_, .callInUB hc ht' hops hof hno hbr⟩
      | true =>
        simp only [hE, swF_true] at ht'
        exact ⟨_, .callInUB hc ht' hops hof
          (fun ⟨σ, m₃, bs, hb⟩ => hno ⟨σ, m₃, bs, bindParams_congr (func_slotDecl fn) hb⟩) hbr⟩
    | exit hc hops => exact ⟨_, .exit ((contractOK_rel hstk _).mpr hc) hops⟩
    | abort hc hops => exact ⟨_, .abort ((contractOK_rel hstk _).mpr hc) hops⟩
    | envIdle =>
      cases hstk with
      | cons hf _ =>
        cases hf with
        | pending _ | pendingId => exact ⟨_, .envIdle⟩
    | envStep hops =>
      cases hstk with
      | cons hf _ =>
        cases hf with
        | pending _ | pendingId => exact ⟨_, .envStep hops⟩
    | envBad hv => exact ⟨_, .envBad ((envViolation_rel hK hstk _ _).mpr hv)⟩
  | wrong => cases hs
  | envWrong => cases hs
  | halted => cases hs
  | trapped => cases hs
  | refused => cases hs

end VerifiedCC.Proof.Ssa
