/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Alloc.Back

/-!
# The renamed units step wherever the originals do

docs/design/SSA.md, section 5.5 (A3), for the simulation's `progress`: from
related states, if the original units have a step, the renamed units have
a step with the same label (`step_fwd`). Where the semantics chooses the
callee's registers, the renamed side chooses registers that agree with
the original's on the renamed parameters, which the renaming keeps
distinct (`Respects.fparams`, `argsIn_lift`).
-/

namespace VerifiedCC.Proof.Alloc

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx
open VerifiedCC.Bridge.Flat (frameBase FrameMem heapAfter)

variable {S : Func → VReg → VReg} (P : List Mx.Unit) (FL : Bridge.FlatLayout)

theorem findDirect_fwd {u₀ : Nat} {f : SymRef} {u : Nat} {fn : Func} (h : findDirect P u₀ f = some (u, fn)) :
    findDirect (P.map (renU S)) u₀ f = some (u, renF S fn) := by
  rw [findDirect_renU, h]; rfl

theorem findDef_fwd {s : C.Sym} {u : Nat} {fn : Func} (h : findDef P s = some (u, fn)) :
    findDef (P.map (renU S)) s = some (u, renF S fn) := by
  rw [findDef_renU, h]; rfl

theorem findByAddr_fwd {fa : Nat} {u : Nat} {fn : Func} (h : findByAddr P FL fa = some (u, fn)) :
    findByAddr (P.map (renU S)) FL fa = some (u, renF S fn) := by
  rw [findByAddr_renU, h]; rfl

theorem entry_fwd {fn : Func} {b : Block} (h : fn.block fn.entry = some b) :
    (renF S fn).block (renF S fn).entry = some (b.rename (S fn)) := by
  rw [renF, Func.rename_entry, Func.block_rename, h]; rfl

theorem argsIn_fwd (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {fn : Func} {vs : List C.AbiVal} {ρ : Regs}
    (h : ArgsIn fn.params vs ρ) : ∃ ρ', ArgsIn (renF S fn).params vs ρ' := by
  rw [renF, Func.rename_params]
  exact argsIn_lift fn.params vs ρ (hS fn).fparams h

/-- **The renamed units step wherever the originals do.** -/
theorem step_fwd (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {t s s1 : State} {l : Option C.Event}
    (hr : SR S t s) (hs : Step P FL (.windows FL) s l s1) : ∃ t1, Step (P.map (renU S)) FL (.windows FL) t l t1 := by
  cases hr with
  | @run a' code' term' stk' a code term stk m hrun hstk =>
    rw [hrun.ecode, hrun.eterm]
    cases hs with
    | @exec _ i is _ _ _ ρ m' h hn =>
      obtain ⟨l0, b, pre, hb, hbody, rfl⟩ := hrun.pos
      have hrel := exec_rename P FL (ordReserved FL a stk) hrun.same m i (regs_uses hrun)
        (defs_inj (hS a.fn) hb hbody)
      rw [h] at hrel
      cases ht : exec P FL (ordReserved FL a stk) a' m (i.rename (S a.fn)) with
      | ok p =>
        rcases p with ⟨ρ', m''⟩
        refine ⟨_, Step.exec (ρ := ρ') (m' := m'') ?_
          (by rw [atomHit_rename FL hrun.same (volByte_rel hrun.same hstk) i (regs_uses hrun)]; exact hn)⟩
        rw [exec_renU, ordReserved_rel hrun.same hstk]; exact ht
      | wrong => rw [ht] at hrel; exact (hrel : False).elim
      | stuck => rw [ht] at hrel; exact (hrel : False).elim
    | @execWrong _ i is _ _ _ hh h =>
      obtain ⟨l0, b, pre, hb, hbody, rfl⟩ := hrun.pos
      have hrel := exec_rename P FL (ordReserved FL a stk) hrun.same m i (regs_uses hrun)
        (defs_inj (hS a.fn) hb hbody)
      rw [h] at hrel
      cases ht : exec P FL (ordReserved FL a stk) a' m (i.rename (S a.fn)) with
      | wrong =>
        refine ⟨_, Step.execWrong (by rw [atomHit_rename FL hrun.same (volByte_rel hrun.same hstk) i (regs_uses hrun)]; exact hh) ?_⟩
        rw [exec_renU, ordReserved_rel hrun.same hstk]; exact ht
      | ok p => rw [ht] at hrel; exact (hrel : False).elim
      | stuck => rw [ht] at hrel; exact (hrel : False).elim
    | @atomVol _ i is _ _ _ ev ρ m' hh h =>
      have hrel := aexec_rename P FL (accReserved FL a stk) hrun.same m i (regs_uses hrun)
      rw [h] at hrel
      cases ht : aexec P FL (accReserved FL a stk) a' m (i.rename (S a.fn)) with
      | ok p =>
        rcases p with ⟨ev', ρ', m''⟩
        rw [ht] at hrel
        obtain ⟨rfl, -, -⟩ := hrel
        refine ⟨_, Step.atomVol (ρ := ρ') (m' := m'')
          (by rw [atomHit_rename FL hrun.same (volByte_rel hrun.same hstk) i (regs_uses hrun)]; exact hh) ?_⟩
        rw [aexec_renU, accReserved_rel hrun.same hstk]; exact ht
      | wrong => rw [ht] at hrel; exact (hrel : False).elim
      | stuck => rw [ht] at hrel; exact (hrel : False).elim
    | @atomVolWrong _ i is _ _ _ hh h =>
      have hrel := aexec_rename P FL (accReserved FL a stk) hrun.same m i (regs_uses hrun)
      rw [h] at hrel
      cases ht : aexec P FL (accReserved FL a stk) a' m (i.rename (S a.fn)) with
      | wrong =>
        refine ⟨_, Step.atomVolWrong (by rw [atomHit_rename FL hrun.same (volByte_rel hrun.same hstk) i (regs_uses hrun)]; exact hh) ?_⟩
        rw [aexec_renU, accReserved_rel hrun.same hstk]; exact ht
      | ok p => rw [ht] at hrel; exact (hrel : False).elim
      | stuck => rw [ht] at hrel; exact (hrel : False).elim
    | @vol _ i is _ _ _ ev ρ m' h =>
      have hrel := vexec_rename P FL (accReserved FL a stk) (ordReserved FL a stk) hrun.same m i (regs_uses hrun)
      rw [h] at hrel
      cases ht : vexec P FL (accReserved FL a stk) (ordReserved FL a stk) a' m (i.rename (S a.fn)) with
      | ok p =>
        rcases p with ⟨ev', ρ', m''⟩
        rw [ht] at hrel
        obtain ⟨rfl, -, -⟩ := hrel
        refine ⟨_, Step.vol (ρ := ρ') (m' := m'') ?_⟩
        rw [vexec_renU, accReserved_rel hrun.same hstk, ordReserved_rel hrun.same hstk]; exact ht
      | wrong => rw [ht] at hrel; exact (hrel : False).elim
      | stuck => rw [ht] at hrel; exact (hrel : False).elim
    | @volWrong _ i is _ _ _ h =>
      have hrel := vexec_rename P FL (accReserved FL a stk) (ordReserved FL a stk) hrun.same m i (regs_uses hrun)
      rw [h] at hrel
      cases ht : vexec P FL (accReserved FL a stk) (ordReserved FL a stk) a' m (i.rename (S a.fn)) with
      | wrong =>
        refine ⟨_, Step.volWrong ?_⟩
        rw [vexec_renU, accReserved_rel hrun.same hstk, ordReserved_rel hrun.same hstk]; exact ht
      | ok p => rw [ht] at hrel; exact (hrel : False).elim
      | stuck => rw [ht] at hrel; exact (hrel : False).elim
    | callInt h1 h2 h3 h4 h4' h4'' h5 h6 =>
      have habi := regs_args hrun
      obtain ⟨ρ', h6'⟩ := argsIn_fwd hS h6
      refine ⟨_, Step.callInt (findDirect_fwd P (by rw [hrun.same.unit]; exact h1)) h2
        (by rw [argsFit_renF, renF_va, renF_plen, habi]; exact h3) (by rw [hrun.same.sp]; exact h4) (by rw [renF_va, renF_plen, habi]; exact h4')
        (by rw [renF_va, renF_plen, habi]; rw [hrun.same.sp]; exact h4'') (entry_fwd h5) (by rw [renF_va, renF_plen, habi]; exact h6')⟩
    | callFault h1 h2 h3 h4 =>
      have habi := regs_args hrun
      exact ⟨_, Step.callFault (findDirect_fwd P (by rw [hrun.same.unit]; exact h1)) h2
        (by rw [argsFit_renF, renF_va, renF_plen, habi]; exact h3) (by rw [renF_va, renF_plen, habi]; rw [hrun.same.sp]; exact h4)⟩
    | callBad h1 h3 =>
      have habi := regs_args hrun
      exact ⟨_, Step.callBad (findDirect_fwd P (by rw [hrun.same.unit]; exact h1)) (by rw [argsFit_renF, renF_va, renF_plen, habi]; exact h3)⟩
    | callVaBad h1 h2 h3 =>
      exact ⟨_, Step.callVaBad (findDirect_fwd P (by rw [hrun.same.unit]; exact h1)) (by rw [renF_va]; exact h2)
        (by rw [hrun.fn]; exact h3)⟩
    | @callExt _ f args ret is _ _ _ h0 h1 =>
      have habi := regs_args hrun
      have := Step.callExt (P := P.map (renU S)) (FL := FL) (O := .windows FL) (a := a') (args := args.map (Arg.rename (S a.fn)))
        (ret := ret.map fun p => (p.1, p.2.1, p.2.2.map (S a.fn))) (is := is.map (Mx.Instr.rename (S a.fn)))
        (t := term.rename (S a.fn)) (stk := stk') (m := m) h0 (by rw [findDirect_renU, hrun.same.unit, h1]; rfl)
      rw [habi, hrun.same.sp] at this
      exact ⟨_, this⟩
    | @callIndInt _ g args ret is _ _ _ sym u fn fr b ρ m' h0 h1 h2 h3 h4 h4' h4'' h5 h6 =>
      have habi := regs_argsInd hrun
      have hg := regs_uses hrun g (by simp [Mx.Instr.uses])
      obtain ⟨ρ', h6'⟩ := argsIn_fwd hS h6
      exact ⟨_, Step.callIndInt (by rw [symAt_renU, hg]; exact h0) (findDef_fwd P h1) h2
        (by rw [argsFit_renF, renF_va, renF_plen, habi]; exact h3) (by rw [hrun.same.sp]; exact h4) (by rw [renF_va, renF_plen, habi]; exact h4')
        (by rw [renF_va, renF_plen, habi]; rw [hrun.same.sp]; exact h4'') (entry_fwd h5) (by rw [renF_va, renF_plen, habi]; exact h6')⟩
    | @callIndFault _ g args ret is _ _ _ sym u fn fr h0 h1 h2 h3 h4 =>
      have habi := regs_argsInd hrun
      have hg := regs_uses hrun g (by simp [Mx.Instr.uses])
      exact ⟨_, Step.callIndFault (by rw [symAt_renU, hg]; exact h0) (findDef_fwd P h1) h2
        (by rw [argsFit_renF, renF_va, renF_plen, habi]; exact h3) (by rw [renF_va, renF_plen, habi]; rw [hrun.same.sp]; exact h4)⟩
    | @callIndBad _ g args ret is _ _ _ sym u fn h0 h1 h3 =>
      have habi := regs_argsInd hrun
      have hg := regs_uses hrun g (by simp [Mx.Instr.uses])
      exact ⟨_, Step.callIndBad (by rw [symAt_renU, hg]; exact h0) (findDef_fwd P h1)
        (by rw [argsFit_renF, renF_va, renF_plen, habi]; exact h3)⟩
    | @callIndExt _ g args ret is _ _ _ sym h0 h1 h2 h3 =>
      have habi := regs_argsInd hrun
      have hg := regs_uses hrun g (by simp [Mx.Instr.uses])
      have := Step.callIndExt (P := P.map (renU S)) (FL := FL) (O := .windows FL) (a := a') (g := S a.fn g)
        (args := args.map (Arg.rename (S a.fn))) (ret := ret.map fun p => (p.1, p.2.1, p.2.2.map (S a.fn)))
        (is := is.map (Mx.Instr.rename (S a.fn))) (t := term.rename (S a.fn)) (stk := stk') (m := m)
        (by rw [symAt_renU, hg]; exact h0) (by rw [findDef_renU, h1]; rfl) h2 (by rw [declFits_renU]; exact h3)
      rw [habi, hrun.same.sp] at this
      exact ⟨_, this⟩
    | @callIndWrong _ g args ret is _ _ _ h =>
      have hg := regs_uses hrun g (by simp [Mx.Instr.uses])
      refine ⟨_, Step.callIndWrong ?_⟩
      simp only [symAt_renU, hg, findDef_renU, Option.map_eq_none_iff, declFits_renU]
      exact h
    | @jmp _ e _ _ ρ b h =>
      obtain ⟨ρ', b', h'⟩ := edge_fwd hrun (by simp [Mx.Term.edges]) h
      exact ⟨_, Step.jmp h'⟩
    | @br _ w c x y e₁ e₂ _ _ v ρ b h1 h2 =>
      have h1' : readOp FL (ordReserved FL a' stk') a' m w (y.rename (S a.fn)) = .ok v := by
        rw [ordReserved_rel hrun.same hstk,
          readOp_rename FL _ hrun.same m w y (fun v hv => regs_term hrun v (by simp [Mx.Term.uses, hv]))]
        exact h1
      obtain ⟨ρ', b', h'⟩ := edge_fwd hrun (by split <;> simp [Mx.Term.edges]) h2
      have he : (if c.eval (low w (a.regs x)) (low w v) then e₁ else e₂).rename (S a.fn) =
          (if c.eval (low w (a.regs x)) (low w v) then e₁.rename (S a.fn) else e₂.rename (S a.fn)) := by
        split <;> rfl
      rw [he, ← regs_term hrun x (by simp [Mx.Term.uses])] at h'
      exact ⟨_, Step.br h1' h'⟩
    | @brWrong _ w c x y e₁ e₂ _ _ h1 =>
      refine ⟨_, Step.brWrong ?_⟩
      rw [ordReserved_rel hrun.same hstk,
        readOp_rename FL _ hrun.same m w y (fun v hv => regs_term hrun v (by simp [Mx.Term.uses, hv]))]
      exact h1
    | @retInt _ v _ _ c ret is t m' ρ h1 h2 =>
      cases hstk with
      | cons hf hstk' =>
        cases hf with
        | internal hs =>
          rw [show a.fn.rflt = a'.fn.rflt by simp [Mx.Func.rflt, hrun.same.sig], ← retVal_eq hrun] at h2
          obtain ⟨ρ', h2'⟩ := resultIn_fwd hs h2
          exact ⟨_, Step.retInt (by rw [hrun.same.sp, hrun.same.base]; exact h1) h2'⟩
    | @retOut _ v _ _ m' sn h0 h1 h2 h3 =>
      have := Step.retOut (P := P.map (renU S)) (FL := FL) (O := .windows FL) (a := a') (v := v.map fun p => (p.1, S a.fn p.2))
        (stk := stk') (m := m) (s := sn) ((notInternal_rel hstk).mpr h0)
        (fun hv => by rw [hrun.same.sig]; exact h1 (by cases v <;> simp_all))
        (by rw [hrun.same.sp, hrun.same.base]; exact h2)
        (by rw [snapAt_rel hstk, hrun.same.outSP, hrun.same.heap]; exact h3)
      rw [retVal_eq hrun, show a'.fn.rflt = a.fn.rflt by simp [Mx.Func.rflt, hrun.same.sig]] at this
      exact ⟨_, this⟩
    | retOutMissing h0 h1 h2 h3 =>
      exact ⟨_, Step.retOutMissing ((notInternal_rel hstk).mpr h0) (by rw [hrun.same.sig]; exact h1)
        (by rw [hrun.same.sp, hrun.same.base]; exact h2)
        (by rw [snapAt_rel hstk, hrun.same.outSP, hrun.same.heap]; exact h3)⟩
    | trap => exact ⟨_, Step.trap⟩
    | @dynAlloc _ d mk n is _ _ _ h1 h2 =>
      have hn := dynBytes_rel hrun (n := n) rfl
      exact ⟨_, Step.dynAlloc (a := a') (dst := S a.fn d) (mk := S a.fn mk) (by rw [hn]; exact h1)
        (by rw [hn, hrun.same.sp, hrun.same.frame]; exact h2)⟩
    | @alloca _ d n is _ _ _ h1 h2 =>
      have hn := dynBytes_rel hrun (n := n) rfl
      exact ⟨_, Step.alloca (a := a') (dst := S a.fn d) (by rw [hn]; exact h1)
        (by rw [hn, hrun.same.sp, hrun.same.frame]; exact h2)⟩
    | @dynFault _ i is _ _ _ n h0 h1 h2 =>
      have hn := dynBytes_rel hrun h0
      exact ⟨_, Step.dynFault (i := i.rename (S a.fn)) (by rw [Instr.dynSizeReg_rename, h0]; rfl)
        (by rw [hn]; exact h1) (by rw [hn, hrun.same.sp, hrun.same.frame]; exact h2)⟩
    | @dynWrong _ i is _ _ _ n h0 h1 =>
      have hn := dynBytes_rel hrun h0
      exact ⟨_, Step.dynWrong (i := i.rename (S a.fn)) (by rw [Instr.dynSizeReg_rename, h0]; rfl) (by rw [hn]; exact h1)⟩
    | @release _ mk is _ _ _ rest m' h1 h2 =>
      have hv := regs_uses hrun mk (by simp [Mx.Instr.uses])
      exact ⟨_, Step.release (a := a') (mk := S a.fn mk) (by rw [hv, hrun.same.dyn]; exact h1)
        (by rw [hv, hrun.same.sp]; exact h2)⟩
    | @releaseWrong _ mk is _ _ _ h1 =>
      have hv := regs_uses hrun mk (by simp [Mx.Instr.uses])
      exact ⟨_, Step.releaseWrong (a := a') (mk := S a.fn mk) (by rw [hv, hrun.same.dyn]; exact h1)⟩
  | wait hstk =>
    cases hs with
    | extRet h1 h2 h3 =>
      have h2' := h2
      rw [← envResp_rel P FL hstk] at h2'
      cases hstk with
      | cons hf hstk' =>
        cases hf with
        | pending hs =>
          obtain ⟨ρ', h3'⟩ := resultIn_fwd hs h3
          exact ⟨_, Step.extRet (by rw [hs.eret, resultFits_rename]; exact h1) h2' h3'⟩
    | callIn h1 h2 hv h3 h4 h5 h6 h7 h8 =>
      obtain ⟨ρ', h8'⟩ := argsIn_fwd hS h8
      exact ⟨_, Step.callIn (by rw [envResp_rel P FL hstk]; exact h1) (findByAddr_fwd P FL h2) hv
        (by rw [argsFit_renF]; exact h3) h4 (by rw [EnvSP_rel hstk]; exact h5) h6 (entry_fwd h7) h8'⟩
    | callInFault h1 h2 hv h3 h4 h5 h6 =>
      exact ⟨_, Step.callInFault (by rw [envResp_rel P FL hstk]; exact h1) (findByAddr_fwd P FL h2) hv
        (by rw [argsFit_renF]; exact h3) h4 (by rw [EnvSP_rel hstk]; exact h5) h6⟩
    | exit h1 => exact ⟨_, Step.exit (by rw [envResp_rel P FL hstk]; exact h1)⟩
    | abort h1 => exact ⟨_, Step.abort (by rw [envResp_rel P FL hstk]; exact h1)⟩
    | envIdle =>
      cases hstk with
      | cons hf hstk' => cases hf with | pending hs => exact ⟨_, Step.envIdle⟩
    | envStep h1 =>
      have h1' := h1
      rw [← envResp_rel P FL hstk] at h1'
      cases hstk with
      | cons hf hstk' => cases hf with | pending hs => exact ⟨_, Step.envStep h1'⟩
    | envBad h1 => exact ⟨_, Step.envBad (by rw [envWrong_rel P FL hstk]; exact h1)⟩
  | fault => cases hs
  | wrong => cases hs
  | envWrong => cases hs
  | halted => cases hs
  | trapped => cases hs

end VerifiedCC.Proof.Alloc
