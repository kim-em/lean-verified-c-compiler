/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Destruct.Back

/-!
# The destructed units step wherever the originals do

docs/design/SSA.md, section 4, for the simulation's `progress`. During an
edge the destructed units always step (a move, or the jump to the
target, which `Mx.Ok` gives). At a point of a block, after the original
has run over the erased self-moves, if the original steps then so do the
destructed units (`fwd_body`); in a waiting state likewise (`fwd_wait`).
-/

namespace VerifiedCC.Proof.Destruct

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Destruct
open VerifiedCC.Proof.Alloc (Same ExecRel Upd)
open VerifiedCC.Bridge.Flat (frameBase FrameMem heapAfter)

variable (P : List Mx.Unit) (FL : Bridge.FlatLayout)

theorem findDirect_fwd {u₀ : Nat} {f : SymRef} {u : Nat} {fn : Func} (h : findDirect P u₀ f = some (u, fn)) :
    findDirect (P.map Destruct.unit) u₀ f = some (u, func fn) := by
  rw [findDirect_unit, h]; rfl

theorem findDef_fwd {s : C.Sym} {u : Nat} {fn : Func} (h : findDef P s = some (u, fn)) :
    findDef (P.map Destruct.unit) s = some (u, func fn) := by
  rw [findDef_unit, h]; rfl

theorem findByAddr_fwd {fa : Nat} {u : Nat} {fn : Func} (h : findByAddr P FL fa = some (u, fn)) :
    findByAddr (P.map Destruct.unit) FL fa = some (u, func fn) := by
  rw [findByAddr_unit, h]; rfl

theorem entry_fwd {fn : Func} {b : Block} (h : fn.block fn.entry = some b) :
    (func fn).block (func fn).entry = some (dB fn fn.entry b) := by
  rw [func_entry, block_dB h]

/-- The jump to an edge's target. -/
theorem jmp_fwd {a' a : Act} {term : Term} {l : IR.Label} {b : Block} {e : Edge} (hfn : a'.fn = func a.fn)
    (hok : a.fn.Ok) (hpos : Pos a.fn [] term l b) (he : e ∈ term.edges) :
    ∃ ρ' b', takeEdge a' ⟨e.target, []⟩ = some (ρ', b') := by
  obtain ⟨bt, hbt, _⟩ := edge_target hok hpos.blk (hpos.eterm ▸ he)
  rw [takeEdge_func hfn, block_dB hbt]
  exact ⟨_, _, rfl⟩

/-- **At a point of a block, the destructed units step where the original
does.** -/
theorem fwd_body {a' a : Act} {code : List Mx.Instr} {term : Term} {l : IR.Label} {b : Block}
    {stk' stk : List Frame} {m : FMem} (hs : Same a' a) (hfn : a'.fn = func a.fn) (hok : a.fn.Ok)
    (hrg : Agree a.fn a'.regs a.regs) (hpos : Pos a.fn code term l b) (hstk : StkRel stk' stk)
    (hal : code = [] ∨ ∃ i r, code = i :: r ∧ isSelf i = false)
    {lb : Option C.Event} {s1 : State} (hst : Step P FL (.windows FL) (.run a code term stk m) lb s1) :
    ∃ l' t1, Step (P.map Destruct.unit) FL (.windows FL) (.run a' (dropSelf code ++ tailF a.fn term) (dT a.fn l term) stk' m) l' t1 := by
  rcases hal with rfl | ⟨i, r, rfl, hi⟩
  · -- The terminator.
    simp only [dropSelf, List.filter_nil, List.nil_append]
    cases term with
    | jmp e =>
      rw [tailF_jmp, dT_jmp]
      by_cases hE : (seqF a.fn e).length = 0
      · have hm : emF a.fn e = [] := List.eq_nil_of_length_eq_zero (by rw [emF_length]; exact hE)
        rw [hm]
        obtain ⟨ρ', b', h⟩ := jmp_fwd (e := e) hfn hok hpos (by simp [Mx.Term.edges])
        exact ⟨_, _, Step.jmp h⟩
      · have hlt : 0 < (seqF a.fn e).length := by omega
        rw [← List.drop_zero (l := emF a.fn e), emF_drop hlt]
        exact ⟨_, _, Step.exec (exec_mv _ FL _ a' m _ _)⟩
    | br w c x y e₁ e₂ =>
      rw [tailF_ne_jmp a.fn (by intro e h; cases h), dT_br]
      have hy : ∀ v ∈ y.vregs, v ≠ scratch a.fn := fun v hv => hpos.treg (by simp [Mx.Term.vregs, hv])
      have hx : a'.regs x = a.regs x := hpos.tuses hrg x (by simp [Mx.Term.uses])
      have hR : (ordReserved FL a' stk') = (ordReserved FL a stk) := by
        rw [ordReserved_rel hs hstk]
      cases hst with
      | @br _ _ _ _ _ _ _ _ _ v ρ bt h1 h2 =>
        have h1' : readOp FL (ordReserved FL a' stk') a' m w y = .ok v := by
          rw [hR, readOp_agree FL hs hrg _ m w y hy]; exact h1
        have hedge : ∀ j, j < 2 → ∃ ρ' b', takeEdge a' (if (emF a.fn (brEdge j e₁ e₂)).isEmpty
            then ⟨(brEdge j e₁ e₂).target, []⟩ else ⟨splitLabel (splitBase a.fn) l j, []⟩) = some (ρ', b') := by
          intro j hj
          split
          · exact jmp_fwd hfn hok hpos (by unfold brEdge; split <;> simp [Mx.Term.edges])
          · rename_i hE
            obtain ⟨b', hb'⟩ := block_split_some hpos.blk hpos.eterm hj (by simpa using hE)
            rw [takeEdge_func hfn, hb']
            exact ⟨_, _, rfl⟩
        cases hc : c.eval (low w (a.regs x)) (low w v) with
        | true =>
          obtain ⟨ρ', b', h⟩ := hedge 0 (by omega)
          refine ⟨_, _, Step.br h1' (ρ := ρ') (b := b') ?_⟩
          rw [hx, hc]; exact h
        | false =>
          obtain ⟨ρ', b', h⟩ := hedge 1 (by omega)
          refine ⟨_, _, Step.br h1' (ρ := ρ') (b := b') ?_⟩
          rw [hx, hc]; exact h
      | brWrong h1 =>
        refine ⟨_, _, Step.brWrong ?_⟩
        rw [hR, readOp_agree FL hs hrg _ m w y hy]; exact h1
    | ret v =>
      rw [tailF_ne_jmp a.fn (by intro e h; cases h), dT_ret]
      cases hst with
      | retInt h1 h2 =>
        cases hstk with
        | cons hf hstk' =>
          cases hf with
          | internal hsus =>
            rw [← retVal_agree hpos hrg, show a.fn.rflt = a'.fn.rflt by simp [Mx.Func.rflt, hs.sig]] at h2
            obtain ⟨ρ', h2'⟩ := resultIn_fwd (c' := _) h2
            refine ⟨_, _, Step.retInt (by rw [hs.sp, hs.base]; exact h1) (ρ := ρ') ?_⟩
            rw [hsus.eret]; exact h2'
      | retOut h0 h1 h2 h3 =>
        have := Step.retOut (P := P.map Destruct.unit) (FL := FL) (O := .windows FL) (a := a') (v := v) (stk := stk') (m := m)
          ((notInternal_rel hstk).mpr h0) (by rw [hs.sig]; exact h1) (by rw [hs.sp, hs.base]; exact h2)
          (by rw [snapAt_rel hstk, hs.outSP, hs.heap]; exact h3)
        exact ⟨_, _, this⟩
      | @retOutMissing _ _ y _ _ _ _ h0 h1 h2 h3 =>
        exact ⟨_, _, Step.retOutMissing (y := y) ((notInternal_rel hstk).mpr h0) (by rw [hs.sig]; exact h1)
          (by rw [hs.sp, hs.base]; exact h2) (by rw [snapAt_rel hstk, hs.outSP, hs.heap]; exact h3)⟩
    | trap =>
      rw [tailF_ne_jmp a.fn (by intro e h; cases h), dT_trap]
      exact ⟨_, _, Step.trap⟩
  · -- An instruction.
    rw [dropSelf_cons_false hi, List.cons_append]
    have hR : (ordReserved FL a' stk') = (ordReserved FL a stk) := by
      rw [ordReserved_rel hs hstk]
    have hV : (accReserved FL a' stk') = (accReserved FL a stk) := by
      rw [accReserved_rel hs hstk]
    cases hst with
    | exec h hn =>
      have hrel := exec_agree P FL (R := ordReserved FL a stk) hs m (hpos.uses hrg)
      rw [h] at hrel
      cases ht : exec P FL (ordReserved FL a stk) a' m i with
      | ok p =>
        rcases p with ⟨ρ', m''⟩
        refine ⟨_, _, Step.exec (ρ := ρ') (m' := m'') ?_
          (by rw [atomHit_agree FL hs (volByte_rel hs hstk) (hpos.uses hrg)]; exact hn)⟩
        rw [exec_unit, hR]; exact ht
      | wrong => rw [ht] at hrel; exact (hrel : False).elim
      | stuck => rw [ht] at hrel; exact (hrel : False).elim
    | execWrong hh h =>
      have hrel := exec_agree P FL (R := ordReserved FL a stk) hs m (hpos.uses hrg)
      rw [h] at hrel
      cases ht : exec P FL (ordReserved FL a stk) a' m i with
      | wrong =>
        refine ⟨_, _, Step.execWrong (by rw [atomHit_agree FL hs (volByte_rel hs hstk) (hpos.uses hrg)]; exact hh) ?_⟩
        rw [exec_unit, hR]; exact ht
      | ok p => rw [ht] at hrel; exact (hrel : False).elim
      | stuck => rw [ht] at hrel; exact (hrel : False).elim
    | atomVol hh h =>
      have hrel := aexec_agree P FL (R := accReserved FL a stk) hs m (hpos.uses hrg)
      rw [h] at hrel
      cases ht : aexec P FL (accReserved FL a stk) a' m i with
      | ok p =>
        rcases p with ⟨ev', ρ', m''⟩
        refine ⟨_, _, Step.atomVol (ev := ev') (ρ := ρ') (m' := m'')
          (by rw [atomHit_agree FL hs (volByte_rel hs hstk) (hpos.uses hrg)]; exact hh) ?_⟩
        rw [aexec_unit, hV]; exact ht
      | wrong => rw [ht] at hrel; exact (hrel : False).elim
      | stuck => rw [ht] at hrel; exact (hrel : False).elim
    | atomVolWrong hh h =>
      have hrel := aexec_agree P FL (R := accReserved FL a stk) hs m (hpos.uses hrg)
      rw [h] at hrel
      cases ht : aexec P FL (accReserved FL a stk) a' m i with
      | wrong =>
        refine ⟨_, _, Step.atomVolWrong (by rw [atomHit_agree FL hs (volByte_rel hs hstk) (hpos.uses hrg)]; exact hh) ?_⟩
        rw [aexec_unit, hV]; exact ht
      | ok p => rw [ht] at hrel; exact (hrel : False).elim
      | stuck => rw [ht] at hrel; exact (hrel : False).elim
    | vol h =>
      have hrel := vexec_agree P FL (R := accReserved FL a stk) (Ro := ordReserved FL a stk) hs m (hpos.uses hrg)
      rw [h] at hrel
      cases ht : vexec P FL (accReserved FL a stk) (ordReserved FL a stk) a' m i with
      | ok p =>
        rcases p with ⟨ev', ρ', m''⟩
        refine ⟨_, _, Step.vol (ev := ev') (ρ := ρ') (m' := m'') ?_⟩
        rw [vexec_unit, hV, hR]; exact ht
      | wrong => rw [ht] at hrel; exact (hrel : False).elim
      | stuck => rw [ht] at hrel; exact (hrel : False).elim
    | volWrong h =>
      have hrel := vexec_agree P FL (R := accReserved FL a stk) (Ro := ordReserved FL a stk) hs m (hpos.uses hrg)
      rw [h] at hrel
      cases ht : vexec P FL (accReserved FL a stk) (ordReserved FL a stk) a' m i with
      | wrong =>
        refine ⟨_, _, Step.volWrong ?_⟩
        rw [vexec_unit, hV, hR]; exact ht
      | ok p => rw [ht] at hrel; exact (hrel : False).elim
      | stuck => rw [ht] at hrel; exact (hrel : False).elim
    | callInt h1 h2 h3 h4 h4' h4'' h5 h6 =>
      have habi := call_args hpos hrg
      exact ⟨_, _, Step.callInt (findDirect_fwd P (by rw [hs.unit]; exact h1)) h2
        (by rw [habi]; exact h3) (by rw [hs.sp]; exact h4) (by rw [habi]; exact h4') (by rw [habi, hs.sp]; exact h4'')
        (entry_fwd h5) (by rw [habi]; exact h6)⟩
    | callFault h1 h2 h3 h4 =>
      have habi := call_args hpos hrg
      exact ⟨_, _, Step.callFault (findDirect_fwd P (by rw [hs.unit]; exact h1)) h2
        (by rw [habi]; exact h3) (by rw [hs.sp, habi]; exact h4)⟩
    | callBad h1 h3 =>
      have habi := call_args hpos hrg
      exact ⟨_, _, Step.callBad (findDirect_fwd P (by rw [hs.unit]; exact h1)) (by rw [habi]; exact h3)⟩
    | callVaBad h1 h2 h3 =>
      exact ⟨_, _, Step.callVaBad (findDirect_fwd P (by rw [hs.unit]; exact h1)) h2 (by rw [hfn]; exact h3)⟩
    | callExt h0 h1 =>
      exact ⟨_, _, Step.callExt h0 (by rw [findDirect_unit, hs.unit, h1]; rfl)⟩
    | callIndInt h0 h1 h2 h3 h4 h4' h4'' h5 h6 =>
      have habi := callInd_args hpos hrg
      exact ⟨_, _, Step.callIndInt (by rw [symAt_unit, callInd_target hpos hrg]; exact h0) (findDef_fwd P h1) h2
        (by rw [habi]; exact h3) (by rw [hs.sp]; exact h4) (by rw [habi]; exact h4') (by rw [habi, hs.sp]; exact h4'')
        (entry_fwd h5) (by rw [habi]; exact h6)⟩
    | callIndFault h0 h1 h2 h3 h4 =>
      have habi := callInd_args hpos hrg
      exact ⟨_, _, Step.callIndFault (by rw [symAt_unit, callInd_target hpos hrg]; exact h0) (findDef_fwd P h1) h2
        (by rw [habi]; exact h3) (by rw [hs.sp, habi]; exact h4)⟩
    | callIndBad h0 h1 h3 =>
      have habi := callInd_args hpos hrg
      exact ⟨_, _, Step.callIndBad (by rw [symAt_unit, callInd_target hpos hrg]; exact h0) (findDef_fwd P h1)
        (by rw [habi]; exact h3)⟩
    | callIndExt h0 h1 h2 h3 =>
      exact ⟨_, _, Step.callIndExt (by rw [symAt_unit, callInd_target hpos hrg]; exact h0)
        (by rw [findDef_unit, h1]; rfl) h2 (by rw [declFits_unit]; exact h3)⟩
    | callIndWrong h =>
      refine ⟨_, _, Step.callIndWrong ?_⟩
      simp only [symAt_unit, callInd_target hpos hrg, findDef_unit, Option.map_eq_none_iff, declFits_unit]
      exact h
    | @dynAlloc _ d mk n _ _ _ _ h1 h2 =>
      have hn : dynBytes a' n = dynBytes a n := by
        unfold dynBytes; rw [hpos.uses hrg n (by simp [Mx.Instr.uses])]
      exact ⟨_, _, Step.dynAlloc (a := a') (by rw [hn]; exact h1) (by rw [hn, hs.sp, hs.frame]; exact h2)⟩
    | @alloca _ d n _ _ _ _ h1 h2 =>
      have hn : dynBytes a' n = dynBytes a n := by
        unfold dynBytes; rw [hpos.uses hrg n (by simp [Mx.Instr.uses])]
      exact ⟨_, _, Step.alloca (a := a') (by rw [hn]; exact h1) (by rw [hn, hs.sp, hs.frame]; exact h2)⟩
    | @dynFault _ _ _ _ _ _ n h0 h1 h2 =>
      have hn : dynBytes a' n = dynBytes a n := by
        unfold dynBytes; rw [hpos.uses hrg n (Proof.Alloc.Instr.dynSizeReg_uses h0)]
      exact ⟨_, _, Step.dynFault (a := a') h0 (by rw [hn]; exact h1) (by rw [hn, hs.sp, hs.frame]; exact h2)⟩
    | @dynWrong _ _ _ _ _ _ n h0 h1 =>
      have hn : dynBytes a' n = dynBytes a n := by
        unfold dynBytes; rw [hpos.uses hrg n (Proof.Alloc.Instr.dynSizeReg_uses h0)]
      exact ⟨_, _, Step.dynWrong (a := a') h0 (by rw [hn]; exact h1)⟩
    | @release _ mk _ _ _ _ rest m' h1 h2 =>
      have hv := hpos.uses hrg mk (by simp [Mx.Instr.uses])
      exact ⟨_, _, Step.release (a := a') (by rw [hv, hs.dyn]; exact h1) (by rw [hv, hs.sp]; exact h2)⟩
    | @releaseWrong _ mk _ _ _ _ h1 =>
      have hv := hpos.uses hrg mk (by simp [Mx.Instr.uses])
      exact ⟨_, _, Step.releaseWrong (a := a') (by rw [hv, hs.dyn]; exact h1)⟩

/-- **In a waiting state, the destructed units step where the original
does.** -/
theorem fwd_wait {stk' stk : List Frame} {m : FMem} {sp : Nat} {h : Bridge.Flat.Heap} (hstk : StkRel stk' stk)
    {lb : Option C.Event} {s1 : State} (hst : Step P FL (.windows FL) (.wait stk m sp h) lb s1) :
    ∃ l' t1, Step (P.map Destruct.unit) FL (.windows FL) (.wait stk' m sp h) l' t1 := by
  cases hst with
  | extRet h1 h2 h3 =>
    have h2' := h2
    rw [← envResp_rel FL P hstk] at h2'
    cases hstk with
    | cons hf hstk' =>
      cases hf with
      | pending hs =>
        obtain ⟨ρ', h3'⟩ := resultIn_fwd (c' := _) h3
        exact ⟨_, _, Step.extRet (by rw [hs.eret]; exact h1) h2' (by rw [hs.eret]; exact h3')⟩
  | callIn h1 h2 hv h3 h4 h5 h6 h7 h8 =>
    exact ⟨_, _, Step.callIn (by rw [envResp_rel FL P hstk]; exact h1) (findByAddr_fwd P FL h2) hv h3 h4
      (by rw [EnvSP_rel FL hstk]; exact h5) h6 (entry_fwd h7) h8⟩
  | callInFault h1 h2 hv h3 h4 h5 h6 =>
    exact ⟨_, _, Step.callInFault (by rw [envResp_rel FL P hstk]; exact h1) (findByAddr_fwd P FL h2) hv h3 h4
      (by rw [EnvSP_rel FL hstk]; exact h5) h6⟩
  | @exit _ _ _ _ st _ _ h1 => exact ⟨_, _, Step.exit (s := st) (by rw [envResp_rel FL P hstk]; exact h1)⟩
  | abort h1 => exact ⟨_, _, Step.abort (by rw [envResp_rel FL P hstk]; exact h1)⟩
  | envIdle =>
    cases hstk with
    | cons hf hstk' => cases hf with | pending hs => exact ⟨_, _, Step.envIdle⟩
  | envStep h1 =>
    have h1' := h1
    rw [← envResp_rel FL P hstk] at h1'
    cases hstk with
    | cons hf hstk' => cases hf with | pending hs => exact ⟨_, _, Step.envStep h1'⟩
  | envBad h1 => exact ⟨_, _, Step.envBad (by rw [envWrong_rel FL P hstk]; exact h1)⟩

/-- During an edge, the destructed units step. -/
theorem fwd_edge {a' a : Act} {term : Term} {l : IR.Label} {b : Block} {e : Edge} {k : Nat} {stk' stk : List Frame}
    {m : FMem} (hfn : a'.fn = func a.fn) (hok : a.fn.Ok) (hpos : Pos a.fn [] term l b) (htk : Takes FL a stk m term e) :
    ∃ l' t1, Step (P.map Destruct.unit) FL (.windows FL) (.run a' ((emF a.fn e).drop k) (.jmp ⟨e.target, []⟩) stk' m) l' t1 := by
  rcases Nat.lt_or_ge k (seqF a.fn e).length with hlt | hge
  · rw [emF_drop hlt]
    exact ⟨_, _, Step.exec (exec_mv _ FL _ a' m _ _)⟩
  · rw [List.drop_eq_nil_of_le (by rw [emF_length]; exact hge)]
    obtain ⟨ρ', b', h⟩ := jmp_fwd hfn hok hpos (takes_mem FL htk)
    exact ⟨_, _, Step.jmp h⟩

end VerifiedCC.Proof.Destruct
