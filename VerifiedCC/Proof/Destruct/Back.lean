/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Destruct.Edge

/-!
# Every step of the destructed units is matched

docs/design/SSA.md, section 4: from related states, a step of the
destructed units is matched by the original units, to related states
(`step_back`): by one step with the same label after the original's run
over the self-moves that destruction erased, or, for the moves of an
edge and the entry into a split block, by no original step with a
smaller index. Where the semantics chooses registers (a callee's, a
result's), the original chooses the destructed function's.
-/

namespace VerifiedCC.Proof.Destruct

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx VerifiedCC.Backend.X64.Destruct
open VerifiedCC.Proof.Alloc (Same ExecRel Upd)
open VerifiedCC.Bridge.Flat (frameBase FrameMem heapAfter)

variable (P : List Mx.Unit) (FL : Bridge.FlatLayout)

/-! ### Pieces -/

theorem abiArgs_agree {ρ' ρ : Regs} {args : List Arg} (h : ∀ x ∈ args, ρ' x.reg = ρ x.reg) :
    abiArgs ρ' args = abiArgs ρ args := by
  unfold abiArgs
  exact List.map_congr_left fun x hx => by rw [h x hx]

theorem call_args {f : Func} {g : SymRef} {args : List Arg} {ret : Option (Bits × Bool × Option VReg)} {r : List Mx.Instr}
    {term : Term} {l : IR.Label} {b : Block} (hpos : Pos f (.call g args ret :: r) term l b) {ρ' ρ : Regs}
    (hr : Agree f ρ' ρ) : abiArgs ρ' args = abiArgs ρ args :=
  abiArgs_agree fun x hx => hpos.uses hr x.reg (by simp [Mx.Instr.uses]; exact ⟨x, hx, rfl⟩)

theorem callInd_args {f : Func} {g : VReg} {args : List Arg} {ret : Option (Bits × Bool × Option VReg)} {r : List Mx.Instr}
    {term : Term} {l : IR.Label} {b : Block} (hpos : Pos f (.callInd g args ret :: r) term l b) {ρ' ρ : Regs}
    (hr : Agree f ρ' ρ) : abiArgs ρ' args = abiArgs ρ args :=
  abiArgs_agree fun x hx => hpos.uses hr x.reg (by simp [Mx.Instr.uses]; exact .inr ⟨x, hx, rfl⟩)

theorem callInd_target {f : Func} {g : VReg} {args : List Arg} {ret : Option (Bits × Bool × Option VReg)} {r : List Mx.Instr}
    {term : Term} {l : IR.Label} {b : Block} (hpos : Pos f (.callInd g args ret :: r) term l b) {ρ' ρ : Regs}
    (hr : Agree f ρ' ρ) : ρ' g = ρ g :=
  hpos.uses hr g (by simp [Mx.Instr.uses])

theorem findDirect_back {u₀ : Nat} {f : SymRef} {u : Nat} {fn' : Func}
    (h : findDirect (P.map Destruct.unit) u₀ f = some (u, fn')) :
    ∃ fn, findDirect P u₀ f = some (u, fn) ∧ fn' = func fn := by
  rw [findDirect_unit] at h
  cases hfd : findDirect P u₀ f with
  | none => rw [hfd] at h; cases h
  | some p =>
    rw [hfd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨p.2, rfl, rfl⟩

theorem findDef_back {s : C.Sym} {u : Nat} {fn' : Func} (h : findDef (P.map Destruct.unit) s = some (u, fn')) :
    ∃ fn, findDef P s = some (u, fn) ∧ fn' = func fn := by
  rw [findDef_unit] at h
  cases hfd : findDef P s with
  | none => rw [hfd] at h; cases h
  | some p =>
    rw [hfd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨p.2, rfl, rfl⟩

theorem findByAddr_back {fa : Nat} {u : Nat} {fn' : Func}
    (h : findByAddr (P.map Destruct.unit) FL fa = some (u, fn')) :
    ∃ fn, findByAddr P FL fa = some (u, fn) ∧ fn' = func fn := by
  rw [findByAddr_unit] at h
  cases hfd : findByAddr P FL fa with
  | none => rw [hfd] at h; cases h
  | some p =>
    rw [hfd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨p.2, rfl, rfl⟩

theorem fn_ok (hP : ∀ m ∈ P, m.Ok) {fn : Func} (h : ∃ m ∈ P, fn ∈ m.funcs) : fn.Ok := by
  obtain ⟨m, hm, hf⟩ := h
  exact (hP m hm).funcs fn hf

/-- The entry block of a destructed function. -/
theorem entry_back {fn : Func} (hok : fn.Ok) {b' : Block} (h : (func fn).block (func fn).entry = some b') :
    ∃ b, fn.block fn.entry = some b ∧ b' = dB fn fn.entry b := by
  obtain ⟨b, hb, _⟩ := hok.entry
  rw [func_entry, block_dB hb] at h
  cases h
  exact ⟨b, hb, rfl⟩

/-- The related states entering a function. -/
theorem sr_enter {u : Nat} {fn : Func} {fr : Bridge.FrameLayout} {B o : Nat} {ρ : Regs} {h : Bridge.Flat.Heap}
    {b : Block} (hok : fn.Ok) (hb : fn.block fn.entry = some b) {stk' stk : List Frame} {m : FMem}
    (hstk : StkRel stk' stk) :
    SR FL (idx fn b.term) (.run (enter u (func fn) fr B o ρ h) (dB fn fn.entry b).body (dB fn fn.entry b).term stk' m)
      (.run (enter u fn fr B o ρ h) b.body b.term stk m) :=
  .run (RunRel.body (a' := enter u (func fn) fr B o ρ h) (a := enter u fn fr B o ρ h)
    (same_ofFn rfl rfl rfl rfl rfl rfl rfl rfl rfl) rfl hok (agree_refl _ _) (Pos.start hb)) hstk

/-- `sr_enter`, at equal frame bases and heaps. -/
theorem sr_enter' {u : Nat} {fn : Func} {fr : Bridge.FrameLayout} {B' B o : Nat} {ρ : Regs} {h' h : Bridge.Flat.Heap}
    (hB : B' = B) (hh : h' = h)
    {b : Block} (hok : fn.Ok) (hb : fn.block fn.entry = some b) {stk' stk : List Frame} {m : FMem}
    (hstk : StkRel stk' stk) :
    SR FL (idx fn b.term) (.run (enter u (func fn) fr B' o ρ h') (dB fn fn.entry b).body (dB fn fn.entry b).term stk' m)
      (.run (enter u fn fr B o ρ h) b.body b.term stk m) := by
  subst hB hh; exact sr_enter FL hok hb hstk

/-- The suspended caller after a call. -/
theorem susp_call {a' a : Act} {i : Mx.Instr} {r : List Mx.Instr} {term : Term} {l : IR.Label} {b : Block}
    (hs : Same a' a) (hfn : a'.fn = func a.fn) (hok : a.fn.Ok) (hrg : Agree a.fn a'.regs a.regs)
    (hpos : Pos a.fn (i :: r) term l b) (ret : Option (Bits × Bool × Option VReg)) :
    SuspRel a' ret (dropSelf r ++ tailF a.fn term) (dT a.fn l term) a ret r term :=
  ⟨hs, hfn, hok, hrg, rfl, l, b, hpos.next, rfl, rfl⟩

theorem resultIn_agree {f : Func} {c' c : Act} (hr : Agree f c'.regs c.regs) {ρ' : Regs}
    {ret : Option (Bits × Bool × Option VReg)} {v : Option C.AbiVal} (h : ResultIn c'.regs ρ' ret v) :
    ∃ ρ, ResultIn c.regs ρ ret v ∧ Agree f ρ' ρ := by
  match ret, h with
  | none, h | some (_, _, none), h => cases h; exact ⟨c.regs, rfl, hr⟩
  | some (w, _, some r), h =>
    obtain ⟨y, rfl, hy⟩ := h
    exact ⟨c.regs.set r y, ⟨y, rfl, hy⟩, agree_set hr r y⟩

theorem resultIn_fwd {c' c : Act} {ρ : Regs} {ret : Option (Bits × Bool × Option VReg)} {v : Option C.AbiVal}
    (h : ResultIn c.regs ρ ret v) : ∃ ρ', ResultIn c'.regs ρ' ret v := by
  match ret, h with
  | none, _ | some (_, _, none), _ => exact ⟨c'.regs, rfl⟩
  | some (w, _, some r), h =>
    obtain ⟨y, _, hy⟩ := h
    exact ⟨c'.regs.set r y, y, rfl, hy⟩

/-- The resumed activations. -/
theorem sr_resume {c' c : Act} {ret' ret : Option (Bits × Bool × Option VReg)} {is' is : List Mx.Instr} {t' t : Term}
    (hs : SuspRel c' ret' is' t' c ret is t) {ρ' ρ : Regs} (hr : Agree c.fn ρ' ρ) (h' h : Bridge.Flat.Heap) (hh : h' = h)
    {stk' stk : List Frame} (hstk : StkRel stk' stk) (m : FMem) :
    ∃ n, SR FL n (.run { c' with regs := ρ', heap := h' } is' t' stk' m) (.run { c with regs := ρ, heap := h } is t stk m) := by
  obtain ⟨l, b, hpos, rfl, rfl⟩ := hs.pos
  exact ⟨_, .run (RunRel.body (a' := { c' with regs := ρ', heap := h' }) (a := { c with regs := ρ, heap := h }) ⟨hs.same.unit, hs.same.base, hs.same.frame, hs.same.outSP, hh, hs.same.slots,
    hs.same.sig, hs.same.va, hs.same.vaOut, hs.same.sp, hs.same.dyn, hs.same.tables⟩ hs.fn hs.ok hr hpos) hstk⟩

theorem retVal_agree {f : Func} {v : Option (Bits × VReg)} {l : IR.Label} {b : Block}
    (hpos : Pos f [] (.ret v) l b) {ρ' ρ : Regs} (hr : Agree f ρ' ρ) (fl : Bool) :
    (v.map fun (w, r) => abiOf fl w (low w (ρ' r))) = v.map fun (w, r) => abiOf fl w (low w (ρ r)) := by
  cases v with
  | none => rfl
  | some p =>
    rcases p with ⟨w, r⟩
    have := hpos.tuses hr r (by simp [Mx.Term.uses])
    simp [this]

theorem plus_one {s s1 : State} {l : Option C.Event} (h : Step P FL (.windows FL) s l s1) : Plus (Mx.lts P FL (.windows FL)) s l.toList s1 := by
  simpa using Plus.step (L := Mx.lts P FL (.windows FL)) h (Star.refl s1)

/-! ### Instructions -/

section
variable (hP : ∀ m ∈ P, m.Ok)
include hP

/-- **A destructed instruction's step is the original's.** -/
theorem back_instr {a' a : Act} {i : Mx.Instr} {r : List Mx.Instr} {term : Term} {l : IR.Label} {b : Block}
    {stk' stk : List Frame} {m : FMem} (hs : Same a' a) (hfn : a'.fn = func a.fn) (hok : a.fn.Ok)
    (hrg : Agree a.fn a'.regs a.regs) (hpos : Pos a.fn (i :: r) term l b) (hstk : StkRel stk' stk)
    {lb : Option C.Event} {t1 : State}
    (ht : Step (P.map Destruct.unit) FL (.windows FL) (.run a' (i :: (dropSelf r ++ tailF a.fn term)) (dT a.fn l term) stk' m) lb t1) :
    ∃ n s1, Step P FL (.windows FL) (.run a (i :: r) term stk m) lb s1 ∧ SR FL n t1 s1 := by
  cases ht with
  | @exec _ _ _ _ _ _ ρ' m' h hn =>
    rw [atomHit_agree FL hs (volByte_rel hs hstk) (hpos.uses hrg)] at hn
    rw [exec_unit, ordReserved_rel hs hstk] at h
    have hrel := exec_agree P FL (R := ordReserved FL a stk) hs m (hpos.uses hrg)
    rw [h] at hrel
    cases hsrc : exec P FL (ordReserved FL a stk) a m i with
    | ok p =>
      rcases p with ⟨ρ, m''⟩
      rw [hsrc] at hrel
      obtain ⟨rfl, hup⟩ := hrel
      exact ⟨_, _, Step.exec hsrc hn, .run (RunRel.body (same_with hs ρ' ρ) hfn hok (agree_upd hrg hup) hpos.next) hstk⟩
    | wrong => rw [hsrc] at hrel; exact (hrel : False).elim
    | stuck => rw [hsrc] at hrel; exact (hrel : False).elim
  | execWrong hh h =>
    rw [atomHit_agree FL hs (volByte_rel hs hstk) (hpos.uses hrg)] at hh
    rw [exec_unit, ordReserved_rel hs hstk] at h
    have hrel := exec_agree P FL (R := ordReserved FL a stk) hs m (hpos.uses hrg)
    rw [h] at hrel
    cases hsrc : exec P FL (ordReserved FL a stk) a m i with
    | ok p => rw [hsrc] at hrel; exact (hrel : False).elim
    | wrong => exact ⟨_, _, Step.execWrong hh hsrc, .wrong⟩
    | stuck => rw [hsrc] at hrel; exact (hrel : False).elim
  | @atomVol _ _ _ _ _ _ ev ρ' m' hh h =>
    rw [atomHit_agree FL hs (volByte_rel hs hstk) (hpos.uses hrg)] at hh
    rw [aexec_unit, accReserved_rel hs hstk] at h
    have hrel := aexec_agree P FL (R := accReserved FL a stk) hs m (hpos.uses hrg)
    rw [h] at hrel
    cases hsrc : aexec P FL (accReserved FL a stk) a m i with
    | ok p =>
      rcases p with ⟨ev', ρ, m''⟩
      rw [hsrc] at hrel
      obtain ⟨rfl, rfl, hup⟩ := hrel
      exact ⟨_, _, Step.atomVol hh hsrc, .run (RunRel.body (same_with hs ρ' ρ) hfn hok (agree_upd hrg hup) hpos.next) hstk⟩
    | wrong => rw [hsrc] at hrel; exact (hrel : False).elim
    | stuck => rw [hsrc] at hrel; exact (hrel : False).elim
  | atomVolWrong hh h =>
    rw [atomHit_agree FL hs (volByte_rel hs hstk) (hpos.uses hrg)] at hh
    rw [aexec_unit, accReserved_rel hs hstk] at h
    have hrel := aexec_agree P FL (R := accReserved FL a stk) hs m (hpos.uses hrg)
    rw [h] at hrel
    cases hsrc : aexec P FL (accReserved FL a stk) a m i with
    | ok p => rw [hsrc] at hrel; exact (hrel : False).elim
    | wrong => exact ⟨_, _, Step.atomVolWrong hh hsrc, .wrong⟩
    | stuck => rw [hsrc] at hrel; exact (hrel : False).elim
  | @vol _ _ _ _ _ _ ev ρ' m' h =>
    rw [vexec_unit, accReserved_rel hs hstk, ordReserved_rel hs hstk] at h
    have hrel := vexec_agree P FL (R := accReserved FL a stk) (Ro := ordReserved FL a stk) hs m (hpos.uses hrg)
    rw [h] at hrel
    cases hsrc : vexec P FL (accReserved FL a stk) (ordReserved FL a stk) a m i with
    | ok p =>
      rcases p with ⟨ev', ρ, m''⟩
      rw [hsrc] at hrel
      obtain ⟨rfl, rfl, hup⟩ := hrel
      exact ⟨_, _, Step.vol hsrc, .run (RunRel.body (same_with hs ρ' ρ) hfn hok (agree_upd hrg hup) hpos.next) hstk⟩
    | wrong => rw [hsrc] at hrel; exact (hrel : False).elim
    | stuck => rw [hsrc] at hrel; exact (hrel : False).elim
  | volWrong h =>
    rw [vexec_unit, accReserved_rel hs hstk, ordReserved_rel hs hstk] at h
    have hrel := vexec_agree P FL (R := accReserved FL a stk) (Ro := ordReserved FL a stk) hs m (hpos.uses hrg)
    rw [h] at hrel
    cases hsrc : vexec P FL (accReserved FL a stk) (ordReserved FL a stk) a m i with
    | ok p => rw [hsrc] at hrel; exact (hrel : False).elim
    | wrong => exact ⟨_, _, Step.volWrong hsrc, .wrong⟩
    | stuck => rw [hsrc] at hrel; exact (hrel : False).elim
  | @callInt _ f args ret _ _ _ _ u fn' fr b' ρ' m₁ h1 h2 h3 h4 h4' h4'' h5 h6 =>
    have habi := call_args hpos hrg
    rw [hs.unit] at h1
    obtain ⟨fn, hfd, rfl⟩ := findDirect_back P h1
    have hfok := fn_ok P hP (findDef_mem P hfd)
    obtain ⟨b0, hb0, rfl⟩ := entry_back hfok h5
    rw [habi] at h3 h4' h4'' h6 ⊢
    rw [hs.sp] at h4 h4''
    refine ⟨idx fn b0.term, _, Step.callInt hfd h2 h3 h4 h4' h4'' hb0 h6, ?_⟩
    exact sr_enter' FL (by rw [hs.sp]) hs.heap hfok hb0
      (.cons (.internal ((susp_call hs hfn hok hrg hpos ret).withVa _)) hstk)
  | callFault h1 h2 h3 h4 =>
    have habi := call_args hpos hrg
    rw [hs.unit] at h1
    obtain ⟨fn, hfd, rfl⟩ := findDirect_back P h1
    rw [habi] at h3 h4
    rw [hs.sp] at h4
    exact ⟨_, _, Step.callFault hfd h2 h3 h4, .fault⟩
  | callBad h1 h3 =>
    have habi := call_args hpos hrg
    rw [hs.unit] at h1
    obtain ⟨fn, hfd, rfl⟩ := findDirect_back P h1
    rw [habi] at h3
    exact ⟨_, _, Step.callBad hfd h3, .wrong⟩
  | callVaBad h1 h2 h3 =>
    rw [hs.unit] at h1
    obtain ⟨fn, hfd, rfl⟩ := findDirect_back P h1
    rw [hfn] at h3
    exact ⟨_, _, Step.callVaBad hfd h2 h3, .wrong⟩
  | @callExt _ f args ret _ _ _ _ h0 h1 =>
    rw [call_args hpos hrg]
    rw [hs.unit, findDirect_unit, Option.map_eq_none_iff] at h1
    refine ⟨0, .wait (.pending a ret r term :: stk) m a.sp a.heap, ?_, ?_⟩
    · rw [hs.sp]; exact Step.callExt h0 h1
    rw [hs.sp, hs.heap]
    exact .wait (.cons (.pending (susp_call hs hfn hok hrg hpos ret)) hstk)
  | @callIndInt _ g args ret _ _ _ _ sym u fn' fr b' ρ' m₁ h0 h1 h2 h3 h4 h4' h4'' h5 h6 =>
    have habi := callInd_args hpos hrg
    rw [symAt_unit, callInd_target hpos hrg] at h0
    obtain ⟨fn, hfd, rfl⟩ := findDef_back P h1
    have hfok := fn_ok P hP (findDef_mem P hfd)
    obtain ⟨b0, hb0, rfl⟩ := entry_back hfok h5
    rw [habi] at h3 h4' h4'' h6 ⊢
    rw [hs.sp] at h4 h4''
    refine ⟨idx fn b0.term, _, Step.callIndInt h0 hfd h2 h3 h4 h4' h4'' hb0 h6, ?_⟩
    exact sr_enter' FL (by rw [hs.sp]) hs.heap hfok hb0
      (.cons (.internal ((susp_call hs hfn hok hrg hpos ret).withVa _)) hstk)
  | callIndFault h0 h1 h2 h3 h4 =>
    have habi := callInd_args hpos hrg
    rw [symAt_unit, callInd_target hpos hrg] at h0
    obtain ⟨fn, hfd, rfl⟩ := findDef_back P h1
    rw [habi] at h3 h4
    rw [hs.sp] at h4
    exact ⟨_, _, Step.callIndFault h0 hfd h2 h3 h4, .fault⟩
  | callIndBad h0 h1 h3 =>
    have habi := callInd_args hpos hrg
    rw [symAt_unit, callInd_target hpos hrg] at h0
    obtain ⟨fn, hfd, rfl⟩ := findDef_back P h1
    rw [habi] at h3
    exact ⟨_, _, Step.callIndBad h0 hfd h3, .wrong⟩
  | @callIndExt _ g args ret _ _ _ _ sym h0 h1 h2 h3 =>
    rw [callInd_args hpos hrg]
    rw [symAt_unit, callInd_target hpos hrg] at h0
    rw [findDef_unit, Option.map_eq_none_iff] at h1
    rw [declFits_unit] at h3
    refine ⟨0, .wait (.pending a ret r term :: stk) m a.sp a.heap, ?_, ?_⟩
    · rw [hs.sp]; exact Step.callIndExt h0 h1 h2 h3
    rw [hs.sp, hs.heap]
    exact .wait (.cons (.pending (susp_call hs hfn hok hrg hpos ret)) hstk)
  | callIndWrong h =>
    simp only [symAt_unit, callInd_target hpos hrg, findDef_unit, Option.map_eq_none_iff, declFits_unit] at h
    exact ⟨_, _, Step.callIndWrong h, .wrong⟩
  | @dynAlloc _ d mk n _ _ _ _ h1 h2 =>
    have hn : dynBytes a' n = dynBytes a n := by
      unfold dynBytes; rw [hpos.uses hrg n (by simp [Mx.Instr.uses])]
    rw [hn] at h1 h2 ⊢
    rw [hs.sp, hs.frame] at h2
    rw [hs.sp]
    exact ⟨_, _, Step.dynAlloc h1 h2, .run (RunRel.body (Proof.Alloc.Same.push hs _ _ _ _) hfn hok
      (agree_set (agree_set hrg _ _) _ _) hpos.next) hstk⟩
  | @alloca _ d n _ _ _ _ h1 h2 =>
    have hn : dynBytes a' n = dynBytes a n := by
      unfold dynBytes; rw [hpos.uses hrg n (by simp [Mx.Instr.uses])]
    rw [hn] at h1 h2 ⊢
    rw [hs.sp, hs.frame] at h2
    rw [hs.sp]
    exact ⟨_, _, Step.alloca h1 h2, .run (RunRel.body (Proof.Alloc.Same.push hs _ _ _ _) hfn hok
      (agree_set hrg _ _) hpos.next) hstk⟩
  | @dynFault _ _ _ _ _ _ n h0 h1 h2 =>
    have hn : dynBytes a' n = dynBytes a n := by
      unfold dynBytes; rw [hpos.uses hrg n (Proof.Alloc.Instr.dynSizeReg_uses h0)]
    rw [hn] at h1 h2
    rw [hs.sp, hs.frame] at h2
    exact ⟨_, _, Step.dynFault h0 h1 h2, .fault⟩
  | @dynWrong _ _ _ _ _ _ n h0 h1 =>
    have hn : dynBytes a' n = dynBytes a n := by
      unfold dynBytes; rw [hpos.uses hrg n (Proof.Alloc.Instr.dynSizeReg_uses h0)]
    rw [hn] at h1
    exact ⟨_, _, Step.dynWrong h0 h1, .wrong⟩
  | @release _ mk _ _ _ _ rest m' h1 h2 =>
    have hv := hpos.uses hrg mk (by simp [Mx.Instr.uses])
    rw [hv, hs.dyn] at h1
    rw [hv, hs.sp] at h2
    rw [hv]
    exact ⟨_, _, Step.release h1 h2, .run (RunRel.body (Proof.Alloc.Same.release hs _ _) hfn hok hrg hpos.next) hstk⟩
  | @releaseWrong _ mk _ _ _ _ h1 =>
    rw [hpos.uses hrg mk (by simp [Mx.Instr.uses]), hs.dyn] at h1
    exact ⟨_, _, Step.releaseWrong h1, .wrong⟩

end

/-! ### Terminators -/

/-- Edge `j` of a branch, taken. -/
theorem br_edge {a' a : Act} {w : Bits} {c : Cond} {x : VReg} {y : Opnd} {e₁ e₂ : Edge} {l : IR.Label} {b : Block}
    {stk' stk : List Frame} {m : FMem} (hs : Same a' a) (hfn : a'.fn = func a.fn) (hok : a.fn.Ok)
    (hrg : Agree a.fn a'.regs a.regs) (hpos : Pos a.fn [] (.br w c x y e₁ e₂) l b) (hstk : StkRel stk' stk)
    {j : Nat} (hj : j < 2) (htk : Takes FL a stk m (.br w c x y e₁ e₂) (brEdge j e₁ e₂)) {ρ' : Regs} {b' : Block}
    (ht : takeEdge a' (if (emF a.fn (brEdge j e₁ e₂)).isEmpty then ⟨(brEdge j e₁ e₂).target, []⟩
      else ⟨splitLabel (splitBase a.fn) l j, []⟩) = some (ρ', b')) :
    ∃ n s1, SR FL n (.run { a' with regs := ρ' } b'.body b'.term stk' m) s1 ∧
      (Plus (Mx.lts P FL (.windows FL)) (.run a [] (.br w c x y e₁ e₂) stk m) [] s1 ∨
        (Star (Mx.lts P FL (.windows FL)) (.run a [] (.br w c x y e₁ e₂) stk m) [] s1 ∧ n < idx a.fn (.br w c x y e₁ e₂))) := by
  split at ht
  · rename_i hE
    have hseq : seqF a.fn (brEdge j e₁ e₂) = [] := by
      have : (emF a.fn (brEdge j e₁ e₂)).length = 0 := by simpa using hE
      rw [emF_length] at this
      exact List.eq_nil_of_length_eq_zero this
    obtain ⟨n, s1, hst, hr⟩ := edge_done P FL hs hfn hok hpos htk hrg (by rw [hseq]; rfl) hstk ht
    exact ⟨n, s1, hr, .inl (by simpa using plus_one P FL hst)⟩
  · rename_i hE
    rw [takeEdge_func hfn] at ht
    cases hb' : (func a.fn).block (splitLabel (splitBase a.fn) l j) with
    | none => rw [hb'] at ht; cases ht
    | some b'' =>
      rw [hb'] at ht
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at ht
      obtain ⟨rfl, rfl⟩ := ht
      obtain rfl := block_split hok hpos.blk hpos.eterm hj hb'
      refine ⟨_, _, .run (RunRel.edge (k := 0) (same_with hs _ a.regs) hfn hok hpos htk hrg (Nat.zero_le _) rfl) hstk,
        .inr ⟨Star.refl _, ?_⟩⟩
      simp only [idx, Nat.sub_zero]
      unfold brEdge
      split <;> omega

theorem takes_br {a : Act} {stk : List Frame} {m : FMem} {w : Bits} {c : Cond} {x : VReg} {y : Opnd} {e₁ e₂ : Edge}
    {v : BitVec 64} (h : readOp FL (ordReserved FL a stk) a m w y = .ok v) (j : Nat)
    (hj : j = if c.eval (low w (a.regs x)) (low w v) then 0 else 1) :
    Takes FL a stk m (.br w c x y e₁ e₂) (brEdge j e₁ e₂) :=
  ⟨v, h, by subst hj; unfold brEdge; split <;> simp⟩

theorem readOp_agree {f : Func} {a' a : Act} (hs : Same a' a) (hrg : Agree f a'.regs a.regs) (R : Nat → Bool)
    (m : FMem) (w : Bits) (y : Opnd) (hy : ∀ v ∈ y.vregs, v ≠ scratch f) : readOp FL R a' m w y = readOp FL R a m w y := by
  have := Alloc.readOp_rename (σ := id) FL R hs m w y (fun v hv => hrg v (hy v hv))
  rwa [rename_id_opnd] at this

/-- **A destructed terminator's step**, from the end of a block. -/
theorem back_term {a' a : Act} {term : Term} {l : IR.Label} {b : Block} {stk' stk : List Frame} {m : FMem}
    (hs : Same a' a) (hfn : a'.fn = func a.fn) (hok : a.fn.Ok) (hrg : Agree a.fn a'.regs a.regs)
    (hpos : Pos a.fn [] term l b) (hstk : StkRel stk' stk) {lb : Option C.Event} {t1 : State}
    (ht : Step (P.map Destruct.unit) FL (.windows FL) (.run a' (tailF a.fn term) (dT a.fn l term) stk' m) lb t1) :
    ∃ n s1, SR FL n t1 s1 ∧ (Plus (Mx.lts P FL (.windows FL)) (.run a [] term stk m) lb.toList s1 ∨
      (Star (Mx.lts P FL (.windows FL)) (.run a [] term stk m) lb.toList s1 ∧ n < idx a.fn term)) := by
  cases term with
  | jmp e =>
    rw [tailF_jmp, dT_jmp, ← List.drop_zero (l := emF a.fn e)] at ht
    exact edge_step P FL hs hfn hok hpos rfl hrg (Nat.zero_le _) rfl hstk ht
  | br w c x y e₁ e₂ =>
    rw [tailF_ne_jmp a.fn (by intro e h; cases h), dT_br] at ht
    have hy : ∀ v ∈ y.vregs, v ≠ scratch a.fn := fun v hv => hpos.treg (by simp [Mx.Term.vregs, hv])
    have hx : a'.regs x = a.regs x := hpos.tuses hrg x (by simp [Mx.Term.uses])
    cases ht with
    | @br _ _ _ _ _ _ _ _ _ v ρ' b' h1 h2 =>
      rw [ordReserved_rel hs hstk, readOp_agree FL hs hrg _ m w y hy] at h1
      rw [hx] at h2
      cases hc : c.eval (low w (a.regs x)) (low w v) with
      | true =>
        rw [hc] at h2
        exact br_edge P FL hs hfn hok hrg hpos hstk (j := 0) (by omega) (takes_br FL h1 0 (by simp [hc])) h2
      | false =>
        rw [hc] at h2
        exact br_edge P FL hs hfn hok hrg hpos hstk (j := 1) (by omega) (takes_br FL h1 1 (by simp [hc])) h2
    | brWrong h1 =>
      rw [ordReserved_rel hs hstk, readOp_agree FL hs hrg _ m w y hy] at h1
      exact ⟨_, _, .wrong, .inl (plus_one P FL (Step.brWrong h1))⟩
  | ret v =>
    rw [tailF_ne_jmp a.fn (by intro e h; cases h), dT_ret] at ht
    cases ht with
    | @retInt _ _ _ _ c' ret' is' t' m' ρ' h1 h2 =>
      rw [retVal_agree hpos hrg, show a'.fn.rflt = a.fn.rflt by simp [Mx.Func.rflt, hs.sig]] at h2
      rw [hs.sp, hs.base] at h1
      cases hstk with
      | cons hf hstk' =>
        cases hf with
        | internal hsus =>
          rw [hsus.eret] at h2
          obtain ⟨ρ, hρ, hag⟩ := resultIn_agree hsus.regs h2
          obtain ⟨n, hr⟩ := sr_resume FL (hsus.withVa 0) hag _ _ hs.heap hstk' m'
          exact ⟨n, _, hr, .inl (plus_one P FL (Step.retInt h1 hρ))⟩
    | retOut h0 h1 h2 h3 =>
      rw [retVal_agree hpos hrg, show a'.fn.rflt = a.fn.rflt by simp [Mx.Func.rflt, hs.sig], hs.outSP, hs.heap]
      rw [hs.sp, hs.base] at h2
      rw [hs.sig] at h1
      rw [hs.outSP, hs.heap, snapAt_rel hstk] at h3
      exact ⟨_, _, .wait hstk, .inl (plus_one P FL (Step.retOut ((notInternal_rel hstk).mp h0) h1 h2 h3))⟩
    | retOutMissing h0 h1 h2 h3 =>
      rw [hs.outSP, hs.heap]
      rw [hs.sp, hs.base] at h2
      rw [hs.sig] at h1
      rw [hs.outSP, hs.heap, snapAt_rel hstk] at h3
      exact ⟨_, _, .wait hstk, .inl (plus_one P FL (Step.retOutMissing ((notInternal_rel hstk).mp h0) h1 h2 h3))⟩
  | trap =>
    rw [tailF_ne_jmp a.fn (by intro e h; cases h), dT_trap] at ht
    cases ht with
    | trap => exact ⟨_, _, .trapped, .inl (plus_one P FL Step.trap)⟩

/-! ### The environment -/

section
variable (hP : ∀ m ∈ P, m.Ok)
include hP

theorem back_wait {stk' stk : List Frame} {m : FMem} {sp : Nat} {h : Bridge.Flat.Heap} (hstk : StkRel stk' stk)
    {lb : Option C.Event} {t1 : State} (ht : Step (P.map Destruct.unit) FL (.windows FL) (.wait stk' m sp h) lb t1) :
    ∃ n s1, Step P FL (.windows FL) (.wait stk m sp h) lb s1 ∧ SR FL n t1 s1 := by
  cases ht with
  | extRet h1 h2 h3 =>
    rw [envResp_rel FL P hstk] at h2
    cases hstk with
    | cons hf hstk' =>
      cases hf with
      | pending hs =>
        rw [hs.eret] at h1 h3
        obtain ⟨ρ, hρ, hag⟩ := resultIn_agree hs.regs h3
        obtain ⟨n, hr⟩ := sr_resume FL hs hag _ _ (congrArg (fun T => Bridge.Flat.heapDrop FL.stackLo T _) (chainBase_rel hstk' hs.same.base)) hstk' _
        exact ⟨n, _, Step.extRet h1 h2 hρ, hr⟩
  | callIn h1 h2 hv h3 h4 h5 h6 h7 h8 =>
    rw [envResp_rel FL P hstk] at h1
    rw [EnvSP_rel FL hstk] at h5
    obtain ⟨fn, hfd, rfl⟩ := findByAddr_back P FL h2
    have hfok := fn_ok P hP (findByAddr_mem P FL hfd)
    obtain ⟨b, hbe, rfl⟩ := entry_back hfok h7
    exact ⟨_, _, Step.callIn h1 hfd hv h3 h4 h5 h6 hbe h8, sr_enter FL hfok hbe hstk⟩
  | callInFault h1 h2 hv h3 h4 h5 h6 =>
    rw [envResp_rel FL P hstk] at h1
    rw [EnvSP_rel FL hstk] at h5
    obtain ⟨fn, hfd, rfl⟩ := findByAddr_back P FL h2
    exact ⟨_, _, Step.callInFault h1 hfd hv h3 h4 h5 h6, .fault⟩
  | exit h1 =>
    rw [envResp_rel FL P hstk] at h1
    exact ⟨_, _, Step.exit h1, .halted⟩
  | abort h1 =>
    rw [envResp_rel FL P hstk] at h1
    exact ⟨_, _, Step.abort h1, .halted⟩
  | envIdle =>
    cases hstk with
    | cons hf hstk' =>
      cases hf with
      | pending hs => exact ⟨_, _, Step.envIdle, .wait (.cons (.pending hs) hstk')⟩
  | envStep h1 =>
    rw [envResp_rel FL P hstk] at h1
    cases hstk with
    | cons hf hstk' =>
      cases hf with
      | pending hs => exact ⟨_, _, Step.envStep h1, .wait (.cons (.pending hs) hstk')⟩
  | envBad h1 =>
    rw [envWrong_rel FL P hstk] at h1
    exact ⟨_, _, Step.envBad h1, .envWrong⟩

/-! ### Every step -/

theorem step_body {a' a : Act} {code : List Mx.Instr} {term : Term} {l : IR.Label} {b : Block} {stk' stk : List Frame}
    {m : FMem} (hs : Same a' a) (hfn : a'.fn = func a.fn) (hok : a.fn.Ok) (hrg : Agree a.fn a'.regs a.regs)
    (hpos : Pos a.fn code term l b) (hstk : StkRel stk' stk) {lb : Option C.Event} {t1 : State}
    (ht : Step (P.map Destruct.unit) FL (.windows FL) (.run a' (dropSelf code ++ tailF a.fn term) (dT a.fn l term) stk' m) lb t1) :
    ∃ i' s1, SR FL i' t1 s1 ∧ (Plus (Mx.lts P FL (.windows FL)) (.run a code term stk m) lb.toList s1 ∨
      (Star (Mx.lts P FL (.windows FL)) (.run a code term stk m) lb.toList s1 ∧ i' < idx a.fn term)) := by
  obtain ⟨sl, rest, rfl, hsl, hd, hrest⟩ := split_self code
  have hstar := star_selfs P FL (a := a) (term := term) (stk := stk) (m := m) (rest := rest) hsl
  have hpos' := hpos.drop
  rw [hd] at ht
  rcases hrest with rfl | ⟨i0, r, rfl, hi0⟩
  · simp only [dropSelf, List.filter_nil, List.nil_append] at ht
    obtain ⟨n, s1, hr', hm⟩ := back_term P FL hs hfn hok hrg hpos' hstk ht
    refine ⟨n, s1, hr', ?_⟩
    rcases hm with hm | ⟨hm, hlt⟩
    · exact .inl (by simpa using hstar.trans_plus hm)
    · exact .inr ⟨by simpa using hstar.trans hm, hlt⟩
  · rw [dropSelf_cons_false hi0, List.cons_append] at ht
    obtain ⟨n, s1, hst, hr'⟩ := back_instr P FL hP hs hfn hok hrg hpos' hstk ht
    exact ⟨n, s1, hr', .inl (by simpa using hstar.trans_plus (plus_one P FL hst))⟩

/-- **Every step of the destructed units is matched** by the original
units: by at least one step with the same label, or by none with a
smaller index. -/
theorem step_back {i : Nat} {t s t1 : State} {lb : Option C.Event} (hr : SR FL i t s)
    (ht : Step (P.map Destruct.unit) FL (.windows FL) t lb t1) :
    ∃ i' s1, SR FL i' t1 s1 ∧ (Plus (Mx.lts P FL (.windows FL)) s lb.toList s1 ∨ (Star (Mx.lts P FL (.windows FL)) s lb.toList s1 ∧ i' < i)) := by
  cases hr with
  | run hrun hstk =>
    cases hrun with
    | body hs hfn hok hrg hpos => exact step_body P FL hP hs hfn hok hrg hpos hstk ht
    | edge hs hfn hok hpos htk h0 hk hregs =>
      exact edge_step P FL hs hfn hok hpos htk h0 hk hregs hstk ht
  | wait hstk =>
    obtain ⟨n, s1, hst, hr'⟩ := back_wait P FL hP hstk ht
    exact ⟨n, s1, hr', .inl (plus_one P FL hst)⟩
  | fault => cases ht
  | wrong => cases ht
  | envWrong => cases ht
  | halted => cases ht
  | trapped => cases ht

end

end VerifiedCC.Proof.Destruct
