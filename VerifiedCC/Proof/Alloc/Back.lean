/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Alloc.Steps

/-!
# Every step of the renamed units is a step of the originals

docs/design/SSA.md, section 5.5 (A3): from related states, each step of
the renamed units is matched by one step of the original units with the
same label, to related states (`step_back`). Where the semantics chooses
the callee's registers (`ArgsIn`), the original chooses `ρ' ∘ σ`.
-/

namespace VerifiedCC.Proof.Alloc

open VerifiedCC.IR VerifiedCC.Sem VerifiedCC.Backend.X64 VerifiedCC.Backend.X64.Mx
open VerifiedCC.Bridge.Flat (frameBase FrameMem heapAfter)

variable {S : Func → VReg → VReg} (P : List Mx.Unit) (FL : Bridge.FlatLayout)

theorem code_cons {f : Mx.Instr → Mx.Instr} {i' : Mx.Instr} {is' code : List Mx.Instr}
    (h : i' :: is' = code.map f) : ∃ i is, code = i :: is ∧ i' = f i ∧ is' = is.map f := by
  cases code with
  | nil => cases h
  | cons i is => simp only [List.map_cons, List.cons.injEq] at h; exact ⟨i, is, rfl, h.1, h.2⟩

theorem code_nil {f : Mx.Instr → Mx.Instr} {code : List Mx.Instr} (h : [] = code.map f) : code = [] := by
  cases code with
  | nil => rfl
  | cons i is => cases h

section
variable {a' a : Act} {code : List Mx.Instr} {term' term : Mx.Term} {stk' stk : List Frame} {m : FMem}

theorem back_exec (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {i' : Mx.Instr} {is' : List Mx.Instr}
    {ρ' : Regs} {m' : FMem} (hrun : RunRel S a' (i' :: is') term' a code term) (hstk : StkRel S stk' stk)
    (hex : exec (P.map (renU S)) FL (ordReserved FL a' stk') a' m i' = .ok (ρ', m'))
    (hn : atomHit FL a' stk' i' = false) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S (.run { a' with regs := ρ' } is' term' stk' m') s1 := by
  obtain ⟨i, is, rfl, rfl, rfl⟩ := code_cons hrun.ecode
  obtain ⟨l, b, pre, hb, hbody, rfl⟩ := hrun.pos
  rw [atomHit_rename FL hrun.same (volByte_rel hrun.same hstk) i (regs_uses hrun)] at hn
  rw [exec_renU, ordReserved_rel hrun.same hstk] at hex
  have hrel := exec_rename P FL (ordReserved FL a stk) hrun.same m i (regs_uses hrun)
    (defs_inj (hS a.fn) hb hbody)
  rw [hex] at hrel
  cases hsrc : exec P FL (ordReserved FL a stk) a m i with
  | ok p =>
    rcases p with ⟨ρ, m''⟩
    rw [hsrc] at hrel
    obtain ⟨rfl, hup⟩ := hrel
    exact ⟨_, Step.exec hsrc hn, .run ⟨hrun.same.with _ _, hrun.fn, ⟨l, b, pre ++ [i], hb, by simp [hbody], rfl⟩,
      rfl, hrun.eterm, after_exec (hS a.fn) hb hbody hrun.regs hup (exec_copy hsrc)⟩ hstk⟩
  | wrong => rw [hsrc] at hrel; exact (hrel : False).elim
  | stuck => rw [hsrc] at hrel; exact (hrel : False).elim

theorem back_execWrong (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {i' : Mx.Instr} {is' : List Mx.Instr}
    (hrun : RunRel S a' (i' :: is') term' a code term) (hstk : StkRel S stk' stk)
    (hh : atomHit FL a' stk' i' = false)
    (hex : exec (P.map (renU S)) FL (ordReserved FL a' stk') a' m i' = .wrong) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S .wrong s1 := by
  obtain ⟨i, is, rfl, rfl, rfl⟩ := code_cons hrun.ecode
  obtain ⟨l, b, pre, hb, hbody, rfl⟩ := hrun.pos
  rw [atomHit_rename FL hrun.same (volByte_rel hrun.same hstk) i (regs_uses hrun)] at hh
  rw [exec_renU, ordReserved_rel hrun.same hstk] at hex
  have hrel := exec_rename P FL (ordReserved FL a stk) hrun.same m i (regs_uses hrun)
    (defs_inj (hS a.fn) hb hbody)
  rw [hex] at hrel
  cases hsrc : exec P FL (ordReserved FL a stk) a m i with
  | ok p => rw [hsrc] at hrel; exact (hrel : False).elim
  | wrong => exact ⟨_, Step.execWrong hh hsrc, .wrong⟩
  | stuck => rw [hsrc] at hrel; exact (hrel : False).elim

/-- A renamed volatile access is the original's, with its event. -/
theorem back_vol (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {i' : Mx.Instr} {is' : List Mx.Instr}
    {ev : C.Event} {ρ' : Regs} {m' : FMem} (hrun : RunRel S a' (i' :: is') term' a code term) (hstk : StkRel S stk' stk)
    (hex : vexec (P.map (renU S)) FL (accReserved FL a' stk') (ordReserved FL a' stk') a' m i' = .ok (ev, ρ', m')) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) (some ev) s1 ∧
      SR S (.run { a' with regs := ρ' } is' term' stk' m') s1 := by
  obtain ⟨i, is, rfl, rfl, rfl⟩ := code_cons hrun.ecode
  obtain ⟨l, b, pre, hb, hbody, rfl⟩ := hrun.pos
  rw [vexec_renU, accReserved_rel hrun.same hstk, ordReserved_rel hrun.same hstk] at hex
  have hrel := vexec_rename P FL (accReserved FL a stk) (ordReserved FL a stk) hrun.same m i (regs_uses hrun)
  rw [hex] at hrel
  cases hsrc : vexec P FL (accReserved FL a stk) (ordReserved FL a stk) a m i with
  | ok p =>
    rcases p with ⟨ev₀, ρ, m''⟩
    rw [hsrc] at hrel
    obtain ⟨rfl, rfl, hup⟩ := hrel
    refine ⟨_, Step.vol hsrc, .run ⟨hrun.same.with _ _, hrun.fn, ⟨l, b, pre ++ [i], hb, by simp [hbody], rfl⟩,
      rfl, hrun.eterm, after_exec (hS a.fn) hb hbody hrun.regs hup ?_⟩ hstk⟩
    intro d s hc
    rw [Instr.copy_some hc] at hsrc
    simp [vexec] at hsrc
  | wrong => rw [hsrc] at hrel; exact (hrel : False).elim
  | stuck => rw [hsrc] at hrel; exact (hrel : False).elim

theorem back_volWrong {i' : Mx.Instr} {is' : List Mx.Instr}
    (hrun : RunRel S a' (i' :: is') term' a code term) (hstk : StkRel S stk' stk)
    (hex : vexec (P.map (renU S)) FL (accReserved FL a' stk') (ordReserved FL a' stk') a' m i' = .wrong) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S .wrong s1 := by
  obtain ⟨i, is, rfl, rfl, rfl⟩ := code_cons hrun.ecode
  rw [vexec_renU, accReserved_rel hrun.same hstk, ordReserved_rel hrun.same hstk] at hex
  have hrel := vexec_rename P FL (accReserved FL a stk) (ordReserved FL a stk) hrun.same m i (regs_uses hrun)
  rw [hex] at hrel
  cases hsrc : vexec P FL (accReserved FL a stk) (ordReserved FL a stk) a m i with
  | ok p => rw [hsrc] at hrel; exact (hrel : False).elim
  | wrong => exact ⟨_, Step.volWrong hsrc, .wrong⟩
  | stuck => rw [hsrc] at hrel; exact (hrel : False).elim

/-- A renamed atomic access that hits a volatile byte is the original's,
with its event. -/
theorem back_atomVol (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {i' : Mx.Instr} {is' : List Mx.Instr}
    {ev : C.Event} {ρ' : Regs} {m' : FMem} (hrun : RunRel S a' (i' :: is') term' a code term) (hstk : StkRel S stk' stk)
    (hh : atomHit FL a' stk' i' = true)
    (hex : aexec (P.map (renU S)) FL (accReserved FL a' stk') a' m i' = .ok (ev, ρ', m')) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) (some ev) s1 ∧
      SR S (.run { a' with regs := ρ' } is' term' stk' m') s1 := by
  obtain ⟨i, is, rfl, rfl, rfl⟩ := code_cons hrun.ecode
  obtain ⟨l, b, pre, hb, hbody, rfl⟩ := hrun.pos
  rw [atomHit_rename FL hrun.same (volByte_rel hrun.same hstk) i (regs_uses hrun)] at hh
  rw [aexec_renU, accReserved_rel hrun.same hstk] at hex
  have hrel := aexec_rename P FL (accReserved FL a stk) hrun.same m i (regs_uses hrun)
  rw [hex] at hrel
  cases hsrc : aexec P FL (accReserved FL a stk) a m i with
  | ok p =>
    rcases p with ⟨ev₀, ρ, m''⟩
    rw [hsrc] at hrel
    obtain ⟨rfl, rfl, hup⟩ := hrel
    refine ⟨_, Step.atomVol hh hsrc, .run ⟨hrun.same.with _ _, hrun.fn, ⟨l, b, pre ++ [i], hb, by simp [hbody], rfl⟩,
      rfl, hrun.eterm, after_exec (hS a.fn) hb hbody hrun.regs hup ?_⟩ hstk⟩
    intro d s hc
    rw [Instr.copy_some hc] at hsrc
    simp [aexec] at hsrc
  | wrong => rw [hsrc] at hrel; exact (hrel : False).elim
  | stuck => rw [hsrc] at hrel; exact (hrel : False).elim

theorem back_atomVolWrong {i' : Mx.Instr} {is' : List Mx.Instr}
    (hrun : RunRel S a' (i' :: is') term' a code term) (hstk : StkRel S stk' stk)
    (hh : atomHit FL a' stk' i' = true)
    (hex : aexec (P.map (renU S)) FL (accReserved FL a' stk') a' m i' = .wrong) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S .wrong s1 := by
  obtain ⟨i, is, rfl, rfl, rfl⟩ := code_cons hrun.ecode
  rw [atomHit_rename FL hrun.same (volByte_rel hrun.same hstk) i (regs_uses hrun)] at hh
  rw [aexec_renU, accReserved_rel hrun.same hstk] at hex
  have hrel := aexec_rename P FL (accReserved FL a stk) hrun.same m i (regs_uses hrun)
  rw [hex] at hrel
  cases hsrc : aexec P FL (accReserved FL a stk) a m i with
  | ok p => rw [hsrc] at hrel; exact (hrel : False).elim
  | wrong => exact ⟨_, Step.atomVolWrong hh hsrc, .wrong⟩
  | stuck => rw [hsrc] at hrel; exact (hrel : False).elim

/-- The callee of a renamed direct call is the renamed callee. -/
theorem findDirect_back {u₀ : Nat} {f : SymRef} {u : Nat} {fn' : Func}
    (h : findDirect (P.map (renU S)) u₀ f = some (u, fn')) :
    ∃ fn, findDirect P u₀ f = some (u, fn) ∧ fn' = renF S fn := by
  rw [findDirect_renU] at h
  cases hfd : findDirect P u₀ f with
  | none => rw [hfd] at h; cases h
  | some p =>
    rw [hfd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨p.2, rfl, rfl⟩

theorem findDef_back {s : C.Sym} {u : Nat} {fn' : Func} (h : findDef (P.map (renU S)) s = some (u, fn')) :
    ∃ fn, findDef P s = some (u, fn) ∧ fn' = renF S fn := by
  rw [findDef_renU] at h
  cases hfd : findDef P s with
  | none => rw [hfd] at h; cases h
  | some p =>
    rw [hfd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨p.2, rfl, rfl⟩

theorem findByAddr_back {fa : Nat} {u : Nat} {fn' : Func} (h : findByAddr (P.map (renU S)) FL fa = some (u, fn')) :
    ∃ fn, findByAddr P FL fa = some (u, fn) ∧ fn' = renF S fn := by
  rw [findByAddr_renU] at h
  cases hfd : findByAddr P FL fa with
  | none => rw [hfd] at h; cases h
  | some p =>
    rw [hfd] at h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨p.2, rfl, rfl⟩

theorem entry_back {fn : Func} {b' : Block} (h : (renF S fn).block (renF S fn).entry = some b') :
    ∃ b, fn.block fn.entry = some b ∧ b' = b.rename (S fn) := by
  rw [renF, Func.rename_entry, Func.block_rename] at h
  cases hb : fn.block fn.entry with
  | none => rw [hb] at h; cases h
  | some b => rw [hb] at h; cases h; exact ⟨b, rfl, rfl⟩

theorem argsFit_renF (fn : Func) (vs : List C.AbiVal) :
    argsFit (renF S fn).params (renF S fn).pflt vs = argsFit fn.params fn.pflt vs := by
  rw [renF, Func.rename_params, argsFit_rename]; rfl

theorem argsIn_renF (fn : Func) (vs : List C.AbiVal) (ρ' : Regs) :
    ArgsIn (renF S fn).params vs ρ' ↔ ArgsIn fn.params vs (fun v => ρ' (S fn v)) := by
  rw [renF, Func.rename_params, argsIn_rename]

theorem renF_va (fn : Func) : (renF S fn).va = fn.va := rfl

theorem renF_plen (fn : Func) : (renF S fn).params.length = fn.params.length := by
  rw [renF, Func.rename_params, List.length_map]

theorem back_callInt {f : SymRef} {args' : List Arg} {ret' : Option (Bits × Bool × Option VReg)} {is' : List Mx.Instr}
    {u : Nat} {fn' : Func} {fr : Bridge.FrameLayout} {b' : Block} {ρ' : Regs} {m' : FMem}
    (hrun : RunRel S a' (.call f args' ret' :: is') term' a code term) (hstk : StkRel S stk' stk)
    (h1 : findDirect (P.map (renU S)) a'.unit f = some (u, fn')) (h2 : FL.frame (Cfg.symOfRef u fn'.name) = some fr)
    (h3 : argsFit fn'.params fn'.pflt (namedArgs fn'.va fn'.params.length (abiArgs a'.regs args')) = true) (h4 : FL.stackLo + fr.size ≤ frameBase a'.sp)
    (h4' : Cfg.avaSize fn'.va ((abiArgs a'.regs args').drop fn'.params.length) ≤ Bridge.Flat.argWindow)
    (h4'' : Cfg.AVaEntry fr (frameBase a'.sp) fn'.va ((abiArgs a'.regs args').drop fn'.params.length) m m')
    (h5 : fn'.block fn'.entry = some b') (h6 : ArgsIn fn'.params (namedArgs fn'.va fn'.params.length (abiArgs a'.regs args')) ρ') :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧
      SR S (.run (enter u fn' fr (frameBase a'.sp) 0 ρ' a'.heap) b'.body b'.term
        (.internal { a' with vaOut := Cfg.avaSize fn'.va ((abiArgs a'.regs args').drop fn'.params.length) } ret' is' term' :: stk') m') s1 := by
  obtain ⟨i, is, rfl, hi, rfl⟩ := code_cons hrun.ecode
  obtain ⟨args, ret, rfl, rfl, rfl⟩ := Instr.rename_call hi.symm
  have habi := regs_args hrun
  rw [hrun.same.unit] at h1
  obtain ⟨fn, hfd, rfl⟩ := findDirect_back P h1
  obtain ⟨b, hbe, rfl⟩ := entry_back h5
  rw [argsFit_renF, renF_va, renF_plen, habi] at h3
  rw [argsIn_renF, renF_va, renF_plen, habi] at h6
  rw [renF_va, renF_plen, habi] at h4' h4'' ⊢
  rw [hrun.same.sp] at h4 h4''
  exact ⟨_, Step.callInt hfd h2 h3 h4 h4' h4'' hbe h6, sr_call hrun hstk rfl rfl hbe ρ' _⟩

theorem back_callFault {f : SymRef} {args' : List Arg} {ret' : Option (Bits × Bool × Option VReg)} {is' : List Mx.Instr}
    {u : Nat} {fn' : Func} {fr : Bridge.FrameLayout}
    (hrun : RunRel S a' (.call f args' ret' :: is') term' a code term)
    (h1 : findDirect (P.map (renU S)) a'.unit f = some (u, fn')) (h2 : FL.frame (Cfg.symOfRef u fn'.name) = some fr)
    (h3 : argsFit fn'.params fn'.pflt (namedArgs fn'.va fn'.params.length (abiArgs a'.regs args')) = true)
    (h4 : frameBase a'.sp < FL.stackLo + fr.size ∨ Bridge.Flat.argWindow < Cfg.avaSize fn'.va ((abiArgs a'.regs args').drop fn'.params.length)) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S .fault s1 := by
  obtain ⟨i, is, rfl, hi, rfl⟩ := code_cons hrun.ecode
  obtain ⟨args, ret, rfl, rfl, rfl⟩ := Instr.rename_call hi.symm
  have habi := regs_args hrun
  rw [hrun.same.unit] at h1
  obtain ⟨fn, hfd, rfl⟩ := findDirect_back P h1
  rw [argsFit_renF, renF_va, renF_plen, habi] at h3
  rw [hrun.same.sp, renF_va, renF_plen, habi] at h4
  exact ⟨_, Step.callFault hfd h2 h3 h4, .fault⟩

theorem back_callBad {f : SymRef} {args' : List Arg} {ret' : Option (Bits × Bool × Option VReg)} {is' : List Mx.Instr}
    {u : Nat} {fn' : Func}
    (hrun : RunRel S a' (.call f args' ret' :: is') term' a code term)
    (h1 : findDirect (P.map (renU S)) a'.unit f = some (u, fn'))
    (h3 : argsFit fn'.params fn'.pflt (namedArgs fn'.va fn'.params.length (abiArgs a'.regs args')) = false) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S .wrong s1 := by
  obtain ⟨i, is, rfl, hi, rfl⟩ := code_cons hrun.ecode
  obtain ⟨args, ret, rfl, rfl, rfl⟩ := Instr.rename_call hi.symm
  have habi := regs_args hrun
  rw [hrun.same.unit] at h1
  obtain ⟨fn, hfd, rfl⟩ := findDirect_back P h1
  rw [argsFit_renF, renF_va, renF_plen, habi] at h3
  exact ⟨_, Step.callBad hfd h3, .wrong⟩

theorem back_callVaBad {f : SymRef} {args' : List Arg} {ret' : Option (Bits × Bool × Option VReg)} {is' : List Mx.Instr}
    {u : Nat} {fn' : Func}
    (hrun : RunRel S a' (.call f args' ret' :: is') term' a code term)
    (h1 : findDirect (P.map (renU S)) a'.unit f = some (u, fn')) (h2 : fn'.va.isSome = true)
    (h3 : a'.fn.callsVa = false) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S .wrong s1 := by
  obtain ⟨i, is, rfl, hi, rfl⟩ := code_cons hrun.ecode
  obtain ⟨args, ret, rfl, rfl, rfl⟩ := Instr.rename_call hi.symm
  rw [hrun.same.unit] at h1
  obtain ⟨fn, hfd, rfl⟩ := findDirect_back P h1
  rw [renF_va] at h2
  rw [hrun.fn] at h3
  exact ⟨_, Step.callVaBad hfd h2 h3, .wrong⟩

theorem back_callExt {f : SymRef} {args' : List Arg} {ret' : Option (Bits × Bool × Option VReg)} {is' : List Mx.Instr}
    (hrun : RunRel S a' (.call f args' ret' :: is') term' a code term) (hstk : StkRel S stk' stk)
    (h0 : f.internal = false) (h1 : findDirect (P.map (renU S)) a'.unit f = none) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) (some (.extCall f.name (abiArgs a'.regs args') (min (a'.sp + Bridge.Flat.argWindow) FL.top))) s1 ∧
      SR S (.wait (.pending a' ret' is' term' :: stk') m a'.sp a'.heap) s1 := by
  obtain ⟨i, is, rfl, hi, rfl⟩ := code_cons hrun.ecode
  obtain ⟨args, ret, rfl, rfl, rfl⟩ := Instr.rename_call hi.symm
  rw [regs_args hrun]
  rw [hrun.same.unit, findDirect_renU, Option.map_eq_none_iff] at h1
  refine ⟨_, ?_, sr_ext hrun hstk rfl rfl⟩
  rw [hrun.same.sp]; exact Step.callExt h0 h1

theorem symAt_back {g' : VReg} {args' : List Arg} {ret' : Option (Bits × Bool × Option VReg)} {is' : List Mx.Instr}
    (hrun : RunRel S a' (.callInd g' args' ret' :: is') term' a code term) :
    ∃ g args ret is, code = .callInd g args ret :: is ∧ g' = S a.fn g ∧ args' = args.map (Arg.rename (S a.fn)) ∧
      ret' = ret.map (fun p => (p.1, p.2.1, p.2.2.map (S a.fn))) ∧ is' = is.map (Mx.Instr.rename (S a.fn)) ∧
      symAt (P.map (renU S)) FL (a'.regs g').toNat = symAt P FL (a.regs g).toNat ∧
      abiArgs a'.regs args' = abiArgs a.regs args := by
  obtain ⟨i, is, rfl, hi, rfl⟩ := code_cons hrun.ecode
  obtain ⟨g, args, ret, rfl, rfl, rfl, rfl⟩ := Instr.rename_callInd hi.symm
  refine ⟨g, args, ret, is, rfl, rfl, rfl, rfl, rfl, ?_, regs_argsInd hrun⟩
  rw [symAt_renU, regs_uses hrun g (by simp [Mx.Instr.uses])]

theorem back_callIndInt {g' : VReg} {args' : List Arg} {ret' : Option (Bits × Bool × Option VReg)} {is' : List Mx.Instr}
    {sym : C.Sym} {u : Nat} {fn' : Func} {fr : Bridge.FrameLayout} {b' : Block} {ρ' : Regs} {m' : FMem}
    (hrun : RunRel S a' (.callInd g' args' ret' :: is') term' a code term) (hstk : StkRel S stk' stk)
    (h0 : symAt (P.map (renU S)) FL (a'.regs g').toNat = some sym)
    (h1 : findDef (P.map (renU S)) sym = some (u, fn')) (h2 : FL.frame (Cfg.symOfRef u fn'.name) = some fr)
    (h3 : argsFit fn'.params fn'.pflt (namedArgs fn'.va fn'.params.length (abiArgs a'.regs args')) = true) (h4 : FL.stackLo + fr.size ≤ frameBase a'.sp)
    (h4' : Cfg.avaSize fn'.va ((abiArgs a'.regs args').drop fn'.params.length) ≤ Bridge.Flat.argWindow)
    (h4'' : Cfg.AVaEntry fr (frameBase a'.sp) fn'.va ((abiArgs a'.regs args').drop fn'.params.length) m m')
    (h5 : fn'.block fn'.entry = some b') (h6 : ArgsIn fn'.params (namedArgs fn'.va fn'.params.length (abiArgs a'.regs args')) ρ') :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧
      SR S (.run (enter u fn' fr (frameBase a'.sp) 0 ρ' a'.heap) b'.body b'.term
        (.internal { a' with vaOut := Cfg.avaSize fn'.va ((abiArgs a'.regs args').drop fn'.params.length) } ret' is' term' :: stk') m') s1 := by
  obtain ⟨g, args, ret, is, rfl, rfl, rfl, rfl, rfl, hsym, habi⟩ := symAt_back P FL hrun
  rw [hsym] at h0
  obtain ⟨fn, hfd, rfl⟩ := findDef_back P h1
  obtain ⟨b, hbe, rfl⟩ := entry_back h5
  rw [argsFit_renF, renF_va, renF_plen, habi] at h3
  rw [argsIn_renF, renF_va, renF_plen, habi] at h6
  rw [renF_va, renF_plen, habi] at h4' h4'' ⊢
  rw [hrun.same.sp] at h4 h4''
  exact ⟨_, Step.callIndInt h0 hfd h2 h3 h4 h4' h4'' hbe h6, sr_call hrun hstk rfl rfl hbe ρ' _⟩

theorem back_callIndFault {g' : VReg} {args' : List Arg} {ret' : Option (Bits × Bool × Option VReg)} {is' : List Mx.Instr}
    {sym : C.Sym} {u : Nat} {fn' : Func} {fr : Bridge.FrameLayout}
    (hrun : RunRel S a' (.callInd g' args' ret' :: is') term' a code term)
    (h0 : symAt (P.map (renU S)) FL (a'.regs g').toNat = some sym)
    (h1 : findDef (P.map (renU S)) sym = some (u, fn')) (h2 : FL.frame (Cfg.symOfRef u fn'.name) = some fr)
    (h3 : argsFit fn'.params fn'.pflt (namedArgs fn'.va fn'.params.length (abiArgs a'.regs args')) = true)
    (h4 : frameBase a'.sp < FL.stackLo + fr.size ∨ Bridge.Flat.argWindow < Cfg.avaSize fn'.va ((abiArgs a'.regs args').drop fn'.params.length)) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S .fault s1 := by
  obtain ⟨g, args, ret, is, rfl, rfl, rfl, rfl, rfl, hsym, habi⟩ := symAt_back P FL hrun
  rw [hsym] at h0
  obtain ⟨fn, hfd, rfl⟩ := findDef_back P h1
  rw [argsFit_renF, renF_va, renF_plen, habi] at h3
  rw [hrun.same.sp, renF_va, renF_plen, habi] at h4
  exact ⟨_, Step.callIndFault h0 hfd h2 h3 h4, .fault⟩

theorem back_callIndBad {g' : VReg} {args' : List Arg} {ret' : Option (Bits × Bool × Option VReg)} {is' : List Mx.Instr}
    {sym : C.Sym} {u : Nat} {fn' : Func}
    (hrun : RunRel S a' (.callInd g' args' ret' :: is') term' a code term)
    (h0 : symAt (P.map (renU S)) FL (a'.regs g').toNat = some sym)
    (h1 : findDef (P.map (renU S)) sym = some (u, fn'))
    (h3 : argsFit fn'.params fn'.pflt (namedArgs fn'.va fn'.params.length (abiArgs a'.regs args')) = false) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S .wrong s1 := by
  obtain ⟨g, args, ret, is, rfl, rfl, rfl, rfl, rfl, hsym, habi⟩ := symAt_back P FL hrun
  rw [hsym] at h0
  obtain ⟨fn, hfd, rfl⟩ := findDef_back P h1
  rw [argsFit_renF, renF_va, renF_plen, habi] at h3
  exact ⟨_, Step.callIndBad h0 hfd h3, .wrong⟩

theorem back_callIndExt {g' : VReg} {args' : List Arg} {ret' : Option (Bits × Bool × Option VReg)} {is' : List Mx.Instr}
    {sym : C.Sym} (hrun : RunRel S a' (.callInd g' args' ret' :: is') term' a code term) (hstk : StkRel S stk' stk)
    (h0 : symAt (P.map (renU S)) FL (a'.regs g').toNat = some sym)
    (h1 : findDef (P.map (renU S)) sym = none) (h2 : sym.unit = none)
    (h3 : declFits (P.map (renU S)) sym.name args' ret' = true) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) (some (.extCall sym.name (abiArgs a'.regs args') (min (a'.sp + Bridge.Flat.argWindow) FL.top))) s1 ∧
      SR S (.wait (.pending a' ret' is' term' :: stk') m a'.sp a'.heap) s1 := by
  obtain ⟨g, args, ret, is, rfl, rfl, rfl, rfl, rfl, hsym, habi⟩ := symAt_back P FL hrun
  rw [hsym] at h0
  rw [findDef_renU, Option.map_eq_none_iff] at h1
  rw [declFits_renU] at h3
  rw [habi]
  refine ⟨_, ?_, sr_ext hrun hstk rfl rfl⟩
  rw [hrun.same.sp]; exact Step.callIndExt h0 h1 h2 h3

theorem back_callIndWrong {g' : VReg} {args' : List Arg} {ret' : Option (Bits × Bool × Option VReg)} {is' : List Mx.Instr}
    (hrun : RunRel S a' (.callInd g' args' ret' :: is') term' a code term)
    (h : symAt (P.map (renU S)) FL (a'.regs g').toNat = none ∨
        (∃ sym, symAt (P.map (renU S)) FL (a'.regs g').toNat = some sym ∧ findDef (P.map (renU S)) sym = none ∧
          sym.unit ≠ none) ∨
        ∃ sym, symAt (P.map (renU S)) FL (a'.regs g').toNat = some sym ∧ findDef (P.map (renU S)) sym = none ∧
          sym.unit = none ∧ declFits (P.map (renU S)) sym.name args' ret' = false) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S .wrong s1 := by
  obtain ⟨g, args, ret, is, rfl, rfl, rfl, rfl, rfl, hsym, habi⟩ := symAt_back P FL hrun
  simp only [hsym, findDef_renU, Option.map_eq_none_iff, declFits_renU] at h
  exact ⟨_, Step.callIndWrong h, .wrong⟩

theorem back_jmp (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {e' : Edge} {ρ' : Regs} {b' : Block}
    (hrun : RunRel S a' [] (.jmp e') a code term) (hstk : StkRel S stk' stk) (h : takeEdge a' e' = some (ρ', b')) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧
      SR S (.run { a' with regs := ρ' } b'.body b'.term stk' m) s1 := by
  obtain rfl := code_nil hrun.ecode
  obtain ⟨e, rfl, rfl⟩ := Term.rename_jmp hrun.eterm.symm
  obtain ⟨ρ, b, ht, hr⟩ := edge_back hS hrun (by simp [Mx.Term.edges]) h
  exact ⟨_, Step.jmp ht, .run hr hstk⟩

theorem back_br (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {w : Bits} {c : Cond} {x' : VReg} {y' : Opnd}
    {e₁' e₂' : Edge} {v : BitVec 64} {ρ' : Regs} {b' : Block}
    (hrun : RunRel S a' [] (.br w c x' y' e₁' e₂') a code term) (hstk : StkRel S stk' stk)
    (h1 : readOp FL (ordReserved FL a' stk') a' m w y' = .ok v)
    (h2 : takeEdge a' (if c.eval (low w (a'.regs x')) (low w v) then e₁' else e₂') = some (ρ', b')) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧
      SR S (.run { a' with regs := ρ' } b'.body b'.term stk' m) s1 := by
  obtain rfl := code_nil hrun.ecode
  obtain ⟨x, y, e₁, e₂, rfl, rfl, rfl, rfl, rfl⟩ := Term.rename_br hrun.eterm.symm
  rw [ordReserved_rel hrun.same hstk,
    readOp_rename FL _ hrun.same m w y (fun v hv => regs_term hrun v (by simp [Mx.Term.uses, hv]))] at h1
  rw [regs_term hrun x (by simp [Mx.Term.uses])] at h2
  have he : (if c.eval (low w (a.regs x)) (low w v) then e₁.rename (S a.fn) else e₂.rename (S a.fn)) =
      (if c.eval (low w (a.regs x)) (low w v) then e₁ else e₂).rename (S a.fn) := by split <;> rfl
  rw [he] at h2
  obtain ⟨ρ, b, ht, hr⟩ := edge_back hS hrun (by split <;> simp [Mx.Term.edges]) h2
  exact ⟨_, Step.br h1 ht, .run hr hstk⟩

theorem back_brWrong {w : Bits} {c : Cond} {x' : VReg} {y' : Opnd} {e₁' e₂' : Edge}
    (hrun : RunRel S a' [] (.br w c x' y' e₁' e₂') a code term) (hstk : StkRel S stk' stk)
    (h1 : readOp FL (ordReserved FL a' stk') a' m w y' = .wrong) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S .wrong s1 := by
  obtain rfl := code_nil hrun.ecode
  obtain ⟨x, y, e₁, e₂, rfl, rfl, rfl, rfl, rfl⟩ := Term.rename_br hrun.eterm.symm
  rw [ordReserved_rel hrun.same hstk,
    readOp_rename FL _ hrun.same m w y (fun v hv => regs_term hrun v (by simp [Mx.Term.uses, hv]))] at h1
  exact ⟨_, Step.brWrong h1, .wrong⟩

theorem back_retInt (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {v' : Option (Bits × VReg)} {c' : Act}
    {ret' : Option (Bits × Bool × Option VReg)} {is' : List Mx.Instr} {t' : Mx.Term} {stk'' : List Frame} {m' : FMem} {ρ' : Regs}
    (hrun : RunRel S a' [] (.ret v') a code term) (hstk : StkRel S (.internal c' ret' is' t' :: stk'') stk)
    (h1 : FrameMem a'.sp a'.base m m')
    (h2 : ResultIn c'.regs ρ' ret' (v'.map fun (w, r) => abiOf a'.fn.rflt w (low w (a'.regs r)))) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧
      SR S (.run { c' with regs := ρ', heap := a'.heap, vaOut := 0 } is' t' stk'' m') s1 := by
  obtain rfl := code_nil hrun.ecode
  obtain ⟨v, rfl, rfl⟩ := Term.rename_ret hrun.eterm.symm
  rw [retVal_eq hrun, show a'.fn.rflt = a.fn.rflt by simp [Mx.Func.rflt, hrun.same.sig]] at h2
  rw [hrun.same.sp, hrun.same.base] at h1
  cases hstk with
  | cons hf hstk' =>
    cases hf with
    | internal hs =>
      obtain ⟨ρ, hρ, hag⟩ := resultIn_back hS hs h2
      exact ⟨_, Step.retInt h1 hρ, .run ((runRel_resume hs _ _ hrun.same.heap hag).withVa 0) hstk'⟩

theorem back_retOut {v' : Option (Bits × VReg)} {m' : FMem} {sn : C.Snapshot}
    (hrun : RunRel S a' [] (.ret v') a code term) (hstk : StkRel S stk' stk)
    (h0 : ∀ c ret is t stk'', stk' ≠ .internal c ret is t :: stk'') (h1 : v' = none → a'.fn.sig.ret = none)
    (h2 : FrameMem a'.sp a'.base m m') (h3 : SnapAt FL (.windows FL) stk' a'.outSP a'.heap m' sn) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) (some (.retOut (v'.map fun (w, r) => abiOf a'.fn.rflt w (low w (a'.regs r))) sn)) s1 ∧
      SR S (.wait stk' m' a'.outSP a'.heap) s1 := by
  obtain rfl := code_nil hrun.ecode
  obtain ⟨v, rfl, rfl⟩ := Term.rename_ret hrun.eterm.symm
  rw [retVal_eq hrun, show a'.fn.rflt = a.fn.rflt by simp [Mx.Func.rflt, hrun.same.sig], hrun.same.outSP,
    hrun.same.heap]
  rw [hrun.same.sp, hrun.same.base] at h2
  rw [hrun.same.sig] at h1
  rw [hrun.same.outSP, hrun.same.heap, snapAt_rel hstk] at h3
  exact ⟨_, Step.retOut ((notInternal_rel hstk).mp h0) (fun hv => h1 (by rw [hv]; rfl)) h2 h3, .wait hstk⟩

theorem back_retOutMissing {t : Sty} {y : BitVec (width t).n} {m' : FMem} {sn : C.Snapshot}
    (hrun : RunRel S a' [] (.ret none) a code term) (hstk : StkRel S stk' stk)
    (h0 : ∀ c ret is t stk'', stk' ≠ .internal c ret is t :: stk'') (h1 : a'.fn.sig.ret = some t)
    (h2 : FrameMem a'.sp a'.base m m') (h3 : SnapAt FL (.windows FL) stk' a'.outSP a'.heap m' sn) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) (some (.retOut (some (abiOf t.isFlt (width t) y)) sn)) s1 ∧
      SR S (.wait stk' m' a'.outSP a'.heap) s1 := by
  obtain rfl := code_nil hrun.ecode
  obtain ⟨v, rfl, hv⟩ := Term.rename_ret hrun.eterm.symm
  cases v with
  | some p => cases hv
  | none =>
    rw [hrun.same.outSP, hrun.same.heap]
    rw [hrun.same.sp, hrun.same.base] at h2
    rw [hrun.same.sig] at h1
    rw [hrun.same.outSP, hrun.same.heap, snapAt_rel hstk] at h3
    exact ⟨_, Step.retOutMissing ((notInternal_rel hstk).mp h0) h1 h2 h3, .wait hstk⟩

/-! #### The dynamic stack -/

theorem back_dynAlloc (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {d mk n : VReg} {is' : List Mx.Instr}
    (hrun : RunRel S a' (.dynAlloc d mk n :: is') term' a code term) (hstk : StkRel S stk' stk)
    (h1 : 16 + dynBytes a' n ≤ C.Mem.addrBound)
    (h2 : FL.stackLo + dynRound (dynBytes a' n) + a'.frame.outArea ≤ a'.sp) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧
      SR S (.run { a'.push (dynBytes a' n) (some a'.sp) with
        regs := (a'.regs.set mk (BitVec.ofNat 64 a'.sp)).set d (BitVec.ofNat 64 (a'.sp - dynRound (dynBytes a' n))) }
        is' term' stk' m) s1 := by
  obtain ⟨i, is, rfl, hi, rfl⟩ := code_cons hrun.ecode
  obtain ⟨d0, mk0, n0, rfl, rfl, rfl, rfl⟩ := Instr.rename_dynAlloc_inv hi.symm
  obtain ⟨l, b, pre, hb, hbody, rfl⟩ := hrun.pos
  have hn := dynBytes_rel hrun (n := n0) rfl
  rw [hn] at h1 h2 ⊢
  rw [hrun.same.sp, hrun.same.frame] at h2
  rw [hrun.same.sp]
  exact ⟨_, Step.dynAlloc h1 h2, .run ⟨hrun.same.push _ _ _ _, hrun.fn, ⟨l, b, pre ++ [.dynAlloc d0 mk0 n0], hb, by simp [hbody], rfl⟩,
    rfl, hrun.eterm, after_exec (hS a.fn) hb hbody hrun.regs
      (upd_set2 _ _ mk0 d0 _ _ fun h => defs_inj (hS a.fn) hb hbody mk0 (by simp [Instr.defs]) d0 (by simp [Instr.defs]) h)
      (fun _ _ h => by simp [Mx.Instr.copy] at h)⟩ hstk⟩

theorem back_alloca (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {d n : VReg} {is' : List Mx.Instr}
    (hrun : RunRel S a' (.alloca d n :: is') term' a code term) (hstk : StkRel S stk' stk)
    (h1 : 16 + dynBytes a' n ≤ C.Mem.addrBound)
    (h2 : FL.stackLo + dynRound (dynBytes a' n) + a'.frame.outArea ≤ a'.sp) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧
      SR S (.run { a'.push (dynBytes a' n) none with regs := a'.regs.set d (BitVec.ofNat 64 (a'.sp - dynRound (dynBytes a' n))) }
        is' term' stk' m) s1 := by
  obtain ⟨i, is, rfl, hi, rfl⟩ := code_cons hrun.ecode
  obtain ⟨d0, n0, rfl, rfl, rfl⟩ := Instr.rename_alloca_inv hi.symm
  obtain ⟨l, b, pre, hb, hbody, rfl⟩ := hrun.pos
  have hn := dynBytes_rel hrun (n := n0) rfl
  rw [hn] at h1 h2 ⊢
  rw [hrun.same.sp, hrun.same.frame] at h2
  rw [hrun.same.sp]
  exact ⟨_, Step.alloca h1 h2, .run ⟨hrun.same.push _ _ _ _, hrun.fn, ⟨l, b, pre ++ [.alloca d0 n0], hb, by simp [hbody], rfl⟩,
    rfl, hrun.eterm, after_exec (hS a.fn) hb hbody hrun.regs (upd_set _ _ d0 _) (fun _ _ h => by simp [Mx.Instr.copy] at h)⟩ hstk⟩

theorem back_dynFault {i' : Mx.Instr} {is' : List Mx.Instr} {n : VReg}
    (hrun : RunRel S a' (i' :: is') term' a code term) (h0 : i'.dynSizeReg = some n)
    (h1 : 16 + dynBytes a' n ≤ C.Mem.addrBound)
    (h2 : a'.sp < FL.stackLo + dynRound (dynBytes a' n) + a'.frame.outArea) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S .fault s1 := by
  obtain ⟨i, is, rfl, rfl, rfl⟩ := code_cons hrun.ecode
  rw [Instr.dynSizeReg_rename] at h0
  obtain ⟨n0, hn0, rfl⟩ := Option.map_eq_some_iff.mp h0
  rw [dynBytes_rel hrun hn0] at h1 h2
  rw [hrun.same.sp, hrun.same.frame] at h2
  exact ⟨_, Step.dynFault hn0 h1 h2, .fault⟩

theorem back_dynWrong {i' : Mx.Instr} {is' : List Mx.Instr} {n : VReg}
    (hrun : RunRel S a' (i' :: is') term' a code term) (h0 : i'.dynSizeReg = some n)
    (h1 : C.Mem.addrBound < 16 + dynBytes a' n) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S .wrong s1 := by
  obtain ⟨i, is, rfl, rfl, rfl⟩ := code_cons hrun.ecode
  rw [Instr.dynSizeReg_rename] at h0
  obtain ⟨n0, hn0, rfl⟩ := Option.map_eq_some_iff.mp h0
  rw [dynBytes_rel hrun hn0] at h1
  exact ⟨_, Step.dynWrong hn0 h1, .wrong⟩

theorem back_release (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {mk : VReg} {is' : List Mx.Instr}
    {rest : List Dyn} {m' : FMem}
    (hrun : RunRel S a' (.release mk :: is') term' a code term) (hstk : StkRel S stk' stk)
    (h1 : relSplit (a'.regs mk).toNat a'.dyn = some rest) (h2 : FrameMem a'.sp (a'.regs mk).toNat m m') :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧
      SR S (.run { a' with sp := (a'.regs mk).toNat, dyn := rest } is' term' stk' m') s1 := by
  obtain ⟨i, is, rfl, hi, rfl⟩ := code_cons hrun.ecode
  obtain ⟨mk0, rfl, rfl⟩ := Instr.rename_release_inv hi.symm
  obtain ⟨l, b, pre, hb, hbody, rfl⟩ := hrun.pos
  have hv := regs_uses hrun mk0 (by simp [Instr.uses])
  rw [hv, hrun.same.dyn] at h1
  rw [hv, hrun.same.sp] at h2
  rw [hv]
  exact ⟨_, Step.release h1 h2, .run ⟨hrun.same.release _ _, hrun.fn, ⟨l, b, pre ++ [.release mk0], hb, by simp [hbody], rfl⟩,
    rfl, hrun.eterm, after_exec (hS a.fn) hb hbody hrun.regs (upd_none _ _) (fun _ _ h => by simp [Mx.Instr.copy] at h)⟩ hstk⟩

theorem back_releaseWrong {mk : VReg} {is' : List Mx.Instr}
    (hrun : RunRel S a' (.release mk :: is') term' a code term) (h1 : relSplit (a'.regs mk).toNat a'.dyn = none) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S .wrong s1 := by
  obtain ⟨i, is, rfl, hi, rfl⟩ := code_cons hrun.ecode
  obtain ⟨mk0, rfl, rfl⟩ := Instr.rename_release_inv hi.symm
  rw [regs_uses hrun mk0 (by simp [Instr.uses]), hrun.same.dyn] at h1
  exact ⟨_, Step.releaseWrong h1, .wrong⟩

theorem back_trap (hrun : RunRel S a' [] .trap a code term) :
    ∃ s1, Step P FL (.windows FL) (.run a code term stk m) none s1 ∧ SR S .trapped s1 := by
  obtain rfl := code_nil hrun.ecode
  obtain rfl := Term.rename_trap hrun.eterm.symm
  exact ⟨_, Step.trap, .trapped⟩

end

/-- **Every step of the renamed units is a step of the originals**, with
the same label, to related states. -/
theorem step_back (hS : ∀ f, Regalloc.Respects f (liveIn f) (S f)) {t s t1 : State} {l : Option C.Event}
    (hr : SR S t s) (hst : Step (P.map (renU S)) FL (.windows FL) t l t1) : ∃ s1, Step P FL (.windows FL) s l s1 ∧ SR S t1 s1 := by
  cases hr with
  | run hrun hstk =>
    cases hst with
    | exec h hn => exact back_exec P FL hS hrun hstk h hn
    | execWrong hh h => exact back_execWrong P FL hS hrun hstk hh h
    | atomVol hh h => exact back_atomVol P FL hS hrun hstk hh h
    | atomVolWrong hh h => exact back_atomVolWrong P FL hrun hstk hh h
    | vol h => exact back_vol P FL hS hrun hstk h
    | volWrong h => exact back_volWrong P FL hrun hstk h
    | callInt h1 h2 h3 h4 h4' h4'' h5 h6 => exact back_callInt P FL hrun hstk h1 h2 h3 h4 h4' h4'' h5 h6
    | callFault h1 h2 h3 h4 => exact back_callFault P FL hrun h1 h2 h3 h4
    | callBad h1 h3 => exact back_callBad P FL hrun h1 h3
    | callVaBad h1 h2 h3 => exact back_callVaBad P FL hrun h1 h2 h3
    | callExt h0 h1 => exact back_callExt P FL hrun hstk h0 h1
    | callIndInt h0 h1 h2 h3 h4 h4' h4'' h5 h6 => exact back_callIndInt P FL hrun hstk h0 h1 h2 h3 h4 h4' h4'' h5 h6
    | callIndFault h0 h1 h2 h3 h4 => exact back_callIndFault P FL hrun h0 h1 h2 h3 h4
    | callIndBad h0 h1 h3 => exact back_callIndBad P FL hrun h0 h1 h3
    | callIndExt h0 h1 h2 h3 => exact back_callIndExt P FL hrun hstk h0 h1 h2 h3
    | callIndWrong h => exact back_callIndWrong P FL hrun h
    | jmp h => exact back_jmp P FL hS hrun hstk h
    | br h1 h2 => exact back_br P FL hS hrun hstk h1 h2
    | brWrong h1 => exact back_brWrong P FL hrun hstk h1
    | retInt h1 h2 => exact back_retInt P FL hS hrun hstk h1 h2
    | retOut h0 h1 h2 h3 => exact back_retOut P FL hrun hstk h0 h1 h2 h3
    | retOutMissing h0 h1 h2 h3 => exact back_retOutMissing P FL hrun hstk h0 h1 h2 h3
    | trap => exact back_trap P FL hrun
    | dynAlloc h1 h2 => exact back_dynAlloc P FL hS hrun hstk h1 h2
    | alloca h1 h2 => exact back_alloca P FL hS hrun hstk h1 h2
    | dynFault h0 h1 h2 => exact back_dynFault P FL hrun h0 h1 h2
    | dynWrong h0 h1 => exact back_dynWrong P FL hrun h0 h1
    | release h1 h2 => exact back_release P FL hS hrun hstk h1 h2
    | releaseWrong h1 => exact back_releaseWrong P FL hrun h1
  | wait hstk =>
    cases hst with
    | extRet h1 h2 h3 =>
      rw [envResp_rel P FL hstk] at h2
      cases hstk with
      | cons hf hstk' =>
        cases hf with
        | pending hs =>
          rw [hs.eret, resultFits_rename] at h1
          obtain ⟨ρ, hρ, hag⟩ := resultIn_back hS hs h3
          exact ⟨_, Step.extRet h1 h2 hρ, .run (runRel_resume hs _ _ (by rw [chainBase_rel hstk' hs.same.base]) hag) hstk'⟩
    | callIn h1 h2 hv h3 h4 h5 h6 h7 h8 =>
      rw [envResp_rel P FL hstk] at h1
      rw [EnvSP_rel hstk] at h5
      obtain ⟨fn, hfd, rfl⟩ := findByAddr_back P FL h2
      obtain ⟨b, hbe, rfl⟩ := entry_back h7
      rw [argsFit_renF] at h3
      rw [argsIn_renF] at h8
      exact ⟨_, Step.callIn h1 hfd hv h3 h4 h5 h6 hbe h8,
        .run ⟨Same.ofFn rfl rfl rfl rfl rfl rfl rfl rfl rfl, rfl, ⟨fn.entry, b, [], hbe, rfl, rfl⟩, rfl, rfl, fun v _ => rfl⟩ hstk⟩
    | callInFault h1 h2 hv h3 h4 h5 h6 =>
      rw [envResp_rel P FL hstk] at h1
      rw [EnvSP_rel hstk] at h5
      obtain ⟨fn, hfd, rfl⟩ := findByAddr_back P FL h2
      rw [argsFit_renF] at h3
      exact ⟨_, Step.callInFault h1 hfd hv h3 h4 h5 h6, .fault⟩
    | exit h1 =>
      rw [envResp_rel P FL hstk] at h1
      exact ⟨_, Step.exit h1, .halted⟩
    | abort h1 =>
      rw [envResp_rel P FL hstk] at h1
      exact ⟨_, Step.abort h1, .halted⟩
    | envIdle =>
      cases hstk with
      | cons hf hstk' =>
        cases hf with
        | pending hs => exact ⟨_, Step.envIdle, .wait (.cons (.pending hs) hstk')⟩
    | envStep h1 =>
      rw [envResp_rel P FL hstk] at h1
      cases hstk with
      | cons hf hstk' =>
        cases hf with
        | pending hs => exact ⟨_, Step.envStep h1, .wait (.cons (.pending hs) hstk')⟩
    | envBad h1 =>
      rw [envWrong_rel P FL hstk] at h1
      exact ⟨_, Step.envBad h1, .envWrong⟩
  | fault => cases hst
  | wrong => cases hst
  | envWrong => cases hst
  | halted => cases hst
  | trapped => cases hst

end VerifiedCC.Proof.Alloc
