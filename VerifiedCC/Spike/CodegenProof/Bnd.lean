/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Sim


/-!
# Codegen proof: straight-line statements at the boundary

After a straight-line statement the machine is at the end of its code in
a state related to `run skip k …` (`runRel_skip`); the dynamic relation
survives changes to the frame's slots and temporaries and stores outside
the reserved bytes (`Dyn.after`). The assignment-like statements, loads
and stores then give their `BndOut`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

theorem toBitVec_inj64 {a b : UInt64} (h : a.toBitVec = b.toBitVec) : a = b := UInt64.toBitVec_inj.mp h

theorem CSave.of_eq {r r' : Reg64s} (h : ∀ R, R ≠ .rax → R ≠ .rcx → r'.get64 R = r.get64 R) :
    CSave.of r' = CSave.of r := by
  have e : ∀ R, R ≠ .rax → R ≠ .rcx → r'.get64 R = r.get64 R := h
  simp only [CSave.of, CSave.mk.injEq]
  refine ⟨toBitVec_inj64 (e .rbx (by decide) (by decide)), toBitVec_inj64 (e .rbp (by decide) (by decide)),
    toBitVec_inj64 (e .r12 (by decide) (by decide)), toBitVec_inj64 (e .r13 (by decide) (by decide)),
    toBitVec_inj64 (e .r14 (by decide) (by decide)), toBitVec_inj64 (e .r15 (by decide) (by decide))⟩

theorem CSave.of_scratch {r r' : Reg64s} (h : Scratch r r') : CSave.of r' = CSave.of r := CSave.of_eq h

section
variable {fm : FloatModel} {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64}

/-- The dynamic relation after the frame's slots and temporaries changed
and stores outside the reserved bytes happened. -/
theorem Dyn.after {c : Ctx} {k : Flat.FCont} {env env' : Flat.FLocals} {stk : List Flat.FFrame}
    {fmem fmem' : Flat.FMem} {sp : Nat} {d d' : MachineData} {ctl : List Ctl}
    (hD : Dyn P L I prog exts eret c k env stk fmem sp d ctl)
    (hfr : k.frame.1 = sp + c.depth ∧ k.frame.2 = k.frame.1 + c.fi.overhead)
    (ha : Act c env' (Flat.RunReserved k stk) fmem' d') (hcs : CSave.of d'.regs = CSave.of d.regs)
    (hrsp : d'.regs.get64 .rsp = d.regs.get64 .rsp) (hdf : d'.df = d.df)
    (hk : KeepRes (Flat.RunReserved k stk) (sp + c.depth) (sp + c.depth + c.fi.overhead - 8) d.dmem d'.dmem) :
    Dyn P L I prog exts eret c k env' stk fmem' sp d' ctl := by
  have hab := hD.chain.above
  have hov := overhead_eq c.fi
  refine ⟨ha, hrsp ▸ hD.rsp, hdf.trans hD.df, hD.glob.keep fun a => (hk a).1, ?_⟩
  rw [hcs]
  refine hD.chain.congr (X := 0) (by omega) (fun a => (hk a).1) fun a _ ha' => (hk a).2 ?_ ?_
  · simp only [Flat.RunReserved]
    rcases ha' with ha' | ha'
    · left; omega
    · right; exact ha'
  · rcases ha' with ha' | ha'
    · omega
    · have := hab a ha'; omega

theorem sat_skip {c : Ctx} {j : Nat} (h : 0 < c.fi.temps) : SAt prog exts c .skip j j :=
  ⟨[], ⟨0, 0, rfl⟩, At.nil, rfl, by simpa [stmtTemps] using h, by simp [stmtExts]⟩

theorem runRel_skip {c : Ctx} {k : Flat.FCont} {env : Flat.FLocals} {stk : List Flat.FFrame}
    {fmem : Flat.FMem} {sp j : Nat} {d : MachineData} {ctl : List Ctl}
    (hk : CodeK prog exts c k sp j) (hA : ActOK P L I c k sp) (hD : Dyn P L I prog exts eret c k env stk fmem sp d ctl) :
    RunRel P L I prog exts eret .skip k env stk fmem sp ⟨d, prog.toExecutable.addrOf j⟩ ctl :=
  ⟨c, j, j, rfl, sat_skip hD.act.slots.pos, hk, hA, hD⟩

/-- The common shape of the boundary lemma's hypotheses. -/
abbrev DynAt (P : Prog) (L : Flat.Layout) (I : Image) (prog : Program) [WellFormedLayout prog]
    (exts : List (String × Nat)) (eret : Int64) (c : Ctx) (k : Flat.FCont) (env : Flat.FLocals)
    (stk : List Flat.FFrame) (fmem : Flat.FMem) (sp : Nat) : MachineData → List Ctl → Prop :=
  fun d ctl => Dyn P L I prog exts eret c k env stk fmem sp d ctl

/-- `x := e`-like statements: the code `expr c 0 e ++ assignRax c x`. -/
theorem bnd_assignLike (hG : Good I prog) {st : Stmt} {c : Ctx} {k : Flat.FCont} {env : Flat.FLocals}
    {stk : List Flat.FFrame} {fmem : Flat.FMem} {sp j j' : Nat} {x : Var} {e : Expr} {ce cx : Code}
    (hce : expr c 0 e = .ok ce) (hcx : assignRax c x = .ok cx) (hat : At prog j (ce ++ cx))
    (hj' : j' = j + (ce ++ cx).length) (ht : exprTemps e ≤ c.fi.temps)
    (hk : CodeK prog exts c k sp j') (hA : ActOK P L I c k sp)
    (hstep : Flat.Step fm P L (.run st k env stk fmem sp) none
      (.run .skip k (env.set x (Flat.evalExpr env e)) stk fmem sp)) :
    BndOut fm P L I prog exts eret (.run st k env stk fmem sp) j (DynAt P L I prog exts eret c k env stk fmem sp) := by
  right
  have hlen : (ce ++ cx).length = ce.length + 1 := by
    simp only [assignRax] at hcx
    obtain ⟨off, -, hc⟩ := bind_ok hcx; cases pure_ok hc; simp
  obtain ⟨i0, hi0⟩ := expr_at hce hat
  refine ⟨ce.length, fun d ctl hD => ?_⟩
  refine (Reach.strict_at (n := (ce ++ cx).length) hi0 rfl (j' := j') (by rw [hj', hlen]; omega) ?_).mono
    (fun _ h => h) (by rw [hlen]; omega)
  refine assignLike_reach hG hce hcx hat ht hD.act rfl fun d' ha hsc hdf hfk => ⟨by rw [hj'], ?_⟩
  refine ⟨_, Or.inl ⟨plus_one hstep, ?_⟩⟩
  simp only [Bnd]
  rw [← hj']
  refine runRel_skip hk hA (hD.after hk.frame ha (CSave.of_scratch hsc) (scratch_rsp hsc) hdf ?_)
  have := KeepRes.of_frame (R := Flat.RunReserved k stk) hfk
  rwa [hD.rsp] at this

end

end VerifiedCC.Spike.CodegenProof

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

section
variable {fm : FloatModel} {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64}

theorem stuck_of {s : Flat.FState} (hr : ∃ st k env stk fmem sp, s = .run st k env stk fmem sp)
    (h : ∀ l s', ¬ Flat.Step fm P L s l s') : (Flat.lts fm P L).Stuck s := by
  obtain ⟨st, k, env, stk, fmem, sp, rfl⟩ := hr
  exact ⟨by simp [Flat.lts], by simp [Flat.lts], by simp [Flat.lts], by simp [Flat.lts], h⟩

theorem silentStuck_of {s : Flat.FState} (hr : ∃ st k env stk fmem sp, s = .run st k env stk fmem sp)
    (h : ∀ l s', ¬ Flat.Step fm P L s l s') : SilentStuck fm P L s :=
  ⟨s, .refl _, stuck_of hr h⟩

theorem bnd_load (hG : Good I prog) {c : Ctx} {k : Flat.FCont} {env : Flat.FLocals}
    {stk : List Flat.FFrame} {fmem : Flat.FMem} {sp j j' : Nat} {x : Var} {ch : Mem.Chunk} {p : Expr} {ce cx : Code}
    (hce : expr c 0 p = .ok ce) (hcx : assignRax c x = .ok cx) (hat : At prog j (ce ++ [loadInstr ch] ++ cx))
    (hj' : j' = j + (ce ++ [loadInstr ch] ++ cx).length) (ht : exprTemps p ≤ c.fi.temps)
    (hk : CodeK prog exts c k sp j') (hA : ActOK P L I c k sp) :
    BndOut fm P L I prog exts eret (.run (.load x ch p) k env stk fmem sp) j
      (DynAt P L I prog exts eret c k env stk fmem sp) := by
  by_cases hT : Flat.Touches (Flat.RunReserved k stk) (Flat.evalExpr env p).toNat ch.size
  · exact Or.inl (silentUB_wrong (Flat.Step.loadWrong hT))
  right
  have hlen : (ce ++ [loadInstr ch] ++ cx).length = ce.length + 1 + 1 := by
    simp only [assignRax] at hcx
    obtain ⟨off, -, hc⟩ := bind_ok hcx; cases pure_ok hc; simp
  obtain ⟨i0, hi0⟩ := expr_at hce (rest := [loadInstr ch] ++ cx) (by simpa only [List.append_assoc] using hat)
  refine ⟨ce.length + 1, fun d ctl hD => ?_⟩
  refine (Reach.strict_at (n := (ce ++ [loadInstr ch] ++ cx).length) hi0 rfl (j' := j') (by rw [hj', hlen]; omega)
    ?_).mono (fun _ h => h) (by rw [hlen]; omega)
  refine load_reach hG hce hcx hat ht hD.act rfl hT (fun bs hbs d' ha hsc hdf hfk => ⟨by rw [hj'], ?_⟩) fun hn => ?_
  · refine ⟨_, Or.inl ⟨plus_one (Flat.Step.load hT hbs), ?_⟩⟩
    simp only [Bnd]
    rw [← hj']
    refine runRel_skip hk hA (hD.after hk.frame ha (CSave.of_scratch hsc) (scratch_rsp hsc) hdf ?_)
    have := KeepRes.of_frame (R := Flat.RunReserved k stk) hfk
    rwa [hD.rsp] at this
  · refine silentStuck_of ⟨_, _, _, _, _, _, rfl⟩ fun l s' hs => ?_
    cases hs with
    | load _ hr => rw [hn] at hr; cases hr
    | loadWrong h => exact hT h

theorem bnd_store (hG : Good I prog) {c : Ctx} {k : Flat.FCont} {env : Flat.FLocals}
    {stk : List Flat.FFrame} {fmem : Flat.FMem} {sp j j' : Nat} {ch : Mem.Chunk} {p v : Expr} {ce cv : Code}
    (hce : expr c 0 p = .ok ce) (hcv : expr c 1 v = .ok cv)
    (hat : At prog j (ce ++ [storeRax (c.tempOff 0)] ++ cv ++
      [i64 (.mov (.reg Reg.rcx) (.mem (atRsp (c.tempOff 0)))), storeInstr ch]))
    (hj' : j' = j + (ce ++ [storeRax (c.tempOff 0)] ++ cv ++
      [i64 (.mov (.reg Reg.rcx) (.mem (atRsp (c.tempOff 0)))), storeInstr ch]).length)
    (ht : exprTemps p ≤ c.fi.temps) (htv : 1 + exprTemps v ≤ c.fi.temps)
    (hk : CodeK prog exts c k sp j') (hA : ActOK P L I c k sp) :
    BndOut fm P L I prog exts eret (.run (.store ch p v) k env stk fmem sp) j
      (DynAt P L I prog exts eret c k env stk fmem sp) := by
  by_cases hT : Flat.Touches (Flat.RunReserved k stk) (Flat.evalExpr env p).toNat ch.size
  · exact Or.inl (silentUB_wrong (Flat.Step.storeWrong hT))
  right
  have hlen : (ce ++ [storeRax (c.tempOff 0)] ++ cv ++
      [i64 (.mov (.reg Reg.rcx) (.mem (atRsp (c.tempOff 0)))), storeInstr ch]).length =
      (ce.length + cv.length + 2) + 1 := by simp; omega
  obtain ⟨i0, hi0⟩ := expr_at hce (rest := [storeRax (c.tempOff 0)] ++ cv ++
      [i64 (.mov (.reg Reg.rcx) (.mem (atRsp (c.tempOff 0)))), storeInstr ch])
    (by simpa only [List.append_assoc] using hat)
  refine ⟨ce.length + cv.length + 2, fun d ctl hD => ?_⟩
  refine (Reach.strict_at (n := (ce ++ [storeRax (c.tempOff 0)] ++ cv ++
      [i64 (.mov (.reg Reg.rcx) (.mem (atRsp (c.tempOff 0)))), storeInstr ch]).length) hi0 rfl (j' := j')
    (by rw [hj', hlen]; omega) ?_).mono (fun _ h => h) (by rw [hlen]; omega)
  refine store_reach hG hce hcv hat ht htv hD.act rfl hT (fun fm' hw d' ha hsc hdf hkr => ⟨by rw [hj'], ?_⟩)
    fun hn => ?_
  · refine ⟨_, Or.inl ⟨plus_one (Flat.Step.store hT hw), ?_⟩⟩
    simp only [Bnd]
    rw [← hj']
    refine runRel_skip hk hA (hD.after hk.frame ha (CSave.of_scratch hsc) (scratch_rsp hsc) hdf ?_)
    rwa [hD.rsp] at hkr
  · refine silentStuck_of ⟨_, _, _, _, _, _, rfl⟩ fun l s' hs => ?_
    cases hs with
    | store _ hw => rw [hn] at hw; cases hw
    | storeWrong h => exact hT h

end

end VerifiedCC.Spike.CodegenProof

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

section
variable {fm : FloatModel} {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64}

theorem runReserved_cont {k k' : Flat.FCont} {stk : List Flat.FFrame} (hf : k'.frame = k.frame)
    (hb : k'.base = k.base) : Flat.RunReserved k' stk = Flat.RunReserved k stk := by
  funext a; simp only [Flat.RunReserved, hf, hb]

/-- The dynamic relation only depends on the continuation's frame and base. -/
theorem Dyn.cont {c : Ctx} {k k' : Flat.FCont} {env : Flat.FLocals} {stk : List Flat.FFrame}
    {fmem : Flat.FMem} {sp : Nat} {d : MachineData} {ctl : List Ctl}
    (h : Dyn P L I prog exts eret c k env stk fmem sp d ctl) (hf : k'.frame = k.frame) (hb : k'.base = k.base) :
    Dyn P L I prog exts eret c k' env stk fmem sp d ctl := by
  obtain ⟨ha, h1, h2, h3, h4⟩ := h
  refine ⟨?_, h1, h2, h3, ?_⟩
  · rw [runReserved_cont hf hb]; exact ha
  · rw [hf, hb]; exact h4

theorem ActOK.cont {c : Ctx} {k k' : Flat.FCont} {sp : Nat} (h : ActOK P L I c k sp) (hf : k'.frame = k.frame) :
    ActOK P L I c k' sp :=
  ⟨h.ga, h.ar, h.depth8, hf ▸ h.hi16, h.lo, h.sp16, hf ▸ h.hi⟩

end

end VerifiedCC.Spike.CodegenProof

/-!
# Codegen proof: conditionals and loops at the boundary

The condition is evaluated into `rax` and tested; `jcc` then goes to the
code of the branch the flat machine takes.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

section
variable {fm : FloatModel} {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64} {ctl : List Ctl} {stk : Prop}

/-- Evaluate `e` and test it. -/
theorem cond_reach (hG : Good I prog) {c : Ctx} {env : Flat.FLocals} {e : Expr} {ce : Code} {j n : Nat}
    {s : MachineState} {Q : MachineState → Prop}
    (hce : expr c 0 e = .ok ce) (hat : At prog j (ce ++ [i64 (.test (.reg Reg.rax) (.reg Reg.rax))]))
    (ht : exprTemps e ≤ c.fi.temps) (hs : Slots c env s.data) (hpc : s.pc = prog.toExecutable.addrOf j)
    (hK : ∀ d : MachineData, (d.status.zf = true ↔ Flat.evalExpr env e = 0) → Scratch s.data.regs d.regs →
      d.df = s.data.df → TempKeeps c 0 (s.data.regs.get64 .rsp).toNat s.data.dmem d.dmem →
      Reach I ctl stk Q n ⟨d, prog.toExecutable.addrOf (j + ce.length + 1)⟩) :
    Reach I ctl stk Q (ce.length + (n + 1)) s := by
  obtain ⟨hke, hkt⟩ := At.append.mp hat
  refine Reach.trans (Q := fun t => ∃ d₁ : MachineData, t = ⟨d₁, prog.toExecutable.addrOf (j + ce.length)⟩ ∧
        d₁.regs.get64 .rax = Flat.evalExpr env e ∧ Scratch s.data.regs d₁.regs ∧ d₁.df = s.data.df ∧
        TempKeeps c 0 (s.data.regs.get64 .rsp).toNat s.data.dmem d₁.dmem)
    (expr_reach hG c env e 0 j ce s _ hce hke (by omega) hs hpc fun d h1 h2 h3 h4 => ⟨d, rfl, h1, h2, h3, h4⟩) ?_
  rintro _ ⟨d₁, rfl, h1, h2, h3, h4⟩
  refine reach_test hG (hkt.get (i := 0) rfl) rfl fun st hz => hK _ ?_ h2 h3 h4
  rw [hz, h1]

theorem Dyn.after_expr {c : Ctx} {k : Flat.FCont} {env : Flat.FLocals} {stk : List Flat.FFrame}
    {fmem : Flat.FMem} {sp : Nat} {d d' : MachineData} {ctl : List Ctl} {dd : Nat}
    (hD : Dyn P L I prog exts eret c k env stk fmem sp d ctl)
    (hfr : k.frame.1 = sp + c.depth ∧ k.frame.2 = k.frame.1 + c.fi.overhead)
    (hsc : Scratch d.regs d'.regs) (hdf : d'.df = d.df)
    (hk : TempKeeps c dd (d.regs.get64 .rsp).toNat d.dmem d'.dmem) :
    Dyn P L I prog exts eret c k env stk fmem sp d' ctl := by
  refine hD.after hfr (hD.act.after_expr hsc hk) (CSave.of_scratch hsc) (scratch_rsp hsc) hdf ?_
  have := KeepRes.of_frame (R := Flat.RunReserved k stk) hk.frame
  rwa [hD.rsp] at this

theorem sat_of {c : Ctx} {s : Stmt} {code : Code} {j : Nat} (hc : Compiles c s code) (hat : At prog j code)
    (ht : stmtTemps s < c.fi.temps) (he : ∀ e ∈ stmtExts s, e ∈ exts) :
    SAt prog exts c s j (j + code.length) := ⟨code, hc, hat, rfl, ht, he⟩

theorem bnd_ite (hG : Good I prog) {c : Ctx} {k : Flat.FCont} {env : Flat.FLocals}
    {stk : List Flat.FFrame} {fmem : Flat.FMem} {sp j j' : Nat} {e : Expr} {s₁ s₂ : Stmt} {code : Code}
    (hc : Compiles c (.ite e s₁ s₂) code) (hat : At prog j code) (hj' : j' = j + code.length)
    (ht : stmtTemps (.ite e s₁ s₂) < c.fi.temps) (hex : ∀ e' ∈ stmtExts (.ite e s₁ s₂), e' ∈ exts)
    (hk : CodeK prog exts c k sp j') (hA : ActOK P L I c k sp) :
    BndOut fm P L I prog exts eret (.run (.ite e s₁ s₂) k env stk fmem sp) j
      (DynAt P L I prog exts eret c k env stk fmem sp) := by
  obtain ⟨l₁, l₂, ce, c₁, c₂, hce, hc₁, hc₂, rfl⟩ := compiles_ite hc
  simp only [stmtTemps] at ht
  simp only [stmtExts, List.mem_append] at hex
  have hat' := hat
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hat'
  obtain ⟨hke, hat'⟩ := At.append.mp hat'
  obtain ⟨htest, hat'⟩ := At.cons.mp hat'
  obtain ⟨hjcc, hat'⟩ := At.cons.mp hat'
  obtain ⟨hk₁, hat'⟩ := At.append.mp hat'
  obtain ⟨hjmp, hat'⟩ := At.cons.mp hat'
  obtain ⟨hlab₁, hat'⟩ := At.cons.mp hat'
  obtain ⟨hk₂, hat'⟩ := At.append.mp hat'
  obtain ⟨hlab₂, -⟩ := At.cons.mp hat'
  have hend : j' = j + ce.length + 1 + 1 + c₁.length + 1 + 1 + c₂.length + 1 := by
    rw [hj']; simp; omega
  -- the continuation after each branch
  have hK₂ : CodeK prog exts c k sp (j + ce.length + 1 + 1 + c₁.length + 1 + 1 + c₂.length) :=
    .label hlab₂ (hend ▸ hk)
  have hK₁ : CodeK prog exts c k sp (j + ce.length + 1 + 1 + c₁.length) := .goto hjmp hlab₂ hK₂
  right
  obtain ⟨i0, hi0⟩ := expr_at hce (rest := []) (by simpa using hke)
  refine ⟨ce.length + 1, fun d ctl hD => ?_⟩
  refine (Reach.strict_ex (s := ⟨d, prog.toExecutable.addrOf j⟩) (n := ce.length + (0 + 1 + 1)) hi0 rfl ?_).mono (fun _ h => h) (Nat.le_refl _)
  refine cond_reach (n := 0 + 1) hG hce (At.append.mpr ⟨hke, At.cons.mpr ⟨htest, At.nil⟩⟩) (by omega)
    hD.act.slots rfl fun d₁ hz hsc hdf htk => ?_
  have hD₁ := hD.after_expr hk.frame hsc hdf htk
  refine reach_jcc hG hjcc hlab₁ rfl (fun h => .done ⟨⟨_, by omega, rfl⟩, ?_⟩) (fun h => .done ⟨⟨_, by omega, rfl⟩, ?_⟩)
  · have hv : Flat.evalExpr env e = 0 := hz.mp h
    refine ⟨_, Or.inl ⟨plus_one (Flat.Step.iteF hv), ?_⟩⟩
    simp only [Bnd]
    refine ⟨c, j + ce.length + 1 + 1 + c₁.length + 1 + 1, _, (label_pc hlab₁).symm, sat_of hc₂ hk₂ (by omega) fun e' he' => hex e' (Or.inr he'), hK₂, hA, hD₁⟩
  · have hv : Flat.evalExpr env e ≠ 0 := fun h' => by rw [hz.mpr h'] at h; cases h
    refine ⟨_, Or.inl ⟨plus_one (Flat.Step.iteT hv), ?_⟩⟩
    simp only [Bnd]
    refine ⟨c, _, _, rfl, sat_of hc₁ hk₁ (by omega) fun e' he' => hex e' (Or.inl he'), hK₁, hA, hD₁⟩

theorem bnd_loop (hG : Good I prog) {c : Ctx} {k : Flat.FCont} {env : Flat.FLocals}
    {stk : List Flat.FFrame} {fmem : Flat.FMem} {sp j j' : Nat} {e : Expr} {b : Stmt} {code : Code}
    (hc : Compiles c (.loop e b) code) (hat : At prog j code) (hj' : j' = j + code.length)
    (ht : stmtTemps (.loop e b) < c.fi.temps) (hex : ∀ e' ∈ stmtExts (.loop e b), e' ∈ exts)
    (hk : CodeK prog exts c k sp j') (hA : ActOK P L I c k sp) :
    BndOut fm P L I prog exts eret (.run (.loop e b) k env stk fmem sp) j
      (DynAt P L I prog exts eret c k env stk fmem sp) := by
  have hsat : SAt prog exts c (.loop e b) j j' := ⟨code, hc, hat, hj', ht, hex⟩
  obtain ⟨l₁, l₂, ce, cb, hce, hcb, rfl⟩ := compiles_loop hc
  simp only [stmtTemps] at ht
  simp only [stmtExts] at hex
  have hat' := hat
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hat'
  obtain ⟨hlab₁, hat'⟩ := At.cons.mp hat'
  obtain ⟨hke, hat'⟩ := At.append.mp hat'
  obtain ⟨htest, hat'⟩ := At.cons.mp hat'
  obtain ⟨hjcc, hat'⟩ := At.cons.mp hat'
  obtain ⟨hkb, hat'⟩ := At.append.mp hat'
  obtain ⟨hjmp, hat'⟩ := At.cons.mp hat'
  obtain ⟨hlab₂, -⟩ := At.cons.mp hat'
  have hend : j' = j + 1 + ce.length + 1 + 1 + cb.length + 1 + 1 := by
    rw [hj']; simp; omega
  have hKb : CodeK prog exts c (.loop e b k) sp (j + 1 + ce.length + 1 + 1 + cb.length) :=
    .goto hjmp hlab₁ (.loop hsat hk)
  right
  obtain ⟨i0, hi0⟩ := expr_at hce (rest := []) (by simpa using hke)
  refine ⟨ce.length + 1, fun d ctl hD => ?_⟩
  refine (Reach.strict_ex (s := ⟨d, prog.toExecutable.addrOf j⟩) (n := ce.length + (0 + 1 + 1)) (j := j + 1) hi0 (label_pc hlab₁).symm ?_).mono (fun _ h => h) (Nat.le_refl _)
  refine reach_label hlab₁ rfl ?_
  refine cond_reach (n := 0 + 1) hG hce (At.append.mpr ⟨hke, At.cons.mpr ⟨htest, At.nil⟩⟩) (by omega)
    hD.act.slots rfl fun d₁ hz hsc hdf htk => ?_
  have hD₁ := hD.after_expr hk.frame hsc hdf htk
  refine reach_jcc hG hjcc hlab₂ rfl (fun h => .done ⟨⟨_, by omega, rfl⟩, ?_⟩) (fun h => .done ⟨⟨_, by omega, rfl⟩, ?_⟩)
  · have hv : Flat.evalExpr env e = 0 := hz.mp h
    refine ⟨_, Or.inl ⟨plus_one (Flat.Step.loopF hv), ?_⟩⟩
    simp only [Bnd]
    have := runRel_skip (env := env) (fmem := fmem) (d := d₁) (ctl := ctl) (hend ▸ hk) hA hD₁
    rwa [label_pc hlab₂] at this
  · have hv : Flat.evalExpr env e ≠ 0 := fun h' => by rw [hz.mpr h'] at h; cases h
    refine ⟨_, Or.inl ⟨plus_one (Flat.Step.loopT hv), ?_⟩⟩
    simp only [Bnd]
    exact ⟨c, _, _, rfl, sat_of hcb hkb (by omega) hex, hKb, hA.cont rfl, hD₁.cont rfl rfl⟩

end

end VerifiedCC.Spike.CodegenProof

/-!
# Codegen proof: scopes at the boundary

`scope x n body`: grow the stack by `alignUp n` (probing the new extent),
point `x` at the new `rsp`, run the body; the slots, addressed relative to
`rsp`, are found through the deeper context `c.grow (alignUp n)`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

theorem flat_alignUp (n : Nat) : Flat.alignUp n = Codegen.alignUp n := rfl

theorem alignUp_mod (n : Nat) : Codegen.alignUp n % 8 = 0 := by
  simp [Codegen.alignUp, Codegen.blockAlign, VerifiedCC.Spike.blockAlign]

theorem alignUp_pos {n : Nat} (h : n ≠ 0) : 0 < Codegen.alignUp n := by
  simp only [Codegen.alignUp, Codegen.blockAlign, VerifiedCC.Spike.blockAlign]; omega

theorem SlotsAt.grow {c : Ctx} {env : Flat.FLocals} {sp sz : Nat} {m : DataMem} (h : SlotsAt c env sp m)
    (hsz : sz ≤ sp) : SlotsAt (c.grow sz) env (sp - sz) m := by
  have hov := overhead_eq c.fi
  refine ⟨h.pos, ?_, fun i x hx => ?_, fun j hj => ?_⟩
  · have := h.fit; simp only [Ctx.grow_fi, Ctx.grow_depth]; omega
  · have hil : i < c.fi.slots.length := idxOf_lt hx
    have := h.var i x hx
    have hp := h.pos
    have e : sp - sz + (c.grow sz).slotOff i = sp + c.slotOff i := by
      show sp - sz + (c.fi.overhead + (c.depth + sz) - 16 - 8 * i) = sp + (c.fi.overhead + c.depth - 16 - 8 * i)
      omega
    rw [e]; exact this
  · have := h.temp j hj
    have hj' : j < c.fi.temps := hj
    have e : sp - sz + (c.grow sz).tempOff j = sp + c.tempOff j := by
      show sp - sz + (c.fi.overhead + (c.depth + sz) - 16 - 8 * (c.fi.slots.length + j)) =
        sp + (c.fi.overhead + c.depth - 16 - 8 * (c.fi.slots.length + j))
      omega
    rw [e]; exact this

theorem SlotsAt.shrink {c : Ctx} {env : Flat.FLocals} {sp sz : Nat} {m : DataMem}
    (h : SlotsAt (c.grow sz) env sp m) : SlotsAt c env (sp + sz) m := by
  have hov := overhead_eq c.fi
  refine ⟨h.pos, ?_, fun i x hx => ?_, fun j hj => ?_⟩
  · have := h.fit; simp only [Ctx.grow_fi, Ctx.grow_depth] at this; omega
  · have hil : i < c.fi.slots.length := idxOf_lt hx
    have := h.var i x hx
    have hp : 0 < c.fi.temps := h.pos
    have e : sp + (c.grow sz).slotOff i = sp + sz + c.slotOff i := by
      show sp + (c.fi.overhead + (c.depth + sz) - 16 - 8 * i) = sp + sz + (c.fi.overhead + c.depth - 16 - 8 * i)
      omega
    rw [← e]; exact this
  · have := h.temp j hj
    have hj' : j < c.fi.temps := hj
    have e : sp + (c.grow sz).tempOff j = sp + sz + c.tempOff j := by
      show sp + (c.fi.overhead + (c.depth + sz) - 16 - 8 * (c.fi.slots.length + j)) =
        sp + sz + (c.fi.overhead + c.depth - 16 - 8 * (c.fi.slots.length + j))
      omega
    rw [← e]; exact this

theorem Act.grow {c : Ctx} {env : Flat.FLocals} {R : Nat → Prop} {fmem : Flat.FMem} {d d' : MachineData} {sz : Nat}
    (h : Act c env R fmem d) (hrsp : (d'.regs.get64 .rsp).toNat = (d.regs.get64 .rsp).toNat - sz)
    (hm : d'.dmem = d.dmem) (hsz : sz ≤ (d.regs.get64 .rsp).toNat) : Act (c.grow sz) env R fmem d' := by
  refine ⟨?_, hm ▸ h.mem, fun a h1 h2 => h.frame a (by simp only [Ctx.grow_depth] at h1; omega)
    (by simp only [Ctx.grow_depth, Ctx.grow_fi] at h2; omega), hm ▸ h.top⟩
  rw [slots_iff, hrsp, hm]; exact (slots_iff.mp h.slots).grow hsz

theorem Act.shrink {c : Ctx} {env : Flat.FLocals} {R : Nat → Prop} {fmem : Flat.FMem} {d d' : MachineData} {sz : Nat}
    (h : Act (c.grow sz) env R fmem d) (hrsp : (d'.regs.get64 .rsp).toNat = (d.regs.get64 .rsp).toNat + sz)
    (hm : d'.dmem = d.dmem) : Act c env R fmem d' := by
  refine ⟨?_, hm ▸ h.mem, fun a h1 h2 => h.frame a (by simp only [Ctx.grow_depth]; omega)
    (by simp only [Ctx.grow_depth, Ctx.grow_fi]; omega), hm ▸ h.top⟩
  rw [slots_iff, hrsp, hm]; exact (slots_iff.mp h.slots).shrink

theorem CSave.of_set64 (r : Reg64s) (R : Reg64) (v : BitVec 64) (h1 : R ≠ .rbx) (h2 : R ≠ .rbp) (h3 : R ≠ .r12)
    (h4 : R ≠ .r13) (h5 : R ≠ .r14) (h6 : R ≠ .r15) : CSave.of (r.set64 R v) = CSave.of r := by
  cases R <;> simp_all [Reg64s.set64, CSave.of]

theorem rsp_set64_rsp (r : Reg64s) (v : BitVec 64) : (r.set64 .rsp v).get64 .rsp = v := by
  simp [get64_set64]

theorem rsp_set64_ne (r : Reg64s) (R : Reg64) (v : BitVec 64) (h : R ≠ .rsp) : (r.set64 R v).get64 .rsp = r.get64 .rsp := by
  rw [get64_set64, ite_f (Ne.symm h)]

theorem toNat_add_ofNat {x : BitVec 64} {n : Nat} (h : x.toNat + n < 2 ^ 64) :
    (x + BitVec.ofNat 64 n).toNat = x.toNat + n := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := n) (by omega), Nat.mod_eq_of_lt h]

section
variable {fm : FloatModel} {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64}

theorem bnd_scope (hS : Setup P L I prog exts eret) {c : Ctx} {k : Flat.FCont} {env : Flat.FLocals}
    {stk : List Flat.FFrame} {fmem : Flat.FMem} {sp j j' : Nat} {x : Var} {n : Nat} {b : Stmt} {code : Code}
    (hc : Compiles c (.scope x n b) code) (hat : At prog j code) (hj' : j' = j + code.length)
    (ht : stmtTemps (.scope x n b) < c.fi.temps) (hex : ∀ e' ∈ stmtExts (.scope x n b), e' ∈ exts)
    (hk : CodeK prog exts c k sp j') (hA : ActOK P L I c k sp) :
    BndOut fm P L I prog exts eret (.run (.scope x n b) k env stk fmem sp) j
      (DynAt P L I prog exts eret c k env stk fmem sp) := by
  have hG := hS.good
  obtain ⟨hn0, hng, cx, cb, hcx, hcb, rfl⟩ := compiles_scope hc
  simp only [stmtTemps] at ht
  simp only [stmtExts] at hex
  generalize hsz : Codegen.alignUp n = sz at *
  have hsz0 : 0 < sz := hsz ▸ alignUp_pos hn0
  have hsz8 : sz % 8 = 0 := hsz ▸ alignUp_mod n
  have hat' := hat
  simp only [List.append_assoc, List.cons_append, List.nil_append] at hat'
  obtain ⟨hgrow, hat'⟩ := At.append.mp hat'
  obtain ⟨hmov, hat'⟩ := At.cons.mp hat'
  obtain ⟨hkx, hat'⟩ := At.append.mp hat'
  obtain ⟨hkb, hat'⟩ := At.append.mp hat'
  obtain ⟨hshr, -⟩ := At.cons.mp hat'
  have hcxl : cx.length = 1 := by
    simp only [assignRax] at hcx
    obtain ⟨off, -, hc'⟩ := bind_ok hcx; cases pure_ok hc'; rfl
  have hgl : (grow sz).length = 2 := rfl
  have hend : j' = j + (grow sz).length + 1 + cx.length + cb.length + 1 := by
    rw [hj']; simp [shrink]; omega
  obtain ⟨hf1, hf2⟩ := hk.frame
  have hov := overhead_eq c.fi
  have hglo := hS.guard
  right
  refine ⟨3, fun d ctl hD => ?_⟩
  have hrsp := hD.rsp
  have hstk : I.stackLo ≤ (d.regs.get64 .rsp).toNat := hrsp ▸ hA.lo
  have h0 : prog[j]? = some (.instr (.regular .W64 .W64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat sz)))))) :=
    hgrow.get (i := 0) rfl
  refine Reach1.trans (n := 1) (m := 2) (Q := fun t => ∃ d₁ : MachineData, t = ⟨d₁, prog.toExecutable.addrOf (j + 2)⟩ ∧
      I.stackLo + sz ≤ (d.regs.get64 .rsp).toNat ∧
      d₁.regs = d.regs.set64 .rsp (d.regs.get64 .rsp - BitVec.ofNat 64 sz) ∧ d₁.dmem = d.dmem ∧ d₁.df = d.df)
    (Reach.strict (n := 2) h0 rfl (fun _ ⟨d₁, h, _⟩ => ⟨j + 2, by omega, by rw [h]⟩) <| grow_reach (s := ⟨d, prog.toExecutable.addrOf j⟩) hG hgrow rfl hsz0 hng hglo hstk
      (fun a h1 h2 => hD.glob.stack a h1 (by dsimp only at h2; have := hA.hi; omega)) hD.glob.guard hD.glob.top
      fun hok d₁ hd1 hd2 hd3 => ⟨d₁, rfl, hok, hd1, hd2, hd3⟩) ?_
  rintro _ ⟨d₁, rfl, hok, hd1, hd2, hd3⟩
  have hd1rsp : (d₁.regs.get64 .rsp).toNat = sp - sz := by
    rw [hd1, rsp_set64_rsp, sub_toNat_of_le (by omega), hrsp]
  refine reach_movReg (R := .rax) (S := .rsp) hG hmov rfl ?_
  have hA₁ : Act (c.grow sz) env (Flat.RunReserved k stk) fmem
      { d₁ with regs := d₁.regs.set64 .rax (d₁.regs.get64 .rsp) } :=
    hD.act.grow (by simp only []; rw [rsp_set64_ne _ _ _ (by decide), hd1rsp, hrsp]) hd2 (by omega)
  refine Reach.mono (fun _ h => h) (Nat.le_of_eq hcxl) <| assign_reach (s := ⟨{ d₁ with regs := d₁.regs.set64 .rax (d₁.regs.get64 .rsp) }, prog.toExecutable.addrOf (j + 2 + 1)⟩) (Q := fun m' => Next fm P L I prog exts eret (.run (.scope x n b) k env stk fmem sp) (.run m' ctl)) hG hcx hkx hA₁.slots rfl fun d₂ hs₂ hr₂ hdf₂ hfk₂ => ?_
  refine ⟨_, Or.inl ⟨plus_one (Flat.Step.scope (Nat.pos_of_ne_zero hn0) (by rw [hS.stackLo, flat_alignUp, hsz]; omega)), ?_⟩⟩
  simp only [Bnd]
  rw [flat_alignUp, hsz]
  have hrax : d₁.regs.get64 .rax = d.regs.get64 .rax := by rw [hd1, get64_set64, ite_f (by decide)]
  have hval : (({ d₁ with regs := d₁.regs.set64 .rax (d₁.regs.get64 .rsp) } : MachineData).regs.get64 .rax) =
      BitVec.ofNat 64 (sp - sz) := by
    rw [get64_set64, ite_t rfl, ← hd1rsp, BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [hval] at hs₂
  have hK : CodeK prog exts (c.grow sz) (.endScope sp k) (sp - sz) (j + (grow sz).length + 1 + cx.length + cb.length) := by
    have := CodeK.endScope (prog := prog) (exts := exts) (c := c) (k := k) (sp := sp - sz) hsz0 hsz8
      (by simpa [shrink] using hshr) (by rw [show sp - sz + sz = sp by omega, ← hend]; exact hk)
    rwa [show sp - sz + sz = sp by omega] at this
  have hrs₂ : (d₂.regs.get64 .rsp).toNat = sp - sz := by
    rw [hr₂]; simp only []; rw [rsp_set64_ne _ _ _ (by decide), hd1rsp]
  refine ⟨c.grow sz, j + (grow sz).length + 1 + cx.length, _, by rw [hcxl],
    sat_of hcb hkb (by simp only [Ctx.grow_fi]; omega) hex, hK, ?_, ?_⟩
  · exact ⟨hA.ga, hA.ar, by simp only [Ctx.grow_depth]; have := hA.depth8; omega, hA.hi16,
      by rw [hrsp] at hok; omega, by rw [hrsp] at hok; unfold guardSize at hglo; omega, hA.hi⟩
  · refine ⟨?_, hrs₂, by rw [hdf₂]; simp only []; rw [hd3]; exact hD.df, ?_, ?_⟩
    · refine hA₁.keep hs₂ ?_ hfk₂
      rw [hr₂]
    · refine hD.glob.keep fun a => ?_
      rw [(hfk₂ a).1]; simp only []; rw [hd2]
    · rw [hr₂]; simp only []
      rw [CSave.of_set64 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hd1,
        CSave.of_set64 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
      refine hD.chain.congr (X := 0) (by have := hA.hi16; omega) (fun a => ?_) fun a _ ha' => ?_
      · rw [(hfk₂ a).1]; simp only []; rw [hd2]
      · rw [(hfk₂ a).2 ?_]
        · simp only []; rw [hd2]
        · simp only [rsp_set64_ne _ _ _ (show Reg64.rax ≠ .rsp by decide), hd1rsp, Ctx.grow_depth, Ctx.grow_fi]
          intro ⟨h1, h2⟩
          rcases ha' with ha' | ha'
          · omega
          · have := hD.chain.above a ha'; omega

end

end VerifiedCC.Spike.CodegenProof

/-!
# Codegen proof: returns

`retSeq` pops the frame and returns through the return address at the top
of the frame. For an internal caller the code continues at the caller's
resume code (undo the call's padding, store the result); for the
environment the machine reaches `envRet`. The flat machine's return leaves
the frame overhead holding anything, so the flat memory after the return
can be chosen to agree with the machine's (`frameFill`).
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-- The flat memory that agrees with `m` on `[lo, hi)` and with `fmem` elsewhere. -/
def frameFill (lo hi : Nat) (m : DataMem) (fmem : Flat.FMem) : Flat.FMem :=
  fun a => if lo ≤ a ∧ a < hi then byte m a else fmem a

theorem frameFill_ok {R R' : Nat → Prop} {lo hi : Nat} {fmem : Flat.FMem} {m m' : DataMem}
    (hrel : MemRel R fmem m) (hR : ∀ a, R a → (lo ≤ a ∧ a < hi) ∨ R' a)
    (hmap : ∀ a, (byte m' a).isSome = (byte m a).isSome)
    (heq : ∀ a, ¬ R' a → ¬ (lo ≤ a ∧ a < hi) → byte m' a = byte m a) :
    Flat.FrameMem lo hi fmem (frameFill lo hi m' fmem) ∧ MemRel R' (frameFill lo hi m' fmem) m' := by
  refine ⟨fun a => ⟨fun ha => ?_, fun ha => ?_⟩, fun a => ⟨?_, fun ha => ?_⟩⟩
  · simp only [frameFill, ite_t ha]; rw [hmap, (hrel a).1]
  · simp only [frameFill, ite_f ha]
  · unfold frameFill
    split
    · rfl
    · rw [hmap, (hrel a).1]
  · unfold frameFill
    split
    · rfl
    · rename_i hn
      rw [heq a ha hn]
      exact (hrel a).2 fun hr => (hR a hr).elim hn ha

theorem padOf_eq {c : Ctx} {k : Flat.FCont} {base : Nat} (h1 : k.frame.1 = base + c.depth)
    (h2 : k.frame.2 = k.frame.1 + c.fi.overhead) (h16 : k.frame.2 % 16 = 0) (h8 : base % 8 = 0) :
    base = Flat.frameBase base + padOf c ∧ (padOf c = 0 ∨ padOf c = 8) := by
  have := overhead_eq c.fi
  unfold padOf Flat.frameBase; omega

theorem holds_of {r : Reg64s} {sv : Saved} (h : CSave.of r = CSave.ofSaved sv) (hr : r.rsp.toNat = sv.rsp.toNat) :
    sv.Holds r := by
  simp only [CSave.of, CSave.ofSaved, CSave.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, UInt64.toNat_inj.mp hr⟩

theorem toNat_add_8 {x : BitVec 64} (h : x.toNat + 8 < 2 ^ 64) : (x + 8).toNat = x.toNat + 8 := by
  rw [BitVec.toNat_add]; show (x.toNat + 8) % 2 ^ 64 = _; omega

theorem retAddr_pc {v : Int64} : Int64.ofBitVec (Mem.ofBytes (Mem.bytesOf v.toBitVec)) = v := by
  rw [ofBytes_bytesOf, Int64.ofBitVec_toBitVec]

section
variable {fm : FloatModel} {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64} {ctl : List Ctl} {stk : Prop}

/-- The caller's resume code: undo the padding, store `rax` in `x`. -/
theorem resume_reach (hG : Good I prog) {c : Ctx} {env : Flat.FLocals} {x : Var} {cx : Code} {base jr : Nat}
    {s : MachineState} {Q : MachineState → Prop}
    (hcx : assignRax c x = .ok cx) (hat : At prog jr (padAdd c ++ cx)) (hpc : s.pc = prog.toExecutable.addrOf jr)
    (hpad : base = Flat.frameBase base + padOf c) (hpad8 : padOf c = 0 ∨ padOf c = 8)
    (hrsp : (s.data.regs.get64 .rsp).toNat = Flat.frameBase base) (hsl : SlotsAt c env base s.data.dmem)
    (hb : base < 2 ^ 64)
    (hQ : ∀ d : MachineData, Slots c (env.set x (s.data.regs.get64 .rax)) d → (d.regs.get64 .rsp).toNat = base →
      CSave.of d.regs = CSave.of s.data.regs → d.df = s.data.df → FrameKeeps c base s.data.dmem d.dmem →
      d.regs.get64 .rax = s.data.regs.get64 .rax →
      Q ⟨d, prog.toExecutable.addrOf (jr + (padAdd c ++ cx).length)⟩) :
    Reach I ctl stk Q 2 s := by
  have hcxl : cx.length = 1 := by
    simp only [assignRax] at hcx
    obtain ⟨off, -, hc'⟩ := bind_ok hcx; cases pure_ok hc'; rfl
  obtain ⟨hpa, hkx⟩ := At.append.mp hat
  by_cases h0 : padOf c = 0
  · have hpe : padAdd c = [] := by simp [padAdd, h0]
    rw [hpe] at hkx hQ
    simp only [List.length_nil, Nat.add_zero, List.nil_append] at hkx hQ
    have hbe : Flat.frameBase base = base := by omega
    rw [hbe] at hrsp
    have hs : Slots c env s.data := by rw [slots_iff, hrsp]; exact hsl
    refine Reach.mono (fun _ h => h) (by omega) <| assign_reach hG hcx hkx hs hpc fun d h1 h2 h3 h4 => ?_
    exact hQ d h1 (by rw [h2, hrsp]) (by rw [h2]) h3 (by rw [hrsp] at h4; exact h4) (by rw [h2])
  · have h8 : padOf c = 8 := by omega
    have hpe : padAdd c = shrink 8 := by simp [padAdd, h8]
    rw [hpe] at hkx hpa hQ
    have hadd := hpa.get (i := 0) rfl
    refine reach_addRsp hG hadd hpc fun d₁ ⟨hr1, hm1, hdf1⟩ => ?_
    have hrsp1 : (d₁.regs.get64 .rsp).toNat = base := by
      rw [hr1, rsp_set64_rsp, toNat_add_ofNat (by omega), hrsp]; omega
    have hs : Slots c env d₁ := by rw [slots_iff, hrsp1, hm1]; exact hsl
    refine Reach.mono (fun _ h => h) (by omega) <| assign_reach hG hcx hkx hs rfl fun d h1 h2 h3 h4 => ?_
    have hrax : d₁.regs.get64 .rax = s.data.regs.get64 .rax := by rw [hr1, get64_set64, ite_f (by decide)]
    rw [hrax] at h1
    refine cast_pc (by simp [shrink]; omega) (hQ d h1 (by rw [h2, hrsp1]) ?_ (h3.trans hdf1) ?_ (by rw [h2, hrax]))
    · rw [h2, hr1, CSave.of_set64 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
    · rw [hrsp1, hm1] at h4; exact h4

theorem plus_two {s s' s'' : Flat.FState} (h₁ : Flat.Step fm P L s none s') (h₂ : Flat.Step fm P L s' none s'') :
    Plus (Flat.lts fm P L) s [] s'' := by
  simpa using Plus.step (L := Flat.lts fm P L) h₁ (star_one h₂)

/-- The return sequence. -/
theorem ret_reach (hS : Setup P L I prog exts eret) {c : Ctx} {k : Flat.FCont} {env : Flat.FLocals}
    {stk : List Flat.FFrame} {fmem : Flat.FMem} {sp j : Nat} {d : MachineData} {ctl : List Ctl} {v : BitVec 64}
    {s : Flat.FState}
    (hat : At prog j (retSeq c)) (hfr : k.frame.1 = sp + c.depth ∧ k.frame.2 = k.frame.1 + c.fi.overhead)
    (hA : ActOK P L I c k sp) (hD : Dyn P L I prog exts eret c k env stk fmem sp d ctl)
    (hv : d.regs.get64 .rax = v)
    (hstep : ∀ fmem', Flat.FrameMem k.frame.1 k.frame.2 fmem fmem' →
      Flat.Step fm P L s none (.ret v stk fmem' k.base)) :
    Reach I ctl (SilentStuck fm P L s) (fun m' => Next fm P L I prog exts eret s (.run m' ctl)) 5
      ⟨d, prog.toExecutable.addrOf j⟩ := by
  have hG := hS.good
  obtain ⟨hf1, hf2⟩ := hfr
  have hov := overhead_eq c.fi
  have hrsp := hD.rsp
  have htop := hS.top
  have hhi := hA.hi
  have h0 : prog[j]? = some (i64 (.add (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat (c.fi.overhead - 8 + c.depth)))))) :=
    hat.get (i := 0) rfl
  have h1 : prog[j + 1]? = some (i64 (w := .W64) .ret) := hat.get (i := 1) rfl
  refine reach_addRsp hG h0 rfl fun d₁ ⟨hr1, hm1, hdf1⟩ => ?_
  have hrsp1 : (d₁.regs.get64 .rsp).toNat = k.frame.2 - 8 := by
    rw [hr1, rsp_set64_rsp]; dsimp only; rw [toNat_add_ofNat (by omega), hrsp]; omega
  have hcs1 : CSave.of d₁.regs = CSave.of d.regs := by
    rw [hr1, CSave.of_set64 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  have hrax1 : d₁.regs.get64 .rax = v := by rw [hr1, get64_set64, ite_f (by decide), hv]
  -- the state after `ret`, at the return address `ra`
  have after : ∀ ra : Int64, RetAddr d.dmem (k.frame.2 - 8) ra →
      (∀ d₂ : MachineData, d₂.regs = d₁.regs.set64 .rsp (d₁.regs.get64 .rsp + 8) → d₂.dmem = d.dmem →
        d₂.df = d.df → (d₂.regs.get64 .rsp).toNat = k.frame.2 → CSave.of d₂.regs = CSave.of d.regs →
        d₂.regs.get64 .rax = v → Reach I ctl (SilentStuck fm P L s)
          (fun m' => Next fm P L I prog exts eret s (.run m' ctl)) 3 ⟨d₂, ra⟩) →
      Reach I ctl (SilentStuck fm P L s) (fun m' => Next fm P L I prog exts eret s (.run m' ctl)) (3 + 1)
        ⟨d₁, prog.toExecutable.addrOf (j + 1)⟩ := by
    intro ra hra hK
    refine reach_ret hG h1 rfl (by rw [hrsp1, hm1]; exact hra) ?_
    rw [retAddr_pc]
    refine hK _ rfl hm1 hdf1 ?_ ?_ ?_
    · simp only []; rw [rsp_set64_rsp, toNat_add_8 (by omega), hrsp1]; omega
    · simp only []; rw [CSave.of_set64 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcs1]
    · simp only []; rw [get64_set64, ite_f (by decide), hrax1]
  have hch := hD.chain
  have hab := hch.above
  cases hch with
  | internal hra hres hsl hhib hsub =>
    rename_i x k' env' stk' c' jr
    refine after _ hra fun d₂ hr2 hm2 hdf2 hrsp2 hcs2 hrax2 => ?_
    obtain ⟨h1', h2', h8', h16', h16''⟩ := Resume.frame hres
    obtain ⟨cx, hcx, hatr, hkr, hAr⟩ := hres
    have hhi' := hAr.hi
    obtain ⟨hpad, hpad8⟩ := padOf_eq h1' h2' h16' h8'
    have hov' := overhead_eq c'.fi
    refine Reach.mono (fun _ h => h) (by omega) <| resume_reach hG hcx hatr rfl hpad hpad8
      (by rw [hrsp2, hhib]) (by rw [hm2]; exact hsl) (by omega) fun d₃ hs3 hrsp3 hcs3 hdf3 hfk3 hrax3 => ?_
    rw [hrax2] at hs3
    have hRR : ∀ a, Flat.RunReserved k (.internal x k' env' :: stk') a →
        (k.frame.1 ≤ a ∧ a < k.frame.2) ∨ Flat.RunReserved k' stk' a := by
      intro a ha; simpa [Flat.RunReserved, Flat.StackReserved] using ha
    have hmap3 : ∀ a, (byte d₃.dmem a).isSome = (byte d.dmem a).isSome := fun a => by rw [(hfk3 a).1, hm2]
    obtain ⟨hFM, hMR⟩ := frameFill_ok hD.act.mem hRR hmap3 fun a hR hn => by
      rw [(hfk3 a).2 fun ⟨h1, h2⟩ => hR (Or.inl ⟨by omega, by omega⟩), hm2]
    refine ⟨_, Or.inl ⟨plus_two (hstep _ hFM) Flat.Step.retInternal, ?_⟩⟩
    simp only [Bnd]
    refine runRel_skip hkr hAr ⟨⟨hs3, hMR, fun a h1 h2 => ?_, hD.glob.keep hmap3 |>.top⟩, hrsp3,
      by rw [hdf3, hdf2]; exact hD.df, hD.glob.keep hmap3, ?_⟩
    · simp only [Flat.RunReserved]; left; rw [hrsp3] at h1 h2; omega
    · rw [hcs3, hcs2]
      refine hsub.congr (X := 0) (by omega) hmap3 fun a _ ha => ?_
      rw [(hfk3 a).2, hm2]
      intro ⟨h1, h2⟩
      rcases ha with ha | ha
      · omega
      · have := hsub.above a ha; omega
  | top hra hsv hcs hb =>
    rename_i sv
    refine after _ hra fun d₂ hr2 hm2 hdf2 hrsp2 hcs2 hrax2 => .done ?_
    have hmap : ∀ a, (byte d₂.dmem a).isSome = (byte d.dmem a).isSome := fun a => by rw [hm2]
    obtain ⟨hFM, hMR⟩ := frameFill_ok (R' := Flat.StackReserved [] k.base) hD.act.mem
      (fun a ha => by simpa [Flat.RunReserved, Flat.StackReserved] using ha) hmap fun a _ _ => by rw [hm2]
    refine ⟨_, Or.inl ⟨plus_one (hstep _ hFM), ?_⟩⟩
    simp only [Bnd]
    refine ⟨sv, [], rfl, rfl, hrax2, holds_of (by rw [hcs2, hcs]) (by rw [hsv]; exact hrsp2), by rw [hdf2]; exact hD.df,
      hD.glob.keep hmap, hMR, ?_⟩
    exact ⟨hb, rfl⟩
  | pending hra hsv hcs hle hp hsub =>
    rename_i x k' env' stk' ctl' sv sv' c' jr
    refine after _ hra fun d₂ hr2 hm2 hdf2 hrsp2 hcs2 hrax2 => .done ?_
    have hmap : ∀ a, (byte d₂.dmem a).isSome = (byte d.dmem a).isSome := fun a => by rw [hm2]
    obtain ⟨hFM, hMR⟩ := frameFill_ok (R' := Flat.StackReserved (.pending x k' env' :: stk') k.base) hD.act.mem
      (fun a ha => by simpa [Flat.RunReserved] using ha) hmap fun a _ _ => by rw [hm2]
    refine ⟨_, Or.inl ⟨plus_one (hstep _ hFM), ?_⟩⟩
    simp only [Bnd]
    refine ⟨sv, _, rfl, rfl, hrax2, holds_of (by rw [hcs2, hcs]) (by rw [hsv]; exact hrsp2), by rw [hdf2]; exact hD.df,
      hD.glob.keep hmap, hMR, ?_⟩
    rw [hm2]
    exact ⟨c', jr, sv', ctl', rfl, hp, hsub⟩

/-- `return e`: evaluate `e`, then the return sequence. -/
theorem bnd_ret (hS : Setup P L I prog exts eret) {c : Ctx} {k : Flat.FCont} {env : Flat.FLocals}
    {stk : List Flat.FFrame} {fmem : Flat.FMem} {sp j j' : Nat} {e : Expr} {code : Code}
    (hc : Compiles c (.ret e) code) (hat : At prog j code)
    (ht : stmtTemps (.ret e) < c.fi.temps) (hk : CodeK prog exts c k sp j') (hA : ActOK P L I c k sp) :
    BndOut fm P L I prog exts eret (.run (.ret e) k env stk fmem sp) j
      (DynAt P L I prog exts eret c k env stk fmem sp) := by
  obtain ⟨ce, hce, rfl⟩ := compiles_ret hc
  simp only [stmtTemps] at ht
  obtain ⟨hke, hkr⟩ := At.append.mp hat
  right
  have hG := hS.good
  obtain ⟨i0, hi0⟩ := expr_at hce hat
  have hcl := expr_len hce
  refine ⟨ce.length - 1 + 5, fun d ctl hD => ?_⟩
  refine Reach1.trans (Q := fun t => ∃ d₁ : MachineData, t = ⟨d₁, prog.toExecutable.addrOf (j + ce.length)⟩ ∧
        d₁.regs.get64 .rax = Flat.evalExpr env e ∧ Scratch d.regs d₁.regs ∧ d₁.df = d.df ∧
        TempKeeps c 0 (d.regs.get64 .rsp).toNat d.dmem d₁.dmem)
    (Reach.strict hi0 rfl (fun _ ⟨d₁, h, _⟩ => ⟨j + ce.length, by omega, by rw [h]⟩) <|
      expr_reach hG c env e 0 j ce ⟨d, _⟩ _ hce hke (by omega) hD.act.slots rfl
      fun d₁ h1 h2 h3 h4 => ⟨d₁, rfl, h1, h2, h3, h4⟩) ?_
  rintro _ ⟨d₁, rfl, h1, h2, h3, h4⟩
  exact ret_reach hS hkr hk.frame hA (hD.after_expr hk.frame h2 h3 h4) h1 fun fmem' hfm => Flat.Step.ret hfm

/-- Falling off the end of a function: return 0. -/
theorem bnd_skipStop (hS : Setup P L I prog exts eret) {c : Ctx} {sp' sp j : Nat} {env : Flat.FLocals}
    {stk : List Flat.FFrame} {fmem : Flat.FMem}
    (h0 : c.depth = 0) (hat : At prog j (movRaxImm 0 :: retSeq c))
    (hA : ActOK P L I c (.stop sp' sp (sp + c.fi.overhead)) sp) :
    BndOut fm P L I prog exts eret (.run .skip (.stop sp' sp (sp + c.fi.overhead)) env stk fmem sp) j
      (DynAt P L I prog exts eret c (.stop sp' sp (sp + c.fi.overhead)) env stk fmem sp) := by
  have hk : CodeK prog exts c (.stop sp' sp (sp + c.fi.overhead)) sp j := .stop h0 hat
  obtain ⟨hmov, hkr⟩ := At.cons.mp hat
  right
  refine ⟨0 + 5, fun d ctl hD => ?_⟩
  refine Reach1.trans (Q := fun t => t = ⟨{ d with regs := d.regs.set64 .rax 0 }, prog.toExecutable.addrOf (j + 1)⟩)
    (Reach.strict (n := 1) hmov rfl (fun _ h => ⟨j + 1, by omega, by rw [h]⟩) <|
      reach_movImm (R := .rax) hS.good hmov rfl (.done rfl)) ?_
  rintro _ rfl
  refine ret_reach hS hkr hk.frame hA
    (hD.after_expr (dd := 0) hk.frame (Scratch.set_rax _ _) rfl (MemKeeps.refl _ _ _)) ?_
    fun fmem' hfm => Flat.Step.skipStop hfm
  show (d.regs.set64 .rax 0).get64 .rax = 0
  rw [get64_set64]; rfl

end

end VerifiedCC.Spike.CodegenProof

/-!
# Codegen proof: arguments and parameters

`argsCode` evaluates the arguments into the temporaries; `argLoads` loads
the argument registers from them. On the callee's side, `zeroSlots` zeroes
the variable slots and `paramStores` stores the argument registers into the
parameters' slots, so the slots then hold `bindParams`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-- The temporaries the arguments from the `i`-th on need. -/
def ArgsFit (c : Ctx) : Nat → List Expr → Prop
  | _, [] => True
  | i, a :: as => i + max 1 (exprTemps a) ≤ c.fi.temps ∧ ArgsFit c (i + 1) as

theorem CSave.of_keep {r r' : Reg64s}
    (h : ∀ R, R = .rbx ∨ R = .rbp ∨ R = .r12 ∨ R = .r13 ∨ R = .r14 ∨ R = .r15 → r'.get64 R = r.get64 R) :
    CSave.of r' = CSave.of r := by
  simp only [CSave.of, CSave.mk.injEq]
  exact ⟨toBitVec_inj64 (h .rbx (by simp)), toBitVec_inj64 (h .rbp (by simp)),
    toBitVec_inj64 (h .r12 (by simp)), toBitVec_inj64 (h .r13 (by simp)),
    toBitVec_inj64 (h .r14 (by simp)), toBitVec_inj64 (h .r15 (by simp))⟩

/-- Load one argument register from a temporary. -/
def loadArg (c : Ctx) (p : Reg64 × Nat) : Directive :=
  i64 (.mov (.reg (.low p.1 .W64)) (.mem (atRsp (c.tempOff p.2))))

theorem argLoads_eq (c : Ctx) (n : Nat) : argLoads c n = (Codegen.argRegs.zip (List.range n)).map (loadArg c) := by
  unfold argLoads; exact List.map_congr_left fun p _ => rfl

theorem argRegs_get (r : Reg64s) (t : Nat) (ht : t < 6) :
    (X64.argRegs r)[t]'(by simp [X64.argRegs]; omega) = r.get64 (Codegen.argRegs[t]'(by simp [Codegen.argRegs]; omega)) := by
  match t, ht with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ => rfl

theorem argRegs_take {r : Reg64s} {vs : List (BitVec 64)} (h6 : vs.length ≤ 6)
    (h : ∀ t (ht : t < vs.length), r.get64 (Codegen.argRegs[t]'(by simp [Codegen.argRegs]; omega)) = vs[t]) :
    (X64.argRegs r).take vs.length = vs := by
  apply List.ext_getElem
  · simp [X64.argRegs]; omega
  · intro t h1 h2
    rw [List.getElem_take, argRegs_get r t (by omega), h t h2]

theorem argRegs_nodup : (Codegen.argRegs).Nodup := by decide

theorem mem_argRegs {R : Reg64} (h : R ∈ Codegen.argRegs) :
    R = .rdi ∨ R = .rsi ∨ R = .rdx ∨ R = .rcx ∨ R = .r8 ∨ R = .r9 := by
  simpa [Codegen.argRegs] using h

section
variable {I : Image} {ctl : List Ctl} {stk : Prop} {prog : Program} [l : WellFormedLayout prog]

theorem args_reach (hG : Good I prog) (c : Ctx) (env : Flat.FLocals) :
    ∀ (as : List Expr) (i k : Nat) (code : Code) (s : MachineState) (Q : MachineState → Prop),
    argsCode c i as = .ok code → At prog k code → ArgsFit c i as →
    Slots c env s.data → s.pc = prog.toExecutable.addrOf k →
    (∀ d : MachineData, Scratch s.data.regs d.regs → d.df = s.data.df →
      TempKeeps c i (s.data.regs.get64 .rsp).toNat s.data.dmem d.dmem →
      (∀ t (h : t < as.length), Flat.readBytes (byte d.dmem)
        ((s.data.regs.get64 .rsp).toNat + c.tempOff (i + t)) 8 = some (Mem.bytesOf (Flat.evalExpr env as[t]))) →
      Q ⟨d, prog.toExecutable.addrOf (k + code.length)⟩) →
    Reach I ctl stk Q code.length s := by
  intro as
  induction as with
  | nil =>
    intro i k code s Q hc hk hf hs hpc hQ
    simp only [argsCode] at hc; cases pure_ok hc
    obtain ⟨sd, spc⟩ := s
    dsimp only at hpc; subst hpc
    exact .done (hQ sd (Scratch.refl _) rfl (MemKeeps.refl _ _ _) fun t h => absurd h (Nat.not_lt_zero _))
  | cons a as ih =>
    intro i k code s Q hc hk hf hs hpc hQ
    simp only [argsCode] at hc
    obtain ⟨ca, hca, hc⟩ := bind_ok hc
    obtain ⟨cr, hcr, hc⟩ := bind_ok hc
    cases pure_ok hc
    obtain ⟨hf1, hf2⟩ := hf
    have hti : i < c.fi.temps := by omega
    simp only [List.append_assoc, List.cons_append, List.nil_append] at hk ⊢
    obtain ⟨hka, hk⟩ := At.append.mp hk
    obtain ⟨hst, hkr⟩ := At.cons.mp hk
    rw [show (ca ++ storeRax (c.tempOff i) :: cr).length = ca.length + (cr.length + 1) by
      simp only [List.length_append, List.length_cons]]
    have hfit := hs.fit
    have hto := tempOff_eq c hti
    rw [overhead_eq] at hfit
    refine Reach.trans (Q := fun t => ∃ d₁ : MachineData, t = ⟨d₁, prog.toExecutable.addrOf (k + ca.length)⟩ ∧
        d₁.regs.get64 .rax = Flat.evalExpr env a ∧ Scratch s.data.regs d₁.regs ∧ d₁.df = s.data.df ∧
        TempKeeps c i (s.data.regs.get64 .rsp).toNat s.data.dmem d₁.dmem)
      (expr_reach hG c env a i k ca s _ hca hka (by omega) hs hpc fun d h1 h2 h3 h4 => ⟨d, rfl, h1, h2, h3, h4⟩) ?_
    rintro _ ⟨d₁, rfl, ha1, ha2, ha3, ha4⟩
    have hr1 := scratch_rsp ha2
    have hs1 : Slots c env d₁ := hs.keep hr1 (ha4.mono (Nat.zero_le _))
    obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp (hs1.temp i hti)
    refine reach_store8 (R := .rax) (B := .rsp) hG hst rfl hold ?_
    have hkst := hs1.store_temp hti (d₁.regs.get64 .rax) hold
    have hs2 := hs1.keep (d' := { d₁ with dmem := Mem.storeInt d₁.dmem (BitVec.ofNat 64
      ((d₁.regs.get64 .rsp).toNat + c.tempOff i)) 8 (d₁.regs.get64 .rax).toInt }) rfl (hkst.mono (Nat.zero_le _))
    refine ih (i + 1) (k + ca.length + 1) cr _ _ hcr hkr hf2 hs2 rfl fun d h1 h2 h3 h4 => ?_
    refine cast_pc (by simp; omega) (hQ d (ha2.trans h1) (by rw [h2, ha3]) ?_ fun t ht => ?_)
    · refine ha4.trans ?_
      rw [← hr1]
      exact hkst.trans (h3.mono (Nat.le_succ _))
    · dsimp only at h3 h4
      rw [hr1] at h3 h4
      cases t with
      | zero =>
        rw [Nat.add_zero, h3.readBytes_temp hti, readBytes_storeInt8 _ _ _ (by omega), ha1]; rfl
      | succ t =>
        have := h4 t (by simpa using ht)
        rw [show i + 1 + t = i + (t + 1) by omega] at this
        simpa using this

theorem loads_reach (hG : Good I prog) (c : Ctx) (v : Nat → BitVec 64) :
    ∀ (ps : List (Reg64 × Nat)) (k : Nat) (s : MachineState) (Q : MachineState → Prop),
    At prog k (ps.map (loadArg c)) → s.pc = prog.toExecutable.addrOf k →
    (∀ p ∈ ps, Flat.readBytes (byte s.data.dmem) ((s.data.regs.get64 .rsp).toNat + c.tempOff p.2) 8 =
      some (Mem.bytesOf (v p.2))) →
    (ps.map Prod.fst).Nodup → (∀ p ∈ ps, p.1 ≠ .rsp) →
    (∀ d : MachineData, d.dmem = s.data.dmem → d.df = s.data.df →
      (∀ R, R ∉ ps.map Prod.fst → d.regs.get64 R = s.data.regs.get64 R) →
      (∀ p ∈ ps, d.regs.get64 p.1 = v p.2) →
      Q ⟨d, prog.toExecutable.addrOf (k + ps.length)⟩) →
    Reach I ctl stk Q ps.length s := by
  intro ps
  induction ps with
  | nil =>
    intro k s Q hk hpc hr hnd hsp hQ
    obtain ⟨sd, spc⟩ := s
    dsimp only at hpc; subst hpc
    exact .done (hQ sd rfl rfl (fun _ _ => rfl) fun p hp => absurd hp (List.not_mem_nil))
  | cons p ps ih =>
    intro k s Q hk hpc hr hnd hsp hQ
    obtain ⟨h0, hk'⟩ := At.cons.mp hk
    have hp1 : p.1 ≠ .rsp := hsp p (List.mem_cons_self ..)
    simp only [List.map_cons, List.nodup_cons] at hnd
    refine reach_load8 (R := p.1) (B := .rsp) hG h0 hpc (hr p (List.mem_cons_self ..)) ?_
    have hrsp : (s.data.regs.set64 p.1 (Mem.ofBytes (Mem.bytesOf (v p.2)))).get64 .rsp = s.data.regs.get64 .rsp :=
      rsp_set64_ne _ _ _ hp1
    refine ih (k + 1) _ _ hk' rfl (fun q hq => ?_) hnd.2 (fun q hq => hsp q (List.mem_cons_of_mem _ hq))
      fun d h1 h2 h3 h4 => ?_
    · simp only []; rw [hrsp]; exact hr q (List.mem_cons_of_mem _ hq)
    · refine cast_pc (by simp; omega) (hQ d h1 h2 (fun R hR => ?_) fun q hq => ?_)
      · simp only [List.map_cons, List.mem_cons, not_or] at hR
        rw [h3 R hR.2]; simp only []; rw [get64_set64, ite_f hR.1]
      · rcases List.mem_cons.mp hq with rfl | hq
        · rw [h3 q.1 hnd.1]; simp only []; rw [get64_set64, ite_t rfl, ofBytes_bytesOf]
        · exact h4 q hq

theorem Slots.congr_env {c : Ctx} {env env' : Flat.FLocals} {d : MachineData} (h : Slots c env d)
    (he : ∀ y i, c.fi.slots.idxOf? y = some i → env' y = env y) : Slots c env' d :=
  ⟨h.pos, h.fit, fun i x hx => by rw [he x i hx]; exact h.var i x hx, h.temp⟩

/-- Store register `R` in variable slot `i`. -/
theorem storeSlot_reach (hG : Good I prog) {c : Ctx} {env : Flat.FLocals} {R : Reg64} {i k : Nat}
    {s : MachineState} {Q : MachineState → Prop}
    (hk : prog[k]? = some (i64 (.mov (.mem (atRsp (c.slotOff i))) (.reg (.low R .W64)))))
    (hi : i < c.fi.slots.length) (hs : Slots c env s.data) (hpc : s.pc = prog.toExecutable.addrOf k)
    (hm : (Flat.readBytes (byte s.data.dmem) ((s.data.regs.get64 .rsp).toNat + c.slotOff i) 8).isSome)
    (hQ : ∀ d : MachineData,
      Slots c (fun y => if c.fi.slots.idxOf? y = some i then s.data.regs.get64 R else env y) d →
      d.regs = s.data.regs → d.df = s.data.df → FrameKeeps c (s.data.regs.get64 .rsp).toNat s.data.dmem d.dmem →
      Q ⟨d, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q 1 s := by
  have hfit := hs.fit
  rw [overhead_eq] at hfit
  have hsi := slotOff_eq c (i := i) (by omega)
  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hm
  refine reach_store8 (R := R) (B := .rsp) hG hk hpc hold (.done ?_)
  have hkeep : MemKeeps ((s.data.regs.get64 .rsp).toNat + c.slotOff i)
      ((s.data.regs.get64 .rsp).toNat + c.slotOff i + 8) s.data.dmem
      (Mem.storeInt s.data.dmem (BitVec.ofNat 64 ((s.data.regs.get64 .rsp).toNat + c.slotOff i)) 8
        (s.data.regs.get64 R).toInt) :=
    MemKeeps.store8 _ hold (by omega) (Nat.le_refl _) (Nat.le_refl _)
  refine hQ _ ⟨hs.pos, hs.fit, fun j y hy => ?_, fun j hj => ?_⟩ rfl rfl
    (hkeep.mono (by omega) (by rw [overhead_eq]; omega))
  · dsimp only
    by_cases hyx : j = i
    · subst hyx
      rw [hy, if_pos rfl]; exact readBytes_storeInt8 _ _ _ (by omega)
    · rw [hy, if_neg (fun h => hyx (Option.some.inj h))]
      have := slot_disj c (i := i) (j := j) (by omega) (by have := idxOf_lt hy; omega) (Ne.symm hyx)
      rw [hkeep.readBytes (by omega)]
      exact hs.var j y hy
  · dsimp only; exact hkeep.readBytes_isSome (hs.temp j hj)

/-- Store `rax` in the slots `is`. -/
theorem stores_reach (hG : Good I prog) (c : Ctx) :
    ∀ (is : List Nat) (k : Nat) (s : MachineState) (Q : MachineState → Prop),
    At prog k (is.map fun i => storeRax (c.slotOff i)) → s.pc = prog.toExecutable.addrOf k →
    (∀ i ∈ is, i < c.fi.slots.length) →
    (∀ i, i < c.fi.slots.length →
      (Flat.readBytes (byte s.data.dmem) ((s.data.regs.get64 .rsp).toNat + c.slotOff i) 8).isSome) →
    (s.data.regs.get64 .rsp).toNat + c.fi.overhead + c.depth ≤ 2 ^ 64 →
    (∀ d : MachineData, d.regs = s.data.regs → d.df = s.data.df →
      FrameKeeps c (s.data.regs.get64 .rsp).toNat s.data.dmem d.dmem →
      (∀ i, i < c.fi.slots.length → Flat.readBytes (byte d.dmem) ((s.data.regs.get64 .rsp).toNat + c.slotOff i) 8 =
        if i ∈ is then some (Mem.bytesOf (s.data.regs.get64 .rax))
        else Flat.readBytes (byte s.data.dmem) ((s.data.regs.get64 .rsp).toNat + c.slotOff i) 8) →
      Q ⟨d, prog.toExecutable.addrOf (k + is.length)⟩) →
    Reach I ctl stk Q is.length s := by
  intro is
  induction is with
  | nil =>
    intro k s Q hk hpc hi hm hfit hQ
    obtain ⟨sd, spc⟩ := s
    dsimp only at hpc; subst hpc
    exact .done (hQ sd rfl rfl (MemKeeps.refl _ _ _) fun i _ => by simp)
  | cons i₀ is ih =>
    intro k s Q hk hpc hi hm hfit hQ
    obtain ⟨h0, hk'⟩ := At.cons.mp hk
    have hi₀ : i₀ < c.fi.slots.length := hi i₀ (List.mem_cons_self ..)
    have hfit' := hfit
    rw [overhead_eq] at hfit'
    have hsi := slotOff_eq c (i := i₀) (by omega)
    obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp (hm i₀ hi₀)
    refine reach_store8 (R := .rax) (B := .rsp) hG h0 hpc hold ?_
    have hkeep : MemKeeps ((s.data.regs.get64 .rsp).toNat + c.slotOff i₀)
        ((s.data.regs.get64 .rsp).toNat + c.slotOff i₀ + 8) s.data.dmem
        (Mem.storeInt s.data.dmem (BitVec.ofNat 64 ((s.data.regs.get64 .rsp).toNat + c.slotOff i₀)) 8
          (s.data.regs.get64 .rax).toInt) :=
      MemKeeps.store8 _ hold (by omega) (Nat.le_refl _) (Nat.le_refl _)
    refine ih (k + 1) _ _ hk' rfl (fun i h => hi i (List.mem_cons_of_mem _ h))
      (fun i h => hkeep.readBytes_isSome (hm i h)) hfit fun d h1 h2 h3 h4 => ?_
    refine cast_pc (by simp; omega) (hQ d h1 h2 ?_ fun i hi' => ?_)
    · exact (hkeep.mono (by omega) (by rw [overhead_eq]; omega)).trans h3
    · dsimp only at h4
      rw [h4 i hi']
      by_cases hin : i ∈ is
      · simp [hin]
      · by_cases he : i = i₀
        · subst he; simp [hin]; exact readBytes_storeInt8 _ _ _ (by omega)
        · simp only [hin, if_false, List.mem_cons, he, false_or]
          have := slot_disj c (i := i₀) (j := i) (by omega) (by omega) (Ne.symm he)
          exact hkeep.readBytes (by omega)

/-- `zeroSlots`: every variable slot holds 0. -/
theorem zero_reach (hG : Good I prog) {c : Ctx} {k : Nat} {s : MachineState} {Q : MachineState → Prop}
    (hk : At prog k (zeroSlots c)) (hpc : s.pc = prog.toExecutable.addrOf k) (hpos : 0 < c.fi.temps)
    (hm : ∀ a, (s.data.regs.get64 .rsp).toNat + c.depth ≤ a →
      a < (s.data.regs.get64 .rsp).toNat + c.depth + c.fi.overhead → (byte s.data.dmem a).isSome)
    (hfit : (s.data.regs.get64 .rsp).toNat + c.fi.overhead + c.depth ≤ 2 ^ 64)
    (hQ : ∀ d : MachineData, Slots c (fun _ => 0) d → d.regs = s.data.regs.set64 .rax 0 → d.df = s.data.df →
      FrameKeeps c (s.data.regs.get64 .rsp).toNat s.data.dmem d.dmem →
      Q ⟨d, prog.toExecutable.addrOf (k + (zeroSlots c).length)⟩) :
    Reach I ctl stk Q (zeroSlots c).length s := by
  obtain ⟨h0, hk'⟩ := At.cons.mp hk
  refine reach_movImm (R := .rax) hG h0 hpc ?_
  have hlen : (zeroSlots c).length = (List.range c.fi.slots.length).length + 1 := by simp [zeroSlots]
  have hfo := overhead_eq c.fi
  refine Reach.mono (fun _ h => h) (by simp) <| stores_reach hG c (List.range c.fi.slots.length) (k + 1) _ _ (by simpa [zeroSlots, List.map_map] using hk')
    rfl (fun i h => List.mem_range.mp h) (fun i hi => ?_) (by simp only []; rw [rsp_set64_ne _ _ _ (by decide)]; exact hfit) fun d h1 h2 h3 h4 => ?_
  · have := slotOff_eq c (i := i) (by omega)
    refine readBytes_isSome fun j hj => ?_
    simp only [] at *
    rw [rsp_set64_ne _ _ _ (by decide)]
    exact hm _ (by omega) (by omega)
  · simp only [] at h1 h2 h3 h4
    rw [rsp_set64_ne _ _ _ (by decide)] at h3 h4
    refine cast_pc (by rw [hlen]; omega) (hQ d ⟨hpos, ?_, fun i x hx => ?_, fun j hj => ?_⟩ h1 h2 h3)
    · rw [h1, rsp_set64_ne _ _ _ (by decide)]; exact hfit
    · have hil := idxOf_lt hx
      rw [h1, rsp_set64_ne _ _ _ (by decide), h4 i hil, if_pos (List.mem_range.mpr hil), get64_set64, if_pos rfl]
    · rw [h1, rsp_set64_ne _ _ _ (by decide)]
      have := tempOff_eq c hj
      refine readBytes_isSome fun i hi => ?_
      rw [(h3 _).1]
      exact hm _ (by simp only [Ctx.tempOff, Ctx.slotOff] at this ⊢; omega) (by simp only [Ctx.tempOff, Ctx.slotOff] at this ⊢; omega)

/-- `paramStores`: the slots then hold the parameters' registers, in order. -/
theorem params_reach (hG : Good I prog) (c : Ctx) :
    ∀ (ps : List (Var × Reg64)) (code : Code) (env : Flat.FLocals) (k : Nat) (s : MachineState)
      (Q : MachineState → Prop),
    paramStores c ps = .ok code → At prog k code → Slots c env s.data → s.pc = prog.toExecutable.addrOf k →
    (∀ d : MachineData, Slots c (ps.foldl (fun env p => env.set p.1 (s.data.regs.get64 p.2)) env) d →
      d.regs = s.data.regs → d.df = s.data.df → FrameKeeps c (s.data.regs.get64 .rsp).toNat s.data.dmem d.dmem →
      Q ⟨d, prog.toExecutable.addrOf (k + code.length)⟩) →
    Reach I ctl stk Q code.length s := by
  intro ps
  induction ps with
  | nil =>
    intro code env k s Q hc hk hs hpc hQ
    simp only [paramStores] at hc; cases pure_ok hc
    obtain ⟨sd, spc⟩ := s
    dsimp only at hpc; subst hpc
    exact .done (hQ sd hs rfl rfl (MemKeeps.refl _ _ _))
  | cons p ps ih =>
    intro code env k s Q hc hk hs hpc hQ
    obtain ⟨x, r⟩ := p
    simp only [paramStores] at hc
    obtain ⟨off, hoff, hc⟩ := bind_ok hc
    obtain ⟨cr, hcr, hc⟩ := bind_ok hc
    cases pure_ok hc
    obtain ⟨i, hi, rfl⟩ := varOff_ok hoff
    obtain ⟨h0, hk'⟩ := At.cons.mp hk
    have hil := idxOf_lt hi
    rw [show (_ :: cr).length = 1 + cr.length by simp only [List.length_cons]; omega]
    refine Reach.trans (Q := fun t => ∃ d₁ : MachineData, t = ⟨d₁, prog.toExecutable.addrOf (k + 1)⟩ ∧
        Slots c (fun y => if c.fi.slots.idxOf? y = some i then s.data.regs.get64 r else env y) d₁ ∧
        d₁.regs = s.data.regs ∧ d₁.df = s.data.df ∧ FrameKeeps c (s.data.regs.get64 .rsp).toNat s.data.dmem d₁.dmem)
      (storeSlot_reach hG h0 hil hs hpc (readBytes_isSome fun j hj => readBytes_byte (hs.var i x hi) hj)
        fun d₁ h1 h2 h3 h4 => ⟨d₁, rfl, h1, h2, h3, h4⟩) ?_
    rintro _ ⟨d₁, rfl, h1, h2, h3, h4⟩
    have hs1 : Slots c (env.set x (s.data.regs.get64 r)) d₁ := h1.congr_env fun y j hy => by
      simp only [Flat.FLocals.set]
      by_cases hyx : y = x
      · subst hyx; simp [hi]
      · rw [if_neg hyx, if_neg fun h => hyx (idxOf_inj h hi)]
    refine ih cr _ (k + 1) _ _ hcr hk' hs1 rfl fun d h1' h2' h3' h4' => ?_
    refine cast_pc (by simp; omega) (hQ d ?_ (by rw [h2', h2]) (by rw [h3', h3]) ?_)
    · simp only [List.foldl_cons]; simpa only [h2] using h1'
    · simp only [h2] at h4'; exact h4.trans h4'

end

end VerifiedCC.Spike.CodegenProof

/-!
# Codegen proof: the call sequence

Before the `call`: the arguments go to the temporaries, then to the
argument registers, and `rsp` is padded down to `frameBase sp`. The
callee's prologue grows the frame (probing it), zeroes the variable slots
and stores the parameters.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-- `sub rsp, pad` before a call, if the padding is not zero. -/
def padSub (c : Ctx) : Code :=
  if padOf c = 0 then [] else [i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat (padOf c)))))]

theorem argsFit_of {c : Ctx} :
    ∀ (as : List Expr) (i : Nat),
      (∀ p ∈ as.zipIdx i, p.2 + max 1 (exprTemps p.1) ≤ c.fi.temps) → ArgsFit c i as
  | [], _, _ => trivial
  | a :: as, i, h => ⟨h (a, i) (by simp [List.zipIdx_cons]), argsFit_of as (i + 1) fun p hp =>
      h p (by simp only [List.zipIdx_cons, List.mem_cons]; exact Or.inr hp)⟩

theorem foldl_max_le {l : List Nat} {b T : Nat} (h : l.foldl max b < T) : b < T ∧ ∀ x ∈ l, x < T := by
  induction l generalizing b with
  | nil => exact ⟨h, fun _ hx => absurd hx (List.not_mem_nil)⟩
  | cons y l ih =>
    simp only [List.foldl_cons] at h
    obtain ⟨h1, h2⟩ := ih h
    refine ⟨by omega, fun x hx => ?_⟩
    rcases List.mem_cons.mp hx with rfl | hx
    · omega
    · exact h2 x hx

theorem argsFit_call {c : Ctx} {args : List Expr}
    (h : (args.zipIdx.map fun (a, i) => i + max 1 (exprTemps a)).foldl max 0 < c.fi.temps) : ArgsFit c 0 args := by
  refine argsFit_of args 0 fun p hp => ?_
  have := (foldl_max_le h).2 _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
  obtain ⟨a, i⟩ := p
  simp only [] at this ⊢
  omega

theorem zip_regs_nodup {n : Nat} (hn : n ≤ 6) : ((Codegen.argRegs.zip (List.range n)).map Prod.fst).Nodup := by
  have : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem mem_zip_regs {n : Nat} {p : Reg64 × Nat} (h : p ∈ Codegen.argRegs.zip (List.range n)) :
    (p.1 = .rdi ∨ p.1 = .rsi ∨ p.1 = .rdx ∨ p.1 = .rcx ∨ p.1 = .r8 ∨ p.1 = .r9) ∧ p.2 < n := by
  obtain ⟨a, b⟩ := p
  obtain ⟨h1, h2⟩ := List.of_mem_zip h
  exact ⟨mem_argRegs h1, List.mem_range.mp h2⟩

theorem fold_zip_regs (r : Reg64s) : ∀ (ps : List Var) (rs : List Reg64) (env : Flat.FLocals),
    (ps.zip rs).foldl (fun (env : Flat.FLocals) (p : Var × Reg64) => env.set p.1 (r.get64 p.2)) env =
      (ps.zip (rs.map r.get64)).foldl (fun (env : Flat.FLocals) (p : Var × BitVec 64) => env.set p.1 p.2) env
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | x :: ps, R :: rs, env => by
    simp only [List.zip_cons_cons, List.map_cons, List.foldl_cons]
    exact fold_zip_regs r ps rs _

theorem zip_take_len {α β : Type} : ∀ (ps : List α) (l : List β), ps.zip (l.take ps.length) = ps.zip l
  | [], _ => rfl
  | _ :: _, [] => rfl
  | _ :: ps, _ :: l => by simp only [List.length_cons, List.take_succ_cons, List.zip_cons_cons, zip_take_len ps l]

theorem argRegs_map (r : Reg64s) : Codegen.argRegs.map r.get64 = X64.argRegs r := rfl

theorem bindParams_regs (ps : List Var) (r : Reg64s) :
    Flat.bindParams ps ((X64.argRegs r).take ps.length) =
      (ps.zip Codegen.argRegs).foldl (fun (env : Flat.FLocals) (p : Var × Reg64) => env.set p.1 (r.get64 p.2)) (fun _ => 0) := by
  rw [fold_zip_regs, argRegs_map, Flat.bindParams, zip_take_len]

section
variable {I : Image} {ctl : List Ctl} {stk : Prop} {prog : Program} [l : WellFormedLayout prog]

/-- Arguments, argument registers, padding. -/
theorem callpre_reach (hG : Good I prog) {c : Ctx} {env : Flat.FLocals} {args : List Expr} {ca : Code}
    {j : Nat} {s : MachineState} {Q : MachineState → Prop}
    (hca : argsCode c 0 args = .ok ca) (hat : At prog j (ca ++ argLoads c args.length ++ padSub c))
    (hn : args.length ≤ 6) (hfit : ArgsFit c 0 args) (hs : Slots c env s.data)
    (hpc : s.pc = prog.toExecutable.addrOf j)
    (hpad : (s.data.regs.get64 .rsp).toNat = Flat.frameBase (s.data.regs.get64 .rsp).toNat + padOf c)
    (hQ : ∀ d : MachineData, (X64.argRegs d.regs).take args.length = args.map (Flat.evalExpr env) →
      CSave.of d.regs = CSave.of s.data.regs →
      (d.regs.get64 .rsp).toNat = Flat.frameBase (s.data.regs.get64 .rsp).toNat → d.df = s.data.df →
      TempKeeps c 0 (s.data.regs.get64 .rsp).toNat s.data.dmem d.dmem →
      Q ⟨d, prog.toExecutable.addrOf (j + (ca ++ argLoads c args.length ++ padSub c).length)⟩) :
    Reach I ctl stk Q (ca ++ argLoads c args.length ++ padSub c).length s := by
  obtain ⟨hk1, hk3⟩ := At.append.mp hat
  obtain ⟨hka, hk2⟩ := At.append.mp hk1
  rw [argLoads_eq] at hk2
  have hlen : (ca ++ argLoads c args.length ++ padSub c).length =
      ca.length + ((Codegen.argRegs.zip (List.range args.length)).length + (padSub c).length) := by
    simp [argLoads_eq]
  have hzl : (Codegen.argRegs.zip (List.range args.length)).length = args.length := by
    simp [Codegen.argRegs]; omega
  have halen : (argLoads c args.length).length = args.length := by rw [argLoads_eq]; simp [hzl]
  rw [hlen]
  refine Reach.trans (Q := fun t => ∃ d₁ : MachineData, t = ⟨d₁, prog.toExecutable.addrOf (j + ca.length)⟩ ∧
      Scratch s.data.regs d₁.regs ∧ d₁.df = s.data.df ∧
      TempKeeps c 0 (s.data.regs.get64 .rsp).toNat s.data.dmem d₁.dmem ∧
      ∀ t (h : t < args.length), Flat.readBytes (byte d₁.dmem)
        ((s.data.regs.get64 .rsp).toNat + c.tempOff (0 + t)) 8 = some (Mem.bytesOf (Flat.evalExpr env args[t])))
    (args_reach hG c env args 0 j ca s _ hca hka hfit hs hpc fun d h1 h2 h3 h4 => ⟨d, rfl, h1, h2, h3, h4⟩) ?_
  rintro _ ⟨d₁, rfl, h1, h2, h3, h4⟩
  have hr1 := scratch_rsp h1
  let v : Nat → BitVec 64 := fun t => Flat.evalExpr env (args.getD t (.const 0))
  refine Reach.trans (Q := fun t => ∃ d₂ : MachineData,
      t = ⟨d₂, prog.toExecutable.addrOf (j + ca.length + (Codegen.argRegs.zip (List.range args.length)).length)⟩ ∧
      d₂.dmem = d₁.dmem ∧ d₂.df = d₁.df ∧
      (∀ R, R ∉ (Codegen.argRegs.zip (List.range args.length)).map Prod.fst → d₂.regs.get64 R = d₁.regs.get64 R) ∧
      (∀ p ∈ Codegen.argRegs.zip (List.range args.length), d₂.regs.get64 p.1 = v p.2))
    (loads_reach hG c v _ (j + ca.length) _ _ hk2 rfl (fun p hp => ?_) (zip_regs_nodup hn) (fun p hp => ?_)
      fun d h1 h2 h3 h4 => ⟨d, rfl, h1, h2, h3, h4⟩) ?_
  · obtain ⟨-, hp2⟩ := mem_zip_regs hp
    simp only []
    rw [hr1, ← Nat.zero_add p.2, h4 p.2 hp2]
    simp only [v, Nat.zero_add, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp2, Option.getD_some]
  · obtain ⟨hp1, -⟩ := mem_zip_regs hp
    rcases hp1 with h | h | h | h | h | h <;> rw [h] <;> decide
  rintro _ ⟨d₂, rfl, g1, g2, g3, g4⟩
  have hnot : ∀ R, (R = .rbx ∨ R = .rbp ∨ R = .r12 ∨ R = .r13 ∨ R = .r14 ∨ R = .r15 ∨ R = .rsp) →
      R ∉ (Codegen.argRegs.zip (List.range args.length)).map Prod.fst := by
    intro R hR hm
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hm
    obtain ⟨hp1, -⟩ := mem_zip_regs hp
    rcases hR with h | h | h | h | h | h | h <;> rcases hp1 with h' | h' | h' | h' | h' | h' <;>
      rw [h'] at h <;> cases h
  have hr2 : d₂.regs.get64 .rsp = s.data.regs.get64 .rsp := by rw [g3 _ (hnot _ (by simp)), hr1]
  have hcs2 : CSave.of d₂.regs = CSave.of s.data.regs := by
    rw [← CSave.of_scratch h1]
    exact CSave.of_keep fun R hR => g3 R (hnot R (by rcases hR with h | h | h | h | h | h <;> simp [h]))
  have hargs : (X64.argRegs d₂.regs).take args.length = args.map (Flat.evalExpr env) := by
    have := argRegs_take (r := d₂.regs) (vs := args.map (Flat.evalExpr env)) (by simpa using hn) fun t ht => ?_
    · simpa using this
    have ht' : t < args.length := by simpa using ht
    have hmem : (Codegen.argRegs[t]'(by simp [Codegen.argRegs]; omega), t) ∈
        Codegen.argRegs.zip (List.range args.length) :=
      List.mem_iff_getElem.mpr ⟨t, by simp [Codegen.argRegs]; omega, by simp⟩
    rw [g4 _ hmem]
    simp only [v, List.getElem_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht', Option.getD_some]
  by_cases hp0 : padOf c = 0
  · have hpe : padSub c = [] := by simp [padSub, hp0]
    rw [hpe] at hQ ⊢
    refine .done (cast_pc (by simp [halen, hzl]; omega) (hQ d₂ hargs hcs2 ?_ (by rw [g2, h2]) ?_))
    · rw [hr2]; omega
    · rw [g1]; exact h3
  · have hpe : padSub c = [i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat (padOf c)))))] := by
      simp [padSub, hp0]
    rw [hpe] at hQ hk3 ⊢
    have hsub := hk3.get (i := 0) rfl
    rw [show j + (ca ++ argLoads c args.length).length + 0 = j + ca.length +
      (Codegen.argRegs.zip (List.range args.length)).length by
        simp only [List.length_append, hzl, halen, Nat.add_zero]; omega] at hsub
    refine reach_subRsp hG hsub rfl fun d ⟨e1, e2, e3⟩ => .done ?_
    have hargs' : (X64.argRegs d.regs).take args.length = args.map (Flat.evalExpr env) := by
      rw [e1]; exact hargs
    refine cast_pc (by simp [halen, hzl]; omega) (hQ d hargs' ?_ ?_ (by rw [e3, g2, h2]) (by rw [e2, g1]; exact h3))
    · rw [e1, CSave.of_set64 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hcs2]
    · rw [e1, rsp_set64_rsp, sub_toNat_of_le (by rw [hr2]; omega), hr2]; omega

/-- The prologue of `fn`, entered at its label with the return address at
`rsp`: grow the frame (or hit the guard), zero the slots, store the
parameters. -/
theorem prologue_reach (hG : Good I prog) (hgl : I.guardLo + guardSize ≤ I.stackLo) {c : Ctx} {f : String}
    {params : List Var} {cp : Code} {jf : Nat} {s : MachineState} {Q : MachineState → Prop}
    (hlab : prog[jf]? = some (.label f)) (hpos : 0 < c.fi.temps) (hd0 : c.depth = 0)
    (hov : c.fi.overhead ≤ guardSize)
    (hcp : paramStores c (params.zip Codegen.argRegs) = .ok cp)
    (hpro : At prog (jf + 1) (grow (c.fi.overhead - 8) ++ zeroSlots c ++ cp))
    (hpc : s.pc = prog.toExecutable.addrOf jf)
    (hhi : (s.data.regs.get64 .rsp).toNat + 8 ≤ I.top) (htop : I.top < 2 ^ 64)
    (hstk : I.stackLo ≤ (s.data.regs.get64 .rsp).toNat) (hglob : Glob I s.data.dmem)
    (hQ : I.stackLo + (c.fi.overhead - 8) ≤ (s.data.regs.get64 .rsp).toNat → ∀ d : MachineData,
      Slots c (Flat.bindParams params ((X64.argRegs s.data.regs).take params.length)) d →
      (d.regs.get64 .rsp).toNat = (s.data.regs.get64 .rsp).toNat - (c.fi.overhead - 8) →
      CSave.of d.regs = CSave.of s.data.regs → d.df = s.data.df →
      MemKeeps ((s.data.regs.get64 .rsp).toNat - (c.fi.overhead - 8)) (s.data.regs.get64 .rsp).toNat
        s.data.dmem d.dmem →
      Q ⟨d, prog.toExecutable.addrOf (jf + 1 + (grow (c.fi.overhead - 8) ++ zeroSlots c ++ cp).length)⟩) :
    Reach I ctl stk Q (grow (c.fi.overhead - 8) ++ zeroSlots c ++ cp).length s := by
  have hfo := overhead_eq c.fi
  obtain ⟨hk12, hk3⟩ := At.append.mp hpro
  obtain ⟨hk1, hk2⟩ := At.append.mp hk12
  refine reach_label hlab hpc ?_
  rw [show (grow (c.fi.overhead - 8) ++ zeroSlots c ++ cp).length = 2 + ((zeroSlots c).length + cp.length) by
    simp [grow]; omega]
  have hrsp := s.data.regs.get64 .rsp |>.isLt
  refine Reach.trans (Q := fun t => ∃ d₁ : MachineData, t = ⟨d₁, prog.toExecutable.addrOf (jf + 1 + 2)⟩ ∧
      I.stackLo + (c.fi.overhead - 8) ≤ (s.data.regs.get64 .rsp).toNat ∧
      d₁.regs = s.data.regs.set64 .rsp (s.data.regs.get64 .rsp - BitVec.ofNat 64 (c.fi.overhead - 8)) ∧
      d₁.dmem = s.data.dmem ∧ d₁.df = s.data.df)
    (grow_reach (s := ⟨s.data, prog.toExecutable.addrOf (jf + 1)⟩) hG hk1 rfl (by omega) (by omega) hgl hstk
      (fun a h1 h2 => hglob.stack a h1 (by dsimp only at h2; omega)) hglob.guard hglob.top
      fun hok d₁ hd1 hd2 hd3 => ⟨d₁, rfl, hok, hd1, hd2, hd3⟩) ?_
  rintro _ ⟨d₁, rfl, hok, hd1, hd2, hd3⟩
  have hr1 : (d₁.regs.get64 .rsp).toNat = (s.data.regs.get64 .rsp).toNat - (c.fi.overhead - 8) := by
    rw [hd1, rsp_set64_rsp, sub_toNat_of_le (by omega)]
  refine Reach.trans (Q := fun t => ∃ d₂ : MachineData,
      t = ⟨d₂, prog.toExecutable.addrOf (jf + 1 + 2 + (zeroSlots c).length)⟩ ∧
      Slots c (fun _ => 0) d₂ ∧ d₂.regs = d₁.regs.set64 .rax 0 ∧ d₂.df = d₁.df ∧
      FrameKeeps c (d₁.regs.get64 .rsp).toNat d₁.dmem d₂.dmem)
    (zero_reach hG (s := ⟨d₁, _⟩) (by simpa [grow] using hk2) rfl hpos
      (fun a h1 h2 => by rw [hd2]; exact hglob.stack a (by simp only [] at h1; omega) (by simp only [] at h2; omega))
      (by simp only []; omega) fun d h1 h2 h3 h4 => ⟨d, rfl, h1, h2, h3, h4⟩) ?_
  rintro _ ⟨d₂, rfl, z1, z2, z3, z4⟩
  have hr2 : d₂.regs.get64 .rsp = d₁.regs.get64 .rsp := by rw [z2, rsp_set64_ne _ _ _ (by decide)]
  have hargs : X64.argRegs d₂.regs = X64.argRegs s.data.regs := by rw [z2, hd1]; rfl
  refine params_reach hG c _ cp _ _ _ _ hcp (by
      have := hk3
      rw [show jf + 1 + (grow (c.fi.overhead - 8) ++ zeroSlots c).length = jf + 1 + 2 + (zeroSlots c).length by
        simp [grow]; omega] at this
      exact this) z1 rfl
    fun d h1 h2 h3 h4 => ?_
  refine cast_pc (by simp [grow]; omega) (hQ hok d ?_ ?_ ?_ ?_ ?_)
  · rw [bindParams_regs, fold_zip_regs, argRegs_map, ← hargs, ← argRegs_map, ← fold_zip_regs]
    exact h1
  · rw [h2, hr2, hr1]
  · rw [h2, z2, hd1, CSave.of_set64 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide),
      CSave.of_set64 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)]
  · rw [h3, z3, hd3]
  · simp only [] at h4
    rw [hr2, hr1] at h4
    rw [hr1] at z4
    have := z4.trans h4
    rw [hd2] at this
    exact this.mono (Nat.le_of_eq (by rw [hd0]; omega)) (by rw [hd0]; omega)

end

end VerifiedCC.Spike.CodegenProof

/-!
# Codegen proof: calls at the boundary

An internal call runs the call sequence and the callee's prologue to the
start of the callee's body (or hits the guard, where the flat machine
faults too); an external call runs the call sequence to the stub.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

theorem readBytes_none {m : Nat → Option (BitVec 8)} {a : Nat} (h : m a = none) : Flat.readBytes m a 8 = none :=
  mapM_none_of (k := 0) (by decide) (by simpa using h)

theorem toNat_sub_8 {x : BitVec 64} (h : 8 ≤ x.toNat) : (x - 8).toNat = x.toNat - 8 := by
  rw [BitVec.toNat_sub]; show (2 ^ 64 - 8 + x.toNat) % 2 ^ 64 = _; omega

theorem runReserved_internal {sp lo hi : Nat} {x : Var} {k : Flat.FCont} {env : Flat.FLocals}
    {stk : List Flat.FFrame} {a : Nat} :
    Flat.RunReserved (.stop sp lo hi) (.internal x k env :: stk) a ↔
      (lo ≤ a ∧ a < hi) ∨ Flat.RunReserved k stk a := by
  simp [Flat.RunReserved, Flat.StackReserved, Flat.FCont.frame, Flat.FCont.base]

theorem memKeeps_map {lo hi : Nat} {m m' : DataMem} (h : MemKeeps lo hi m m') :
    ∀ a, (byte m' a).isSome = (byte m a).isSome := fun a => (h a).1

section
variable {fm : FloatModel} {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64}

/-- The facts about the code of a call that the boundary lemmas use. -/
structure CallCode (c : Ctx) (x : Var) (tgt : String) (args : List Expr) (j j' jc : Nat) (ca cx : Code) : Prop where
  hca : argsCode c 0 args = .ok ca
  hcx : assignRax c x = .ok cx
  hn6 : args.length ≤ 6
  hfit : ArgsFit c 0 args
  hpre : At prog j (ca ++ argLoads c args.length ++ padSub c)
  hjc : jc = j + (ca ++ argLoads c args.length ++ padSub c).length
  hcall : prog[jc]? = some (i64 (w := .W64) (.call (relTo tgt)))
  hpost : At prog (jc + 1) (padAdd c ++ cx)
  hj' : j' = jc + 1 + (padAdd c ++ cx).length

theorem callCode_of {c : Ctx} {x : Var} {tgt : String} {args : List Expr} {code : Code} {j j' : Nat}
    (hcs : callSeq c x tgt args = .ok code) (hat : At prog j code) (hj' : j' = j + code.length)
    (ht : (args.zipIdx.map fun (a, i) => i + max 1 (exprTemps a)).foldl max 0 < c.fi.temps) :
    ∃ ca cx, CallCode (prog := prog) c x tgt args j j'
      (j + (ca ++ argLoads c args.length ++ padSub c).length) ca cx := by
  obtain ⟨hn6, ca, cx, hca, hcx, rfl⟩ := callSeq_ok hcs
  have hpa : (if (c.fi.overhead + c.depth) % 16 = 0 then [] else shrink ((c.fi.overhead + c.depth) % 16)) =
      padAdd c := rfl
  have hps : (if (c.fi.overhead + c.depth) % 16 = 0 then [] else
      [i64 (.sub (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat ((c.fi.overhead + c.depth) % 16)))))]) = padSub c := rfl
  rw [hpa, hps] at hat
  rw [hpa, hps] at hj'
  have h1 := At.append.mp hat
  have h2 := At.append.mp h1.1
  have h3 := At.append.mp h2.1
  refine ⟨ca, cx, ⟨hca, hcx, hn6, argsFit_call ht, h3.1, rfl, h3.2.get (i := 0) rfl, ?_, ?_⟩⟩
  · refine At.append.mpr ⟨?_, ?_⟩
    · have := h2.2; simp only [List.length_append, List.length_singleton] at this ⊢; exact this
    · have := h1.2; simp only [List.length_append, List.length_singleton] at this
      have e : j + (ca.length + (argLoads c args.length).length + (padSub c).length + 1 + (padAdd c).length) =
          j + (ca ++ argLoads c args.length ++ padSub c).length + 1 + (padAdd c).length := by
        simp only [List.length_append]; omega
      exact e ▸ this
  · rw [hj']; simp only [List.length_append, List.length_singleton]; omega

/-- The state at the `call` instruction. -/
structure AtCall (c : Ctx) (env : Flat.FLocals) (args : List Expr) (sp : Nat) (d₀ d : MachineData) : Prop where
  args : (X64.argRegs d.regs).take args.length = args.map (Flat.evalExpr env)
  cs : CSave.of d.regs = CSave.of d₀.regs
  rsp : (d.regs.get64 .rsp).toNat = Flat.frameBase sp
  df : d.df = d₀.df
  temps : TempKeeps c 0 sp d₀.dmem d.dmem

theorem toCall_reach (hG : Good I prog) {c : Ctx} {k : Flat.FCont} {env : Flat.FLocals} {stk : List Flat.FFrame}
    {fmem : Flat.FMem} {sp j j' jc : Nat} {x : Var} {tgt : String} {args : List Expr} {ca cx : Code}
    {d : MachineData} {ctl : List Ctl} {stk' : Prop} {R : MachineState → Prop} {n : Nat}
    (hcc : CallCode (prog := prog) c x tgt args j j' jc ca cx) (hk : CodeK prog exts c k sp j')
    (hA : ActOK P L I c k sp) (hD : Dyn P L I prog exts eret c k env stk fmem sp d ctl)
    (hR : ∀ d₁, AtCall c env args sp d d₁ → Reach1 I ctl stk' R n ⟨d₁, prog.toExecutable.addrOf jc⟩) :
    Reach1 I ctl stk' R ((ca ++ argLoads c args.length ++ padSub c).length + n) ⟨d, prog.toExecutable.addrOf j⟩ := by
  have hres : Resume P L I prog exts c x k sp (jc + 1) := ⟨cx, hcc.hcx, hcc.hpost, hcc.hj' ▸ hk, hA⟩
  obtain ⟨h1, h2, h8, h16, -⟩ := Resume.frame hres
  obtain ⟨hpad, -⟩ := padOf_eq h1 h2 h16 h8
  have hrsp := hD.rsp
  refine Reach.then1 (callpre_reach hG hcc.hca hcc.hpre hcc.hn6 hcc.hfit hD.act.slots rfl (by simp only []; rw [hrsp]; exact hpad)
    (Q := fun t => ∃ d₁, t = ⟨d₁, prog.toExecutable.addrOf jc⟩ ∧ AtCall c env args sp d d₁)
    fun d₁ a1 a2 a3 a4 a5 => ⟨d₁, by rw [hcc.hjc], ⟨a1, a2, by rw [a3]; simp only []; rw [hrsp], a4,
      by simp only [] at a5; rw [hrsp] at a5; exact a5⟩⟩) ?_
  rintro _ ⟨d₁, rfl, hd₁⟩
  exact hR d₁ hd₁

end

section
variable {fm : FloatModel} {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64}

theorem bnd_call (hS : Setup P L I prog exts eret) {c : Ctx} {k : Flat.FCont} {env : Flat.FLocals}
    {stk : List Flat.FFrame} {fmem : Flat.FMem} {sp j j' : Nat} {x : Var} {f : String} {args : List Expr}
    {code : Code}
    (hc : Compiles c (.call x f args) code) (hat : At prog j code) (hj' : j' = j + code.length)
    (ht : stmtTemps (.call x f args) < c.fi.temps) (hk : CodeK prog exts c k sp j') (hA : ActOK P L I c k sp) :
    BndOut fm P L I prog exts eret (.run (.call x f args) k env stk fmem sp) j
      (DynAt P L I prog exts eret c k env stk fmem sp) := by
  have hG := hS.good
  obtain ⟨har, hcs⟩ := compiles_call hc
  obtain ⟨ca, cx, hcc⟩ := callCode_of (prog := prog) hcs hat hj' (by simpa [stmtTemps] using ht)
  rw [hA.ar] at har
  obtain ⟨fn, hfn, hlen⟩ : ∃ fn, P.funcs.lookup f = some fn ∧ fn.params.length = args.length := by
    simp only [arityOf, Option.map_eq_some_iff] at har
    obtain ⟨fn, h1, h2⟩ := har; exact ⟨fn, h1, h2⟩
  obtain ⟨jf, hlab, hovg, hp6, cp, je, hcp, hpro, hsat, hepi⟩ := hS.funcs f fn hfn
  have hLov := hS.overhead f fn hfn
  obtain ⟨hf1, hf2⟩ := hk.frame
  have hov := overhead_eq c.fi
  have hres : Resume P L I prog exts c x k sp (j + (ca ++ argLoads c args.length ++ padSub c).length + 1) :=
    ⟨cx, hcc.hcx, hcc.hpost, hcc.hj' ▸ hk, hA⟩
  obtain ⟨-, -, h8, h16, h16'⟩ := Resume.frame hres
  have hglo := hS.guard
  have htop := hS.top
  have hhi := hA.hi
  have hlo := hA.lo
  have hov' := overhead_eq (FrameInfo.of fn)
  have hfbl := frameBase_le sp
  have hfbg := frameBase_ge sp h8
  have hfb16 : Flat.frameBase sp % 16 = 0 := by unfold Flat.frameBase; omega
  have hgs : guardSize = 4096 := rfl
  have hd0' : (fctx L.globalAddr (arityOf P) fn).depth = 0 := rfl
  right
  refine ⟨(ca ++ argLoads c args.length ++ padSub c).length + (grow ((FrameInfo.of fn).overhead - 8) ++
    zeroSlots (fctx L.globalAddr (arityOf P) fn) ++ cp).length, fun d ctl hD => ?_⟩
  refine toCall_reach (n := (grow ((FrameInfo.of fn).overhead - 8) ++
    zeroSlots (fctx L.globalAddr (arityOf P) fn) ++ cp).length) hG hcc hk hA hD fun d₁ hd₁ => ?_
  have hr1 := hd₁.rsp
  have hmap1 : ∀ a, (byte d₁.dmem a).isSome = (byte d.dmem a).isSome := memKeeps_map hd₁.temps
  have hglob1 : Glob I d₁.dmem := hD.glob.keep hmap1
  have hr18 : (d₁.regs.get64 .rsp - 8).toNat = Flat.frameBase sp - 8 := by
    rw [toNat_sub_8 (by rw [hr1]; omega), hr1]
  by_cases hpush' : Flat.frameBase sp - 8 < I.stackLo
  · refine reach_call_guard hG hcc.hcall rfl ?_ hglob1.top ⟨by rw [hr18]; omega, by rw [hr18]; omega⟩
    rw [hr18]; exact readBytes_none (hglob1.guard _ (by omega) (by omega))
  have hpush : I.stackLo ≤ Flat.frameBase sp - 8 := by omega
  have hm8 : (Flat.readBytes (byte d₁.dmem) (d₁.regs.get64 .rsp - 8).toNat 8).isSome := by
    rw [hr18]; exact readBytes_isSome fun i hi => hglob1.stack _ (by omega) (by omega)
  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hm8
  refine reach_call hG hcc.hcall hlab rfl hold ?_
  generalize hdp : ({ d₁ with regs := d₁.regs.set64 .rsp (d₁.regs.get64 .rsp - 8), dmem := Mem.storeInt d₁.dmem (BitVec.ofNat 64 (d₁.regs.get64 .rsp - 8).toNat) 8 (prog.toExecutable.addrOf (j + (ca ++ argLoads c args.length ++ padSub c).length + 1)).toBitVec.toInt } : MachineData) = dp
  have hcj := hcc.hjc
  have hrp : (dp.regs.get64 .rsp).toNat = Flat.frameBase sp - 8 := by
    rw [← hdp]; simp only []; rw [rsp_set64_rsp, hr18]
  have hkeepP : MemKeeps (Flat.frameBase sp - 8) (Flat.frameBase sp) d₁.dmem dp.dmem := by
    rw [← hdp]; simp only []; rw [hr18]; rw [hr18] at hold
    exact MemKeeps.store8 _ hold (by omega) (Nat.le_refl _) (by omega)
  have hglobP : Glob I dp.dmem := hglob1.keep (memKeeps_map hkeepP)
  have hretP : RetAddr dp.dmem (Flat.frameBase sp - 8)
      (prog.toExecutable.addrOf (j + (ca ++ argLoads c args.length ++ padSub c).length + 1)) := by
    rw [← hdp]; unfold RetAddr; simp only []; rw [hr18]
    exact readBytes_storeInt8 _ _ _ (by omega)
  have hargsP : (X64.argRegs dp.regs).take fn.params.length = args.map (Flat.evalExpr env) := by
    rw [← hdp, hlen]; exact hd₁.args
  have hcsP : CSave.of dp.regs = CSave.of d.regs := by
    rw [← hdp]; simp only []
    rw [CSave.of_set64 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hd₁.cs]
  have hdfP : dp.df = d.df := by rw [← hdp]; exact hd₁.df
  refine prologue_reach (c := fctx L.globalAddr (arityOf P) fn) (s := ⟨dp, _⟩) hG hglo hlab
    (Nat.succ_pos _) rfl hovg hcp hpro rfl (by rw [hrp]; omega) htop (by rw [hrp]; exact hpush) hglobP
    fun hok d₂ p1 p2 p3 p4 p5 => ?_
  simp only [] at hok p1 p2 p3 p4 p5
  rw [hrp] at hok p2 p5
  rw [hargsP] at p1
  generalize hovn : (FrameInfo.of fn).overhead = ov at *
  have hovc : (fctx L.globalAddr (arityOf P) fn).fi.overhead = ov := hovn
  rw [hovc] at p2 p5
  have hlo' : Flat.frameBase sp - 8 - (ov - 8) = Flat.frameBase sp - ov := by omega
  rw [hlo'] at p2 p5
  have hmap2 : ∀ a, (byte d₂.dmem a).isSome = (byte d.dmem a).isSome := fun a => by
    rw [(p5 a).1, memKeeps_map hkeepP, hmap1]
  -- the bytes that changed
  have hch : ∀ a, ¬ (Flat.frameBase sp - ov ≤ a ∧ a < Flat.frameBase sp) →
      ¬ (sp + c.depth ≤ a ∧ a < sp + c.depth + 8 * c.fi.temps) → byte d₂.dmem a = byte d.dmem a := by
    intro a h1 h2
    rw [(p5 a).2 (by omega), (hkeepP a).2 (by omega), (hd₁.temps a).2 (by simp only [Nat.sub_zero]; omega)]
  refine ⟨_, Or.inl ⟨plus_one (Flat.Step.call hfn hlen.symm (by rw [hLov, hS.stackLo]; omega)), ?_⟩⟩
  simp only [Bnd]
  try rw [hLov]
  have hstop : Flat.FCont.stop sp (Flat.frameBase sp - ov) (Flat.frameBase sp) =
      .stop sp (Flat.frameBase sp - ov) (Flat.frameBase sp - ov + (fctx L.globalAddr (arityOf P) fn).fi.overhead) := by
    rw [hovc]; congr 1; omega
  rw [hstop]
  refine ⟨fctx L.globalAddr (arityOf P) fn, _, je, rfl, hsat, .stop rfl hepi,
    ⟨rfl, rfl, rfl, by simp only [Flat.FCont.frame, hovc]; omega, by omega, by omega,
      by simp only [Flat.FCont.frame, hovc]; omega⟩, ?_⟩
  refine ⟨⟨p1, fun a => ⟨by rw [hmap2]; exact (hD.act.mem a).1, fun ha => ?_⟩, fun a h1 h2 => ?_, hglobP.keep
    (fun a => (p5 a).1) |>.top⟩, p2, by rw [p4, hdfP]; exact hD.df, hD.glob.keep hmap2, ?_⟩
  · rw [runReserved_internal] at ha
    simp only [Flat.FCont.frame, not_or] at ha
    rw [hch a (by rw [hovc] at ha; omega) ?_]
    · exact (hD.act.mem a).2 ha.2
    · intro h; exact ha.2 (Or.inl ⟨by omega, by rw [hf2, hf1, hov]; omega⟩)
  · rw [runReserved_internal]; left; rw [p2] at h1 h2; rw [hovc] at h2 ⊢; omega
  · rw [p3, hcsP]
    refine .internal (jr := j + (ca ++ argLoads c args.length ++ padSub c).length + 1) ?_ hres ?_
      (by dsimp only [Flat.FCont.frame, Flat.FCont.base]; rw [hovc]; omega) ?_
    · have e : (Flat.FCont.stop sp (Flat.frameBase sp - ov)
          (Flat.frameBase sp - ov + (fctx L.globalAddr (arityOf P) fn).fi.overhead)).frame.snd - 8 =
          Flat.frameBase sp - 8 := by dsimp only [Flat.FCont.frame]; rw [hovc]; omega
      show RetAddr d₂.dmem _ _
      rw [e]
      exact hretP.congr fun b h1 h2 => (p5 b).2 (by omega)
    · have hs1 : Slots c env { d₁ with regs := d.regs } :=
        hD.act.slots.keep rfl (by rw [hD.rsp]; exact hd₁.temps)
      have := slots_iff.mp hs1
      simp only [] at this; rw [hD.rsp] at this
      refine this.congr (fun a h1 h2 => ?_) fun a => by rw [(p5 a).1, memKeeps_map hkeepP]
      rw [(p5 a).2 (by omega), (hkeepP a).2 (by omega)]
    · refine hD.chain.congr (X := 0) (by omega) hmap2 fun a _ ha => ?_
      have hge : k.frame.2 - 8 ≤ a := by
        rcases ha with ha | ha
        · omega
        · have := hD.chain.above a ha; omega
      exact hch a (by omega) (by rw [hf2, hf1, hov] at hge; omega)

theorem image_addr {I : Image} (hG : Good I prog) {g : String} {jg : Nat} (h : prog[jg]? = some (.label g)) :
    I.addr g = some (prog.toExecutable.addrOf jg) := by
  unfold Image.addr; rw [hG.exe]; exact label_at h

theorem bnd_ext (hS : Setup P L I prog exts eret) {c : Ctx} {k : Flat.FCont} {env : Flat.FLocals}
    {stk : List Flat.FFrame} {fmem : Flat.FMem} {sp j j' : Nat} {x : Var} {f : String} {args : List Expr}
    {code : Code}
    (hc : Compiles c (.ext x f args) code) (hat : At prog j code) (hj' : j' = j + code.length)
    (ht : stmtTemps (.ext x f args) < c.fi.temps) (hex : ∀ e ∈ stmtExts (.ext x f args), e ∈ exts)
    (hk : CodeK prog exts c k sp j') (hA : ActOK P L I c k sp) :
    BndOut fm P L I prog exts eret (.run (.ext x f args) k env stk fmem sp) j
      (DynAt P L I prog exts eret c k env stk fmem sp) := by
  have hG := hS.good
  have hcs := compiles_ext hc
  obtain ⟨ca, cx, hcc⟩ := callCode_of (prog := prog) hcs hat hj' (by simpa [stmtTemps] using ht)
  have har : I.extArity f = some args.length := hS.exts f _ (hex _ (by simp [stmtExts]))
  obtain ⟨jg, hlab⟩ := hS.stub f _ har
  obtain ⟨hf1, hf2⟩ := hk.frame
  have hov := overhead_eq c.fi
  have hres : Resume P L I prog exts c x k sp (j + (ca ++ argLoads c args.length ++ padSub c).length + 1) :=
    ⟨cx, hcc.hcx, hcc.hpost, hcc.hj' ▸ hk, hA⟩
  obtain ⟨-, -, h8, h16, h16'⟩ := Resume.frame hres
  have hglo := hS.guard
  have htop := hS.top
  have hhi := hA.hi
  have hlo := hA.lo
  have hfbl := frameBase_le sp
  have hfbg := frameBase_ge sp h8
  have hgs : guardSize = 4096 := rfl
  right
  refine ⟨(ca ++ argLoads c args.length ++ padSub c).length + 0, fun d ctl hD => ?_⟩
  refine toCall_reach (n := 0) hG hcc hk hA hD fun d₁ hd₁ => ?_
  have hr1 := hd₁.rsp
  have hmap1 : ∀ a, (byte d₁.dmem a).isSome = (byte d.dmem a).isSome := memKeeps_map hd₁.temps
  have hglob1 : Glob I d₁.dmem := hD.glob.keep hmap1
  have hr18 : (d₁.regs.get64 .rsp - 8).toNat = Flat.frameBase sp - 8 := by
    rw [toNat_sub_8 (by rw [hr1]; omega), hr1]
  by_cases hpush' : Flat.frameBase sp - 8 < I.stackLo
  · refine reach_call_guard hG hcc.hcall rfl ?_ hglob1.top ⟨by rw [hr18]; omega, by rw [hr18]; omega⟩
    rw [hr18]; exact readBytes_none (hglob1.guard _ (by omega) (by omega))
  have hpush : I.stackLo ≤ Flat.frameBase sp - 8 := by omega
  have hm8 : (Flat.readBytes (byte d₁.dmem) (d₁.regs.get64 .rsp - 8).toNat 8).isSome := by
    rw [hr18]; exact readBytes_isSome fun i hi => hglob1.stack _ (by omega) (by omega)
  obtain ⟨old, hold⟩ := Option.isSome_iff_exists.mp hm8
  refine reach_call hG hcc.hcall hlab rfl hold (.done ?_)
  generalize hdp : ({ d₁ with regs := d₁.regs.set64 .rsp (d₁.regs.get64 .rsp - 8), dmem := Mem.storeInt d₁.dmem (BitVec.ofNat 64 (d₁.regs.get64 .rsp - 8).toNat) 8 (prog.toExecutable.addrOf (j + (ca ++ argLoads c args.length ++ padSub c).length + 1)).toBitVec.toInt } : MachineData) = dp
  have hcj := hcc.hjc
  have hrp : (dp.regs.get64 .rsp).toNat = Flat.frameBase sp - 8 := by
    rw [← hdp]; simp only []; rw [rsp_set64_rsp, hr18]
  have hkeepP : MemKeeps (Flat.frameBase sp - 8) (Flat.frameBase sp) d₁.dmem dp.dmem := by
    rw [← hdp]; simp only []; rw [hr18]; rw [hr18] at hold
    exact MemKeeps.store8 _ hold (by omega) (Nat.le_refl _) (by omega)
  have hmapP : ∀ a, (byte dp.dmem a).isSome = (byte d.dmem a).isSome := fun a => by
    rw [memKeeps_map hkeepP, hmap1]
  have hretP : RetAddr dp.dmem (Flat.frameBase sp - 8)
      (prog.toExecutable.addrOf (j + (ca ++ argLoads c args.length ++ padSub c).length + 1)) := by
    rw [← hdp]; unfold RetAddr; simp only []; rw [hr18]
    exact readBytes_storeInt8 _ _ _ (by omega)
  have hargsP : (X64.argRegs dp.regs).take args.length = args.map (Flat.evalExpr env) := by
    rw [← hdp]; exact hd₁.args
  have hcsP : CSave.of dp.regs = CSave.of d.regs := by
    rw [← hdp]; simp only []
    rw [CSave.of_set64 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), hd₁.cs]
  have hdfP : dp.df = d.df := by rw [← hdp]; exact hd₁.df
  have hch : ∀ a, ¬ (Flat.frameBase sp - 8 ≤ a ∧ a < Flat.frameBase sp) →
      ¬ (sp + c.depth ≤ a ∧ a < sp + c.depth + 8 * c.fi.temps) → byte dp.dmem a = byte d.dmem a := by
    intro a h1 h2
    rw [(hkeepP a).2 (by omega), (hd₁.temps a).2 (by simp only [Nat.sub_zero]; omega)]
  refine ⟨_, Or.inr ⟨.refl _, ?_⟩⟩
  simp only [ExtB]
  refine ⟨c, j + (ca ++ argLoads c args.length ++ padSub c).length + 1, image_addr hG hlab, har, hcc.hn6, hargsP, hrp,
    ⟨hrp, by show RetAddr dp.dmem (dp.regs.get64 .rsp).toNat _; rw [hrp]; exact hretP, hres, ?_⟩, fun a => ⟨by rw [hmapP]; exact (hD.act.mem a).1, fun ha => ?_⟩,
    by rw [hdfP]; exact hD.df, hD.glob.keep hmapP, ?_⟩
  · have hs1 : Slots c env { d₁ with regs := d.regs } :=
      hD.act.slots.keep rfl (by rw [hD.rsp]; exact hd₁.temps)
    have := slots_iff.mp hs1
    simp only [] at this; rw [hD.rsp] at this
    refine this.congr (fun a h1 h2 => ?_) fun a => by rw [memKeeps_map hkeepP]
    rw [(hkeepP a).2 (by omega)]
  · simp only [Flat.StackReserved, not_or] at ha
    rw [hch a (by omega) ?_]
    · exact (hD.act.mem a).2 (by simp only [Flat.RunReserved, not_or]; exact ⟨ha.2.1, ha.2.2⟩)
    · intro h; exact ha.2.1 ⟨by omega, by rw [hf2, hf1, hov]; omega⟩
  · rw [hcsP]
    refine hD.chain.congr (X := 0) (by omega) hmapP fun a _ ha => ?_
    have hge : k.frame.2 - 8 ≤ a := by
      rcases ha with ha | ha
      · omega
      · have := hD.chain.above a ha; omega
    exact hch a (by omega) (by rw [hf2, hf1, hov] at hge; omega)

end

end VerifiedCC.Spike.CodegenProof

/-!
# Codegen proof: the boundary lemma for every statement

By induction on the size of the statement and its continuation: `skip`
follows the continuation's code (jumps, labels, the end of a scope, the
epilogue), `seq` steps into its first statement, every other statement has
its own lemma.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Sem VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

def sizeS : Stmt → Nat
  | .seq a b => sizeS a + sizeS b + 2
  | _ => 1

def sizeK : Flat.FCont → Nat
  | .stop .. => 0
  | .seq s k => sizeS s + sizeK k + 1
  | .loop _ _ k => sizeK k + 2
  | .endScope _ k => sizeK k + 1

theorem sizeS_pos (s : Stmt) : 1 ≤ sizeS s := by cases s <;> simp [sizeS]

section
variable {fm : FloatModel} {P : Prog} {L : Flat.Layout} {I : Image} {prog : Program} [l : WellFormedLayout prog]
  {exts : List (String × Nat)} {eret : Int64}

/-- The boundary lemma for statements of measure below `N`. -/
def BndBelow (fm : FloatModel) (P : Prog) (L : Flat.Layout) (I : Image) (prog : Program) [WellFormedLayout prog]
    (exts : List (String × Nat)) (eret : Int64) (N : Nat) : Prop :=
  ∀ (st : Stmt) (k : Flat.FCont) (c : Ctx) (env : Flat.FLocals) (stk : List Flat.FFrame) (fmem : Flat.FMem)
    (sp j j' : Nat), sizeS st + sizeK k < N → SAt prog exts c st j j' → CodeK prog exts c k sp j' →
    ActOK P L I c k sp →
    BndOut fm P L I prog exts eret (.run st k env stk fmem sp) j (DynAt P L I prog exts eret c k env stk fmem sp)

theorem ActOK.shrink {c : Ctx} {k : Flat.FCont} {sp sz : Nat} (hsz : sz % 8 = 0)
    (h : ActOK P L I (c.grow sz) (.endScope (sp + sz) k) sp) : ActOK P L I c k (sp + sz) :=
  ⟨h.ga, h.ar, by have := h.depth8; simp only [Ctx.grow_depth] at this; omega, h.hi16, by have := h.lo; omega,
    by have := h.sp16; omega, h.hi⟩

theorem bnd_skip (hS : Setup P L I prog exts eret) {N : Nat} (IH : BndBelow fm P L I prog exts eret N) :
    ∀ {c : Ctx} {k : Flat.FCont} {sp j : Nat}, CodeK prog exts c k sp j → 1 + sizeK k ≤ N →
    ∀ (env : Flat.FLocals) (stk : List Flat.FFrame) (fmem : Flat.FMem), ActOK P L I c k sp →
    BndOut fm P L I prog exts eret (.run .skip k env stk fmem sp) j (DynAt P L I prog exts eret c k env stk fmem sp) := by
  have hG := hS.good
  intro c k sp j hk
  induction hk with
  | goto hjmp hlab hk' ih =>
    intro hN env stk fmem hA
    rcases ih hN env stk fmem hA with h | ⟨n, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨n + 1, fun d ctl hD => reach_jmp hG hjmp hlab rfl (h d ctl hD).reach⟩
  | label hlab hk' ih =>
    intro hN env stk fmem hA
    rcases ih hN env stk fmem hA with h | ⟨n, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨n, fun d ctl hD => by have := h d ctl hD; rwa [label_pc hlab] at this⟩
  | @seq c s k sp j j' hsat hk' ih =>
    intro hN env stk fmem hA
    have := IH s k c env stk fmem sp j j' (by simp only [sizeK] at hN; omega) hsat hk' (hA.cont rfl)
    refine BndOut.of_star (star_one Flat.Step.skipSeq) ?_
    rcases this with h | ⟨n, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨n, fun d ctl hD => h d ctl (hD.cont rfl rfl)⟩
  | @loop c e b k sp j j' hsat hk' ih =>
    intro hN env stk fmem hA
    have := IH (.loop e b) k c env stk fmem sp j j' (by simp only [sizeK, sizeS] at hN ⊢; omega) hsat hk'
      (hA.cont rfl)
    refine BndOut.of_star (star_one Flat.Step.skipLoop) ?_
    rcases this with h | ⟨n, h⟩
    · exact Or.inl h
    · exact Or.inr ⟨n, fun d ctl hD => h d ctl (hD.cont rfl rfl)⟩
  | @endScope c sz k sp j h0 h8 hadd hk' ih =>
    intro hN env stk fmem hA
    have hA' := hA.shrink h8
    have := ih (by simp only [sizeK] at hN; omega) env stk fmem hA'
    refine BndOut.of_star (star_one Flat.Step.skipEnd) ?_
    rcases this with h | ⟨n, h⟩
    · exact Or.inl h
    refine Or.inr ⟨1 + n, fun d ctl hD => ?_⟩
    have hrsp := hD.rsp
    have hhi := hA.hi
    have htop := hS.top
    obtain ⟨hf1, hf2⟩ := hk'.frame
    refine Reach.then1 (Q := fun t => ∃ d', t = ⟨d', prog.toExecutable.addrOf (j + 1)⟩ ∧
        RegRes d (d.regs.set64 .rsp (d.regs.get64 .rsp + BitVec.ofNat 64 sz)) d')
      (reach_addRsp hG hadd rfl fun d' hd' => .done ⟨d', rfl, hd'⟩) ?_
    rintro _ ⟨d', rfl, e1, e2, e3⟩
    refine h d' ctl ⟨hD.act.shrink ?_ e2, ?_, by rw [e3]; exact hD.df, e2 ▸ hD.glob, ?_⟩
    · rw [e1, rsp_set64_rsp, toNat_add_ofNat (by simp only [Flat.FCont.frame] at hhi; omega)]
    · rw [e1, rsp_set64_rsp, toNat_add_ofNat (by simp only [Flat.FCont.frame] at hhi; omega), hrsp]
    · rw [e1, CSave.of_set64 _ _ _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide), e2]
      exact hD.chain
  | @stop c sp' sp j h0 hat =>
    intro hN env stk fmem hA
    exact bnd_skipStop hS h0 hat hA

theorem bnd_below (hS : Setup P L I prog exts eret) : ∀ N, BndBelow fm P L I prog exts eret N := by
  have hG := hS.good
  intro N
  induction N with
  | zero => intro st k c env stk fmem sp j j' h; omega
  | succ N IH =>
    intro st k c env stk fmem sp j j' hN hsat hk hA
    obtain ⟨code, hc, hat, hj', ht, hex⟩ := hsat
    cases st with
    | skip =>
      have := compiles_skip hc; subst this
      simp only [List.length_nil, Nat.add_zero] at hj'; subst hj'
      exact bnd_skip hS IH hk (by simp only [sizeS] at hN; omega) env stk fmem hA
    | assign x e =>
      obtain ⟨ce, cx, hce, hcx, rfl⟩ := compiles_assign hc
      exact bnd_assignLike hG hce hcx hat hj' (by simp only [stmtTemps] at ht; omega) hk hA Flat.Step.assign
    | ptrToInt x e =>
      obtain ⟨ce, cx, hce, hcx, rfl⟩ := compiles_ptrToInt hc
      exact bnd_assignLike hG hce hcx hat hj' (by simp only [stmtTemps] at ht; omega) hk hA Flat.Step.ptrToInt
    | intToPtr x e =>
      obtain ⟨ce, cx, hce, hcx, rfl⟩ := compiles_intToPtr hc
      exact bnd_assignLike hG hce hcx hat hj' (by simp only [stmtTemps] at ht; omega) hk hA Flat.Step.intToPtr
    | ptrAdd x p q =>
      obtain ⟨ce, cx, hce, hcx, rfl⟩ := compiles_ptrAdd hc
      exact bnd_assignLike hG hce hcx hat hj' (by simp only [stmtTemps, exprTemps] at ht ⊢; omega) hk hA
        Flat.Step.ptrAdd
    | ptrEq x p q =>
      obtain ⟨ce, cx, hce, hcx, rfl⟩ := compiles_ptrEq hc
      exact bnd_assignLike hG hce hcx hat hj' (by simp only [stmtTemps, exprTemps] at ht ⊢; omega) hk hA
        Flat.Step.ptrEq
    | addrOf x g =>
      obtain ⟨a, cx, hga, hcx, rfl⟩ := compiles_addrOf hc
      exact bnd_assignLike (e := .const (BitVec.ofNat 64 a)) (ce := [movRaxImm (BitVec.ofNat 64 a)]) hG rfl hcx hat
        hj' (by simp [exprTemps]) hk hA (Flat.Step.addrOf (by rw [← hA.ga]; exact hga))
    | load x ch p =>
      obtain ⟨ce, cx, hce, hcx, rfl⟩ := compiles_load hc
      exact bnd_load hG hce hcx hat hj' (by simp only [stmtTemps] at ht; omega) hk hA
    | store ch p v =>
      obtain ⟨ce, cv, hce, hcv, rfl⟩ := compiles_store hc
      exact bnd_store hG hce hcv hat hj' (by simp only [stmtTemps] at ht; omega)
        (by simp only [stmtTemps] at ht; omega) hk hA
    | fop x op a b => exact (compiles_fop hc).elim
    | scope x n b => exact bnd_scope hS hc hat hj' ht hex hk hA
    | call x f args => exact bnd_call hS hc hat hj' ht hk hA
    | ext x f args => exact bnd_ext hS hc hat hj' ht hex hk hA
    | seq a b =>
      obtain ⟨ca, cb, hca, hcb, rfl⟩ := compiles_seq hc
      obtain ⟨hka, hkb⟩ := At.append.mp hat
      simp only [stmtTemps] at ht
      simp only [stmtExts, List.mem_append] at hex
      have hsb : SAt prog exts c b (j + ca.length) j' :=
        ⟨cb, hcb, hkb, by rw [hj']; simp; omega, by omega, fun e he => hex e (Or.inr he)⟩
      have := IH a (.seq b k) c env stk fmem sp j (j + ca.length) (by simp only [sizeS, sizeK] at hN ⊢; omega)
        ⟨ca, hca, hka, rfl, by omega, fun e he => hex e (Or.inl he)⟩ (.seq hsb hk) (hA.cont rfl)
      refine BndOut.of_star (star_one Flat.Step.seq) ?_
      rcases this with h | ⟨n, h⟩
      · exact Or.inl h
      · exact Or.inr ⟨n, fun d ctl hD => h d ctl (hD.cont rfl rfl)⟩
    | ite e a b => exact bnd_ite hG hc hat hj' ht hex hk hA
    | loop e b => exact bnd_loop hG hc hat hj' ht hex hk hA
    | ret e => exact bnd_ret hS hc hat ht hk hA

theorem bnd_stmt (hS : Setup P L I prog exts eret) {st : Stmt} {k : Flat.FCont} {c : Ctx} {env : Flat.FLocals}
    {stk : List Flat.FFrame} {fmem : Flat.FMem} {sp j j' : Nat} (hsat : SAt prog exts c st j j')
    (hk : CodeK prog exts c k sp j') (hA : ActOK P L I c k sp) :
    BndOut fm P L I prog exts eret (.run st k env stk fmem sp) j (DynAt P L I prog exts eret c k env stk fmem sp) :=
  bnd_below hS _ st k c env stk fmem sp j j' (Nat.lt_succ_self _) hsat hk hA

end

end VerifiedCC.Spike.CodegenProof
