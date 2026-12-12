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
  refine ⟨ce.length, fun d ctl hD => ?_⟩
  rw [← hlen]
  refine assignLike_reach hG hce hcx hat ht hD.act rfl fun d' ha hsc hdf hfk => ?_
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
  exact ⟨by simp [Flat.lts], by simp [Flat.lts], by simp [Flat.lts], h⟩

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
  refine ⟨ce.length + 1, fun d ctl hD => ?_⟩
  rw [← hlen]
  refine load_reach hG hce hcx hat ht hD.act rfl hT (fun bs hbs d' ha hsc hdf hfk => ?_) fun hn => ?_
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
  refine ⟨ce.length + cv.length + 2, fun d ctl hD => ?_⟩
  rw [← hlen]
  refine store_reach hG hce hcv hat ht htv hD.act rfl hT (fun fm' hw d' ha hsc hdf hkr => ?_) fun hn => ?_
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
