/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Basic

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
  refine ⟨ce.length + 1, fun d ctl hD => ?_⟩
  refine cond_reach (n := 0 + 1) hG hce (At.append.mpr ⟨hke, At.cons.mpr ⟨htest, At.nil⟩⟩) (by omega)
    hD.act.slots rfl fun d₁ hz hsc hdf htk => ?_
  have hD₁ := hD.after_expr hk.frame hsc hdf htk
  refine reach_jcc hG hjcc hlab₁ rfl (fun h => .done ?_) (fun h => .done ?_)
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
  refine ⟨ce.length + 1, fun d ctl hD => ?_⟩
  refine reach_label hlab₁ rfl ?_
  refine cond_reach (n := 0 + 1) hG hce (At.append.mpr ⟨hke, At.cons.mpr ⟨htest, At.nil⟩⟩) (by omega)
    hD.act.slots rfl fun d₁ hz hsc hdf htk => ?_
  have hD₁ := hD.after_expr hk.frame hsc hdf htk
  refine reach_jcc hG hjcc hlab₂ rfl (fun h => .done ?_) (fun h => .done ?_)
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
