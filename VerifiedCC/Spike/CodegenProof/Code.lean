/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Read

/-!
# Codegen proof: where the code of statements and continuations sits

`SAt prog exts c s j j'`: the code of statement `s` in context `c` lies at
`[j, j')` of the laid-out program. `CodeK prog exts c k sp j`: from index
`j`, the code performs the flat continuation `k`, for a stack pointer
`sp` (through jumps and labels, then the code of the next statement, the
loop to re-enter, the scope to close, or the function epilogue).

Control transfers (`jmp`, `jcc`, `call`, `ret`) as `Reach` steps, with the
targets resolved through the layout's unique labels.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

/-- The code of `s` in context `c` sits at `[j, j')`; its temporaries fit
the frame and its external calls are among `exts`. -/
def SAt (prog : Program) (exts : List (String × Nat)) (c : Ctx) (s : Stmt) (j j' : Nat) : Prop :=
  ∃ code, Compiles c s code ∧ At prog j code ∧ j' = j + code.length ∧ stmtTemps s < c.fi.temps ∧
    ∀ e ∈ stmtExts s, e ∈ exts

/-- A context with `sz` more bytes of scope objects. -/
def _root_.VerifiedCC.Spike.Codegen.Ctx.grow (c : Ctx) (sz : Nat) : Ctx := { c with depth := c.depth + sz }

/-- The code from index `j` performs the continuation `k` from stack
pointer `sp`. -/
inductive CodeK (prog : Program) (exts : List (String × Nat)) : Ctx → Flat.FCont → Nat → Nat → Prop
  | goto {c k sp j j' l} : prog[j]? = some (i64 (w := .W64) (.jmp (relTo l))) → prog[j']? = some (.label l) →
      CodeK prog exts c k sp j' → CodeK prog exts c k sp j
  | label {c k sp j l} : prog[j]? = some (.label l) → CodeK prog exts c k sp (j + 1) → CodeK prog exts c k sp j
  | seq {c s k sp j j'} : SAt prog exts c s j j' → CodeK prog exts c k sp j' → CodeK prog exts c (.seq s k) sp j
  | loop {c e b k sp j j'} : SAt prog exts c (.loop e b) j j' → CodeK prog exts c k sp j' →
      CodeK prog exts c (.loop e b k) sp j
  | endScope {c sz k sp j} : 0 < sz → sz % 8 = 0 → prog[j]? = some (i64 (.add (.reg Reg.rsp) (.imm (.int64 (Int64.ofNat sz))))) →
      CodeK prog exts c k (sp + sz) (j + 1) → CodeK prog exts (c.grow sz) (.endScope (sp + sz) k) sp j
  | stop {c sp' sp j} : c.depth = 0 → At prog j (movRaxImm 0 :: retSeq c) →
      CodeK prog exts c (.stop sp' sp (sp + c.fi.overhead)) sp j

theorem Ctx.grow_fi (c : Ctx) (sz : Nat) : (c.grow sz).fi = c.fi := rfl
theorem Ctx.grow_depth (c : Ctx) (sz : Nat) : (c.grow sz).depth = c.depth + sz := rfl

/-- The frame of the activation: `sp + depth` is its lowest byte, and it
spans the frame overhead. -/
theorem CodeK.frame {prog : Program} {exts : List (String × Nat)} {c : Ctx} {k : Flat.FCont} {sp j : Nat}
    (h : CodeK prog exts c k sp j) : k.frame.1 = sp + c.depth ∧ k.frame.2 = k.frame.1 + c.fi.overhead := by
  induction h with
  | goto _ _ _ ih | label _ _ ih => exact ih
  | seq _ _ ih | loop _ _ ih => exact ih
  | endScope _ _ _ _ ih =>
    simp only [Flat.FCont.frame, Ctx.grow_depth, Ctx.grow_fi] at ih ⊢; omega
  | stop h0 _ => simp [Flat.FCont.frame, h0]

/-! ### Control transfers -/

variable {I : Image} {ctl : List Ctl} {stk : Prop} {prog : Program} [l : WellFormedLayout prog]
  {Q : MachineState → Prop} {n k : Nat} {s : MachineState}

theorem label!_at {j : Nat} {lb : String} (hj : prog[j]? = some (.label lb)) :
    @Kraken.Labels.label! prog.toExecutable.labels lb = prog.toExecutable.addrOf j :=
  @Kraken.Labels.label!_of_label? prog.toExecutable.labels _ _ (label_at hj)

theorem reach_jmp {lb : String} {j : Nat} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W64) (.jmp (relTo lb)))) (hj : prog[j]? = some (.label lb))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (h : Reach I ctl stk Q n ⟨s.data, prog.toExecutable.addrOf j⟩) : Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := GuardFault I) hG hk hpc (Or.inl fun _ h => h) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_jmp (hG.perm hk) (wpf_done (by rw [label!_at hj]; exact h))

theorem reach_jcc {lb : String} {j : Nat} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W64) (.jcc .z lb))) (hj : prog[j]? = some (.label lb))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (h1 : s.data.status.zf = true → Reach I ctl stk Q n ⟨s.data, prog.toExecutable.addrOf j⟩)
    (h2 : s.data.status.zf = false → Reach I ctl stk Q n ⟨s.data, prog.toExecutable.addrOf (k + 1)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := GuardFault I) hG hk hpc (Or.inl fun _ h => h) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  refine wp_jcc (hG.perm hk) ?_
  cases hz : s.data.status.zf with
  | true =>
    have : CondCode.interp .z s.data.status = true := by simp [CondCode.interp, hz]
    rw [this, if_pos (rfl : true = true)]; exact wpf_done (by rw [label!_at hj]; exact h1 hz)
  | false =>
    have : CondCode.interp .z s.data.status = false := by simp [CondCode.interp, hz]
    rw [this]; exact wpf_done (h2 hz)

theorem reach_call {lb : String} {j : Nat} {old : List (BitVec 8)} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W64) (.call (relTo lb)))) (hj : prog[j]? = some (.label lb))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : Flat.readBytes (byte s.data.dmem) (s.data.regs.get64 .rsp - 8).toNat 8 = some old)
    (h : Reach I ctl stk Q n ⟨{ s.data with regs := s.data.regs.set64 .rsp (s.data.regs.get64 .rsp - 8), dmem := Mem.storeInt s.data.dmem (BitVec.ofNat 64 (s.data.regs.get64 .rsp - 8).toNat) 8 (prog.toExecutable.addrOf (k + 1)).toBitVec.toInt }, prog.toExecutable.addrOf j⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := GuardFault I) hG hk hpc (Or.inl fun _ h => h) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_call (hG.perm hk) hr (wpf_done (by rw [label!_at hj]; exact h))

/-- A `call` whose push hits the unmapped guard faults. -/
theorem reach_call_guard {lb : String} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W64) (.call (relTo lb))))
    (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : Flat.readBytes (byte s.data.dmem) (s.data.regs.get64 .rsp - 8).toNat 8 = none)
    (htop : byte s.data.dmem (2 ^ 64 - 1) = none)
    (hg : I.guardLo ≤ (s.data.regs.get64 .rsp - 8).toNat ∧ (s.data.regs.get64 .rsp - 8).toNat < I.stackLo) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := GuardFault I) hG hk hpc (Or.inl fun _ h => h) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  refine wp_call_none (hG.perm hk) hr htop ?_
  simp only [GuardFault, BitVec.ofNat_toNat, BitVec.setWidth_eq]; exact hg

theorem reach_ret {bs : List (BitVec 8)} (hG : Good I prog)
    (hk : prog[k]? = some (i64 (w := .W64) .ret)) (hpc : s.pc = prog.toExecutable.addrOf k)
    (hr : Flat.readBytes (byte s.data.dmem) (s.data.regs.get64 .rsp).toNat 8 = some bs)
    (h : Reach I ctl stk Q n ⟨{ s.data with regs := s.data.regs.set64 .rsp (s.data.regs.get64 .rsp + 8) },
        Int64.ofBitVec (Mem.ofBytes bs)⟩) :
    Reach I ctl stk Q (n + 1) s := by
  refine Reach.instr (F := GuardFault I) hG hk hpc (Or.inl fun _ h => h) ?_
  rw [hpc]; letI := prog.toExecutable.labels
  exact wp_ret (hG.perm hk) hr (wpf_done h)

/-- A label takes no step: the address after it is its own. -/
theorem reach_label {lb : String} (hk : prog[k]? = some (.label lb)) (hpc : s.pc = prog.toExecutable.addrOf k)
    (h : Reach I ctl stk Q n ⟨s.data, prog.toExecutable.addrOf (k + 1)⟩) : Reach I ctl stk Q n s := by
  rw [label_pc hk, ← hpc] at h; exact h

end VerifiedCC.Spike.CodegenProof
