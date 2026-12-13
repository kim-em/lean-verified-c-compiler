/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.SimEnv

/-!
# Calls

* **Kraken's `call`** (`jumpWp_callRel`, `jumpWp_callReg`): the address of
  the next instruction pushed at `rsp - 8`, control at the target; if
  the push is refused, its fault is the implicit stack access of `call`.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit

open VerifiedCC.Sem VerifiedCC.IR VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Backend.X64
  VerifiedCC.Compile

/-! ## Kraken's `call` -/

/-- `call l` (`rel32`). -/
def callRel (l : Kraken.Label) : Directive := i64 (w := .W64) (.call (relTo l) false)

/-- `call R`. -/
def callReg (R : Reg64) : Directive := i64 (w := .W64) (.call (.reg (r64 R)) false)

section KrakenCall

variable {I : Image} {F : Fault → Prop}

/-- The machine data after `call` pushed `v` from `s`. -/
def pushed (s : MachineData) (v : BitVec 64) : MachineData :=
  { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - 8),
           dmem := Mem.storeInt s.dmem (s.regs.get64 .rsp - 8) 8 v.toInt }

theorem jumpWp_callRel {J : MachineState → Prop} {pc : Int64} {s : MachineData} {l : Kraken.Label}
    {old : List (BitVec 8)}
    (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (callRel l))⟩)
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = some old)
    (hW : ∀ x, (s.regs.get64 .rsp - 8).toNat ≤ x → x < (s.regs.get64 .rsp - 8).toNat + 8 → ¬ I.ReadOnlyAt x)
    (hJ : J ⟨pushed s (pc + .ofNat (dirSize (callRel l))).toBitVec, @Kraken.label! I.exe.labels l⟩) :
    JumpWp I F pc ⟨callRel l, dirSize (callRel l)⟩ J s := by
  letI := I.exe.labels; letI := I.exe.resolver
  simp only [JumpWp, callRel, relTo, i64, Directive.interp, Instr.interp, WpF, Operation.interp,
    RelRegOrMem.interp, ConstExpr.interp!]
  refine ⟨hp, ?_⟩
  refine wp_mstore (s := { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - Width.W64.bytesv) })
    (w := .W64) hr hW ?_
  simp only [WpF]
  refine (congrArg J ?_).mp hJ
  simp only [pushed, callRel, relTo, i64]
  congr 1
  generalize pc + Int64.ofNat _ = q
  apply Int64.toBitVec_inj.mp
  simp only [Int64.toBitVec_add, Int64.toBitVec_sub]
  rw [BitVec.add_comm, BitVec.sub_add_cancel]
  rfl

theorem jumpWp_callReg {J : MachineState → Prop} {pc : Int64} {s : MachineData} {R : Reg64}
    {old : List (BitVec 8)}
    (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (callReg R))⟩)
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = some old)
    (hW : ∀ x, (s.regs.get64 .rsp - 8).toNat ≤ x → x < (s.regs.get64 .rsp - 8).toNat + 8 → ¬ I.ReadOnlyAt x)
    (hJ : J ⟨pushed s (pc + .ofNat (dirSize (callReg R))).toBitVec, Int64.ofBitVec (s.regs.get64 R)⟩) :
    JumpWp I F pc ⟨callReg R, dirSize (callReg R)⟩ J s := by
  letI := I.exe.labels; letI := I.exe.resolver
  simp only [JumpWp, callReg, i64, Directive.interp, Instr.interp, WpF, Operation.interp,
    RelRegOrMem.interp, r64, get_low64]
  refine ⟨hp, ?_⟩
  refine wp_mstore (s := { s with regs := s.regs.set64 .rsp (s.regs.get64 .rsp - Width.W64.bytesv) })
    (w := .W64) hr hW ?_
  simp only [WpF]
  exact hJ

/-- `call l` whose push reaches an unmapped byte: the refused write of the
return address's span. -/
theorem jumpWp_callRel_none {J : MachineState → Prop} {pc : Int64} {s : MachineData} {l : Kraken.Label}
    (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (callRel l))⟩)
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none)
    (hF : F (.noWrite (accSpan (s.regs.get64 .rsp - 8) 8))) :
    JumpWp I F pc ⟨callRel l, dirSize (callRel l)⟩ J s := by
  letI := I.exe.labels; letI := I.exe.resolver
  simp only [JumpWp, callRel, relTo, i64, Directive.interp, Instr.interp, WpF, Operation.interp,
    RelRegOrMem.interp, ConstExpr.interp!, MachineData.store]
  exact ⟨hp, wp_write_none _ _ hr htop hF _⟩

theorem jumpWp_callReg_none {J : MachineState → Prop} {pc : Int64} {s : MachineData} {R : Reg64}
    (hp : I.canExec ⟨pc, pc + .ofNat (dirSize (callReg R))⟩)
    (hr : readBytes (byte s.dmem) (s.regs.get64 .rsp - 8).toNat 8 = none)
    (htop : byte s.dmem (2 ^ 64 - 1) = none)
    (hF : F (.noWrite (accSpan (s.regs.get64 .rsp - 8) 8))) :
    JumpWp I F pc ⟨callReg R, dirSize (callReg R)⟩ J s := by
  letI := I.exe.labels; letI := I.exe.resolver
  simp only [JumpWp, callReg, i64, Directive.interp, Instr.interp, WpF, Operation.interp,
    RelRegOrMem.interp, r64, get_low64, MachineData.store]
  exact ⟨hp, wp_write_none _ _ hr htop hF _⟩

end KrakenCall

end VerifiedCC.Proof.Emit
