/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Target.X64

/-!
# Regression tests of the target lifting, independent of the proofs

Checks of the definitions of `Target/X64.lean` that import nothing else,
complementing the machine-level checks of `CodegenProof/Guard.lean`.
`scripts/mutation-check.sh` checks that each rejects its mutation
(docs/design/MUTATIONS.md):

* `add_not_stackInstr`: `add [rsp], rax` is not a stack access (only
  `push`, `pop`, `call`, `ret`, `mov`, `cmp` and `test` are);
* `pushMem_load_not_stack`, `popMem_store_not_stack`: the fault of the
  explicit operand of `push [rbx]` (a load) or `pop [rbx]` (a store) is
  not a stack access; the implicit accesses' faults are;
* `only_unmapped_faults`: only unmapped accesses are guard faults;
* `unmapped_below_guard`: an access whose first byte is unmapped and
  below the guard is not a guard fault, whatever follows;
* `exec_refuses_past_codeHi`, `exec_refuses_wrap`: execute permission
  stops at `codeHi`, and refuses a span that wraps around the address
  space.
-/

namespace VerifiedCC.Spike.TargetTests

open VerifiedCC.Target VerifiedCC.Target.X64

/-- `[B]`. -/
def at0 (B : Reg64) : AddrExpr := { base := some (.reg B), idx := none, disp := .int64 0 }

/-- Arithmetic on a stack slot is not a stack access. -/
theorem add_not_stackInstr :
    ¬ StackInstr (.regular .W64 .W64 (.add (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rax .W64))))) := by
  simp [StackInstr, StackOp]

/-- `push [rbx]`: a fault of the load of `[rbx]` is not a stack access,
whatever its address; the fault of the store at `rsp - 8` is. -/
theorem pushMem_load_not_stack (rsp : UInt64) (m : DataMem) (a : BitVec 64) :
    ¬ (StackInstr (.regular .W64 .W64 (.push (.regOrMem (.mem (at0 .rbx))))) ∨
        ImplicitStackFault rsp (.regular .W64 .W64 (.push (.regOrMem (.mem (at0 .rbx))))) (.unmappedLoad m a 64)) ∧
      ImplicitStackFault rsp (.regular .W64 .W64 (.push (.regOrMem (.mem (at0 .rbx)))))
        (.unmappedStore m (rsp.toBitVec - 8) 64) := by
  refine ⟨?_, rfl⟩
  simp [StackInstr, StackOp, ImplicitStackFault, Operand.addrs, RegOrMem.addrs, OnStack, at0]

/-- `pop [rbx]`: a fault of the store to `[rbx]` is not a stack access,
whatever its address; the fault of the load at `rsp` is. -/
theorem popMem_store_not_stack (rsp : UInt64) (m : DataMem) (a : BitVec 64) :
    ¬ (StackInstr (.regular .W64 .W64 (.pop (.mem (at0 .rbx)))) ∨
        ImplicitStackFault rsp (.regular .W64 .W64 (.pop (.mem (at0 .rbx)))) (.unmappedStore m a 64)) ∧
      ImplicitStackFault rsp (.regular .W64 .W64 (.pop (.mem (at0 .rbx)))) (.unmappedLoad m rsp.toBitVec 64) := by
  refine ⟨?_, rfl⟩
  simp [StackInstr, StackOp, ImplicitStackFault, RegOrMem.addrs, OnStack, at0]

/-- A divide error, a misaligned stack pointer, or an access the
permissions refuse is never a guard fault. -/
theorem only_unmapped_faults (I : Image) (a : BitVec 64) (sp : Std.Rco Int64) :
    ¬ GuardFault I .divide ∧ ¬ GuardFault I (.unalignedSp a) ∧ ¬ GuardFault I (.noExec sp) := by
  simp [GuardFault]

/-- An access whose first byte is unmapped and below `guardLo` is not a
guard fault: its first unmapped byte is outside the guard, whatever the
bytes after it. -/
theorem unmapped_below_guard (I : Image) (m : DataMem) (a : BitVec 64) (hlo : a.toNat < I.guardLo)
    (ha : m.get? a = none) : ¬ GuardFault I (.unmappedLoad m a 64) := by
  intro h
  obtain ⟨i, -, -, hall, hge, -⟩ := h
  cases i with
  | zero => simp at hge; omega
  | succ i => have := hall 0 (by omega); rw [BitVec.add_zero, ha] at this; cases this

/-- With code `[0x1000, 0x2000)`, an instruction straddling `codeHi` may
not execute; one ending at `codeHi` may. -/
theorem exec_refuses_past_codeHi (I : Image) (hlo : I.codeLo = 0x1000) (hhi : I.codeHi = 0x2000) :
    ¬ I.perms.exec ⟨Int64.ofNat 0x1FF8, Int64.ofNat 0x2008⟩ ∧ I.perms.exec ⟨Int64.ofNat 0x1FF0, Int64.ofNat 0x2000⟩ := by
  simp only [Image.perms, hlo, hhi]
  decide

/-- Even with code covering the whole address space, a span that wraps
past `2 ^ 64` may not execute. -/
theorem exec_refuses_wrap (I : Image) (hlo : I.codeLo = 0) (hhi : I.codeHi = 2 ^ 64) :
    ¬ I.perms.exec ⟨Int64.ofNat (2 ^ 64 - 8), Int64.ofNat 8⟩ := by
  simp only [Image.perms, hlo, hhi]
  decide

end VerifiedCC.Spike.TargetTests
