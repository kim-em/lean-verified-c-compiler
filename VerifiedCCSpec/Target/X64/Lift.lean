/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Kraken

/-!
# Lifting Kraken's effect trees to a relation

Kraken's `Executable.step` produces an `Effects` tree: a successor state, or
a fault, or a request for an access check or a nondeterministic choice that
continues the tree. Kraken's own `Effects.All` grants every access and
merges every fault. Here we keep them apart, because they mean different
things for the compiler's theorem:

* a fault the hardware raises (`#GP`, `#DE`, `#UD`, a halt, an access the address space
  does not permit, an unmapped address) is a *fault outcome*. Whether it is
  allowed is decided by the target semantics: only a guard-page probe is a
  permitted fault (PLAN.md, *Finite stack*); every other fault is reported
  separately so that the theorem can rule it out;
* an instruction Kraken does not model is *unimplemented*. It has no
  meaning, so the target is stuck there, and the compiler must not emit it;
* an `undefined` choice may be resolved to any value: every resolution is a
  separate outcome, so a property of all outcomes holds whatever the
  hardware does.

The address space's permissions are a parameter.
-/

namespace VerifiedCC.Target

open Kraken

/-- What the address space permits. -/
structure Perms where
  read : Std.Rco AddressBound → Prop
  write : Std.Rco AddressBound → Prop
  exec : Std.Rco Int64 → Prop

/-- Why a step faulted. -/
inductive Fault where
  | gpUnaligned (addr : BitVec 64) (w : Nat)
  | divide
  /-- `#UD`: an invalid opcode (Kraken's `invalid_opcode`). -/
  | invalidOpcode
  /-- The processor halted (Kraken's `halt`). -/
  | halt
  | unalignedSp (sp : BitVec 64)
  /-- A breakpoint instruction (Kraken's `breakpoint`; only AArch64's `BRK`
  produces it, never an x86-64 instruction). -/
  | breakpoint (imm : BitVec 16)
  /-- A pointer-authentication failure (Kraken's `pac_fail`; AArch64 only). -/
  | pacFail
  | noRead (span : Std.Rco AddressBound)
  | noWrite (span : Std.Rco AddressBound)
  | noExec (span : Std.Rco Int64)
  /-- A load of `bits` bits at `addr` from memory `dmem` touched an
  unmapped byte (Kraken's `nonmem_load`). -/
  | unmappedLoad (dmem : DataMem) (addr : BitVec 64) (bits : Nat)
  /-- A store of `bits` bits at `addr` into memory `dmem` touched an
  unmapped byte (Kraken's `nonmem_store`). -/
  | unmappedStore (dmem : DataMem) (addr : BitVec 64) (bits : Nat)

/-- The outcomes of one effect tree. -/
inductive Outcome (Data : Type) where
  | next (s : MachineState Data)
  | fault (f : Fault)
  | unimplemented (msg : String)

/-- `Out P e o`: the effect tree `e` can end in `o` under permissions `P`.
There is no MMIO, so a load or store outside the mapped bytes faults; the
fault keeps the memory, the base address and the width Kraken reports, so
that the target semantics can find the byte that faulted. -/
inductive Out {Data : Type} (P : Perms) : Effects Data → Outcome Data → Prop
  | done (s : MachineState Data) : Out P (.done s) (.next s)
  | unimplemented (msg : String) : Out P (.unimplemented msg) (.unimplemented msg)
  | gpUnaligned (addr : BitVec 64) (w : Nat) :
      Out P (.gp_unaligned addr w) (.fault (.gpUnaligned addr w))
  | divide : Out P .divide_error (.fault .divide)
  | invalidOpcode : Out P .invalid_opcode (.fault .invalidOpcode)
  | halt : Out P .halt (.fault .halt)
  | unalignedSp (sp : BitVec 64) : Out P (.unaligned_sp sp) (.fault (.unalignedSp sp))
  | breakpoint (imm : BitVec 16) : Out P (.breakpoint imm) (.fault (.breakpoint imm))
  | pacFail : Out P .pac_fail (.fault .pacFail)
  | nonmemLoad (dmem : DataMem) (addr : BitVec 64) (bits : Nat) (ret) :
      Out P (.nonmem_load dmem addr bits ret) (.fault (.unmappedLoad dmem addr bits))
  | nonmemStore (dmem : DataMem) (addr : BitVec 64) {bits : Nat} (v : BitVec bits) (ret) :
      Out P (.nonmem_store dmem addr v ret) (.fault (.unmappedStore dmem addr bits))
  | undefined {α : Type} [NondetSupportingType α] (ret : α → Effects Data) (a : α) {o} :
      Out P (ret a) o → Out P (.undefined ret) o
  | readOk {span ok o} : P.read span → Out P (ok ()) o → Out P (.require_read_access span ok) o
  | readBad {span ok} : ¬ P.read span →
      Out P (.require_read_access span ok) (.fault (.noRead span))
  | writeOk {span ok o} : P.write span → Out P (ok ()) o → Out P (.require_write_access span ok) o
  | writeBad {span ok} : ¬ P.write span →
      Out P (.require_write_access span ok) (.fault (.noWrite span))
  | execOk {span ok o} : P.exec span → Out P (ok ()) o → Out P (.require_exec_access span ok) o
  | execBad {span ok} : ¬ P.exec span →
      Out P (.require_exec_access span ok) (.fault (.noExec span))

/-- Every effect tree has an outcome: choices of type `α` are inhabited
through `NondetSupportingType.from_hash`. -/
theorem Out.exists {Data : Type} (P : Perms) : ∀ e : Effects Data, ∃ o, Out P e o
  | .done s => ⟨_, .done s⟩
  | .unimplemented m => ⟨_, .unimplemented m⟩
  | .gp_unaligned a w => ⟨_, .gpUnaligned a w⟩
  | .divide_error => ⟨_, .divide⟩
  | .invalid_opcode => ⟨_, .invalidOpcode⟩
  | .halt => ⟨_, .halt⟩
  | .unaligned_sp sp => ⟨_, .unalignedSp sp⟩
  | .breakpoint imm => ⟨_, .breakpoint imm⟩
  | .pac_fail => ⟨_, .pacFail⟩
  | .nonmem_load d a b r => ⟨_, .nonmemLoad d a b r⟩
  | .nonmem_store d a v r => ⟨_, .nonmemStore d a v r⟩
  | @Effects.undefined _ α _ ret =>
      let ⟨o, h⟩ := Out.exists P (ret (NondetSupportingType.from_hash 0))
      ⟨o, .undefined ret _ h⟩
  | .require_read_access span ok => by
      by_cases h : P.read span
      · obtain ⟨o, ho⟩ := Out.exists P (ok ()); exact ⟨o, .readOk h ho⟩
      · exact ⟨_, .readBad h⟩
  | .require_write_access span ok => by
      by_cases h : P.write span
      · obtain ⟨o, ho⟩ := Out.exists P (ok ()); exact ⟨o, .writeOk h ho⟩
      · exact ⟨_, .writeBad h⟩
  | .require_exec_access span ok => by
      by_cases h : P.exec span
      · obtain ⟨o, ho⟩ := Out.exists P (ok ()); exact ⟨o, .execOk h ho⟩
      · exact ⟨_, .execBad h⟩

/-- When every access is permitted, a property of all outcomes is Kraken's
`Effects.All`, restricted to successor states. This ties the lifting to the
predicate Kraken's own proofs use. -/
theorem Out.all_of {Data : Type} {post : MachineState Data → Prop} :
    ∀ e : Effects Data, Effects.All post e →
      ∀ o, Out ⟨fun _ => True, fun _ => True, fun _ => True⟩ e o →
        ∀ s, o = .next s → post s := by
  intro e he o ho
  induction ho with
  | done s => intro s' h; cases h; simpa [Effects.All] using he
  | unimplemented | gpUnaligned | divide | invalidOpcode | halt | unalignedSp | breakpoint | pacFail
  | nonmemLoad | nonmemStore | readBad h | writeBad h | execBad h => intro _ h; cases h
  | undefined ret a _ ih => exact ih (by simp [Effects.All] at he; exact he a)
  | readOk _ _ ih | writeOk _ _ ih | execOk _ _ ih => exact ih (by simpa [Effects.All] using he)

end VerifiedCC.Target
