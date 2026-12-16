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

/-! ## The data accesses of an outcome (milestone 4, volatile accesses)

A volatile access is an event (docs/TARGET-SEMANTICS.md, *Volatile
accesses*), and the same instruction makes an ordinary or a volatile
access, so the target semantics needs to know which spans of memory an
instruction reads and writes. Kraken's step asks for every data access
before making it (`require_read_access`, `require_write_access`, with the
span of the bytes; `MachineData.load`, `MachineData.store`), so the
accesses on the way to an outcome are those the tree asks for and the
permissions grant. `OutA` is `Out` that also lists them, in order. An
access the permissions refuse ends the tree in a fault before it is
made, so it is not listed; nor is the fetch of the instruction
(`require_exec_access`). -/

/-- A data access: a read or a write of the bytes `span`. -/
inductive DataAccess where
  | read (span : Std.Rco AddressBound)
  | write (span : Std.Rco AddressBound)

/-- The span of an access. -/
def DataAccess.span : DataAccess → Std.Rco AddressBound
  | .read s | .write s => s

/-- `OutA P e o accs`: the effect tree `e` can end in `o` under
permissions `P` (as `Out`), making the data accesses `accs` on the way. -/
inductive OutA {Data : Type} (P : Perms) : Effects Data → Outcome Data → List DataAccess → Prop
  | done (s : MachineState Data) : OutA P (.done s) (.next s) []
  | unimplemented (msg : String) : OutA P (.unimplemented msg) (.unimplemented msg) []
  | gpUnaligned (addr : BitVec 64) (w : Nat) :
      OutA P (.gp_unaligned addr w) (.fault (.gpUnaligned addr w)) []
  | divide : OutA P .divide_error (.fault .divide) []
  | invalidOpcode : OutA P .invalid_opcode (.fault .invalidOpcode) []
  | halt : OutA P .halt (.fault .halt) []
  | unalignedSp (sp : BitVec 64) : OutA P (.unaligned_sp sp) (.fault (.unalignedSp sp)) []
  | breakpoint (imm : BitVec 16) : OutA P (.breakpoint imm) (.fault (.breakpoint imm)) []
  | pacFail : OutA P .pac_fail (.fault .pacFail) []
  | nonmemLoad (dmem : DataMem) (addr : BitVec 64) (bits : Nat) (ret) :
      OutA P (.nonmem_load dmem addr bits ret) (.fault (.unmappedLoad dmem addr bits)) []
  | nonmemStore (dmem : DataMem) (addr : BitVec 64) {bits : Nat} (v : BitVec bits) (ret) :
      OutA P (.nonmem_store dmem addr v ret) (.fault (.unmappedStore dmem addr bits)) []
  | undefined {α : Type} [NondetSupportingType α] (ret : α → Effects Data) (a : α) {o accs} :
      OutA P (ret a) o accs → OutA P (.undefined ret) o accs
  | readOk {span ok o accs} : P.read span → OutA P (ok ()) o accs →
      OutA P (.require_read_access span ok) o (.read span :: accs)
  | readBad {span ok} : ¬ P.read span →
      OutA P (.require_read_access span ok) (.fault (.noRead span)) []
  | writeOk {span ok o accs} : P.write span → OutA P (ok ()) o accs →
      OutA P (.require_write_access span ok) o (.write span :: accs)
  | writeBad {span ok} : ¬ P.write span →
      OutA P (.require_write_access span ok) (.fault (.noWrite span)) []
  | execOk {span ok o accs} : P.exec span → OutA P (ok ()) o accs →
      OutA P (.require_exec_access span ok) o accs
  | execBad {span ok} : ¬ P.exec span →
      OutA P (.require_exec_access span ok) (.fault (.noExec span)) []

/-- `OutA` forgets to `Out`: the outcomes are the same. -/
theorem OutA.out {Data : Type} {P : Perms} {e : Effects Data} {o : Outcome Data} {accs : List DataAccess}
    (h : OutA P e o accs) : Out P e o := by
  induction h with
  | done s => exact .done s
  | unimplemented m => exact .unimplemented m
  | gpUnaligned a w => exact .gpUnaligned a w
  | divide => exact .divide
  | invalidOpcode => exact .invalidOpcode
  | halt => exact .halt
  | unalignedSp sp => exact .unalignedSp sp
  | breakpoint imm => exact .breakpoint imm
  | pacFail => exact .pacFail
  | nonmemLoad d a b r => exact .nonmemLoad d a b r
  | nonmemStore d a v r => exact .nonmemStore d a v r
  | undefined ret a _ ih => exact .undefined ret a ih
  | readOk hp _ ih => exact .readOk hp ih
  | readBad hp => exact .readBad hp
  | writeOk hp _ ih => exact .writeOk hp ih
  | writeBad hp => exact .writeBad hp
  | execOk hp _ ih => exact .execOk hp ih
  | execBad hp => exact .execBad hp

/-- Every outcome of `Out` is reached with some accesses. -/
theorem Out.outA {Data : Type} {P : Perms} {e : Effects Data} {o : Outcome Data}
    (h : Out P e o) : ∃ accs, OutA P e o accs := by
  induction h with
  | done s => exact ⟨_, .done s⟩
  | unimplemented m => exact ⟨_, .unimplemented m⟩
  | gpUnaligned a w => exact ⟨_, .gpUnaligned a w⟩
  | divide => exact ⟨_, .divide⟩
  | invalidOpcode => exact ⟨_, .invalidOpcode⟩
  | halt => exact ⟨_, .halt⟩
  | unalignedSp sp => exact ⟨_, .unalignedSp sp⟩
  | breakpoint imm => exact ⟨_, .breakpoint imm⟩
  | pacFail => exact ⟨_, .pacFail⟩
  | nonmemLoad d a b r => exact ⟨_, .nonmemLoad d a b r⟩
  | nonmemStore d a v r => exact ⟨_, .nonmemStore d a v r⟩
  | undefined ret a _ ih => obtain ⟨accs, h⟩ := ih; exact ⟨_, .undefined ret a h⟩
  | readOk hp _ ih => obtain ⟨accs, h⟩ := ih; exact ⟨_, .readOk hp h⟩
  | readBad hp => exact ⟨_, .readBad hp⟩
  | writeOk hp _ ih => obtain ⟨accs, h⟩ := ih; exact ⟨_, .writeOk hp h⟩
  | writeBad hp => exact ⟨_, .writeBad hp⟩
  | execOk hp _ ih => obtain ⟨accs, h⟩ := ih; exact ⟨_, .execOk hp h⟩
  | execBad hp => exact ⟨_, .execBad hp⟩

end VerifiedCC.Target
