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
  `push`, `pop`, `call`, `jmp`, `ret`, `mov`, `cmp` and `test` are);
* `pushMem_load_not_stack`, `popMem_store_not_stack`: the fault of the
  explicit operand of `push [rbx]` (a load) or `pop [rbx]` (a store) is
  not a stack access; the implicit accesses' faults are;
* `only_unmapped_faults`: only unmapped accesses are guard faults;
* `unmapped_below_guard`: an access whose first byte is unmapped and
  below the guard is not a guard fault, whatever follows;
* `exec_refuses_past_codeHi`, `exec_refuses_wrap`: execute permission
  stops at `codeHi`, and refuses a span that wraps around the address
  space;
* `jmpRsp_stackInstr`: `jmp [rsp + 8]` and `call [rsp - 8]`, which load
  their target from the stack, are stack accesses; `jmp [rbx]` and
  `call [rbx]` are not (seventh review; `callRsp_load_guard` in
  `CodegenProof/Guard.lean` checks the machine step);
* `extCall_needs_return_slot`: at an external function's label, with the
  stack aligned and the direction flag clear but the eight bytes at `rsp`
  not all mapped, the machine is stuck: no `extCall` (seventh review);
* `undefined_all_choices`: an undefined Boolean choice (as Kraken makes
  for the flags it leaves undefined) whose two values lead to distinct
  states has both as outcomes (seventh review);
* `extRet_resumes_saved`, `extRet_slot_rewritten`: a return from the
  environment resumes at the return address saved at the call, and a
  response that writes a different byte to the return slot has no
  `extRet` step (eighth review);
* `extCall_needs_stack_slot`: at an external function's label, with the
  stack aligned, the direction flag clear and the eight bytes at `rsp`
  mapped (say, as a global), but `rsp` above `top`, the machine is stuck:
  no `extCall`, so the environment never gets a free stack reaching above
  `top` (ninth review);
* `read_refused`, `write_refused`: under permissions that refuse every
  read (resp. write), a read (resp. write) check has exactly one outcome,
  the fault `noRead` (resp. `noWrite`), never the successor state of its
  continuation. The spike's `Image.perms` grants every read and write, so
  nothing else checks that the lifting consults these permissions (tenth
  review).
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

/-- `[B + off]`, any displacement. -/
def atD (B : Reg64) (off : Int64) : AddrExpr := { base := some (.reg B), idx := none, disp := .int64 off }

/-- A `jmp` or `call` whose target is loaded from the stack is a stack
access; through another register it is not. -/
theorem jmpRsp_stackInstr :
    StackInstr (.regular .W64 .W64 (.jmp (.mem (atD .rsp 8)))) ∧
      StackInstr (.regular .W64 .W64 (.call (.mem (atD .rsp (-8))))) ∧
      ¬ StackInstr (.regular .W64 .W64 (.jmp (.mem (at0 .rbx)))) ∧
      ¬ StackInstr (.regular .W64 .W64 (.call (.mem (at0 .rbx)))) := by
  simp [StackInstr, StackOp, OnStack, atD, at0]

/-- **No call out without a return slot.** At the label of an external
function, with every other condition of `Step.extCall` met (arity, stack
alignment, direction flag clear), but the return address's eight bytes at
`rsp` not all mapped, the machine has no step: in particular it emits no
`extCall`. -/
theorem extCall_needs_return_slot (I : Image) (s : MachineState) (g : Label) (n : Nat)
    (har : I.extArity g = some n) (hn : n ≤ 6) (hpc : I.addr g = some s.pc)
    (h16 : (s.data.regs.rsp.toNat + 8) % 16 = 0) (hdf : s.data.df = false)
    (hslot : load64 s.data.dmem s.data.regs.rsp.toNat = none) :
    ∀ e t, ¬ X64.Step I (.run s []) e t := by
  intro e t h
  cases h with
  | exec hni => exact hni (Or.inr ⟨g, n, har, hpc⟩)
  | guard hni => exact hni (Or.inr ⟨g, n, har, hpc⟩)
  | extCall _ _ _ _ _ hs => rw [hslot] at hs; cases hs

/-- **No call out above the stack.** At the label of an external
function, with every other condition of `Step.extCall` met (arity, stack
alignment, direction flag clear, the return slot mapped, here over data
above the stack such as a global), but the slot not inside the stack
(`rsp + 8 > top`), the machine has no step: in particular it emits no
`extCall`. Otherwise the call's `rsp` would bound the free stack of the
environment's return, which could then change the mapped bytes between
`top` and `rsp` (ninth review). -/
theorem extCall_needs_stack_slot (I : Image) (s : MachineState) (g : Label) (n : Nat) (ra : BitVec 64)
    (har : I.extArity g = some n) (hn : n ≤ 6) (hpc : I.addr g = some s.pc)
    (h16 : (s.data.regs.rsp.toNat + 8) % 16 = 0) (hdf : s.data.df = false)
    (hslot : load64 s.data.dmem s.data.regs.rsp.toNat = some ra)
    (habove : I.top < s.data.regs.rsp.toNat + 8) :
    ∀ e t, ¬ X64.Step I (.run s []) e t := by
  intro e t h
  cases h with
  | exec hni => exact hni (Or.inr ⟨g, n, har, hpc⟩)
  | guard hni => exact hni (Or.inr ⟨g, n, har, hpc⟩)
  | extCall _ _ _ _ _ _ _ hhi => omega

/-- `s` with the adjust flag `b`. -/
def withAf (s : MachineState) (b : Bool) : MachineState :=
  { s with data := { s.data with status := { s.data.status with af := b } } }

/-- **Every machine choice is an outcome.** An undefined Boolean (Kraken's
`undefined`, as for a flag an instruction leaves undefined) whose two
values give distinct states: both states are outcomes. -/
theorem undefined_all_choices (P : Perms) (s : MachineState) :
    Out P (.undefined fun b : Bool => .done (withAf s b)) (.next (withAf s true)) ∧
      Out P (.undefined fun b : Bool => .done (withAf s b)) (.next (withAf s false)) ∧
      withAf s true ≠ withAf s false :=
  ⟨.undefined _ true (.done _), .undefined _ false (.done _), fun h => by
    have := congrArg (fun t : MachineState => t.data.status.af) h
    simp [withAf] at this⟩

/-- **A return resumes at the saved address.** Whatever the environment's
response, `extRet` resumes at the return address `ra` saved by the pending
call, and the return slot still holds it (eighth review). -/
theorem extRet_resumes_saved (I : Image) (s : MachineState) (sv : Saved) (ra : BitVec 64) (ctl : List Ctl)
    (v : BitVec 64) (acc : List Access) (t : XState)
    (h : X64.Step I (.wait s (.ext sv ra :: ctl)) (some (.extRet v acc)) t) :
    ∃ d', t = .run ⟨d', Int64.ofBitVec ra⟩ ctl ∧ load64 d'.dmem sv.rsp.toNat = some ra := by
  cases h with
  | extRet _ hload hdm => exact ⟨_, rfl, hdm ▸ hload⟩

theorem byte_insert_self (m : DataMem) {a : Nat} (ha : a < 2 ^ 64) (v : BitVec 8) :
    byte (m.insert (BitVec.ofNat 64 a) (UInt8.ofBitVec v)) a = some v := by
  unfold byte
  rw [if_pos ha, Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert]
  simp

/-- The low byte of an eight-byte load is the byte at its address. -/
theorem load64_low {m : DataMem} {a : Nat} {r : BitVec 64} (h : load64 m a = some r) :
    byte m a = some (r.extractLsb' 0 8) := by
  unfold load64 at h
  split at h
  · rename_i b0 b1 b2 b3 b4 b5 b6 b7 h0 _ _ _ _ _ _ _
    cases h
    rw [h0]
    congr 1
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.extractLsb'_toNat, BitVec.toNat_append_eq_mul_add]
    have := b0.isLt
    simp only [Nat.shiftRight_zero]
    omega
  · cases h

/-- **A response that rewrites the return slot has no return.** If the
environment's response writes a byte to the slot of the pending call's
return address that differs from the saved address's byte there, no
`extRet` step takes it: the machine does not resume at the rewritten
address (eighth review). -/
theorem extRet_slot_rewritten (I : Image) (s : MachineState) (sv : Saved) (ra : BitVec 64) (ctl : List Ctl)
    (v : BitVec 64) (b : BitVec 8) (hb : b ≠ ra.extractLsb' 0 8) (t : XState) :
    ¬ X64.Step I (.wait s (.ext sv ra :: ctl)) (some (.extRet v [.write sv.rsp.toNat b])) t := by
  intro h
  cases h with
  | extRet hEnv hload =>
    obtain ⟨_, -, hacc⟩ := hEnv
    cases hacc with
    | write _ hnil =>
      cases hnil
      have h1 := load64_low hload
      rw [byte_insert_self _ sv.rsp.toNat_lt] at h1
      exact hb (Option.some.inj h1)

/-! ### Refused accesses (tenth review) -/

/-- An address space that permits no read, every write and every
instruction fetch. -/
def noReadPerms : Perms := ⟨fun _ => False, fun _ => True, fun _ => True⟩

/-- An address space that permits every read and instruction fetch and no
write. -/
def noWritePerms : Perms := ⟨fun _ => True, fun _ => False, fun _ => True⟩

/-- **A refused read faults and does not continue.** Under permissions
that refuse every read, a read check whose continuation would give the
state `s` has exactly one outcome, the fault `noRead` of its span: never
`.next s`. -/
theorem read_refused (s : MachineState) (span : Std.Rco Kraken.AddressBound) (o : Outcome MachineData) :
    Out noReadPerms (.require_read_access span fun _ => .done s) o ↔ o = .fault (.noRead span) := by
  constructor
  · intro h
    -- Not by constructor arity: whatever the premises of `readOk`, its
    -- case must be refuted from the refused permission.
    cases h <;> first | rfl | simp_all [noReadPerms]
  · rintro rfl; exact .readBad fun h => h

/-- **A refused write faults and does not continue.** Under permissions
that refuse every write, a write check whose continuation would give the
state `s` has exactly one outcome, the fault `noWrite` of its span: never
`.next s`. -/
theorem write_refused (s : MachineState) (span : Std.Rco Kraken.AddressBound) (o : Outcome MachineData) :
    Out noWritePerms (.require_write_access span fun _ => .done s) o ↔ o = .fault (.noWrite span) := by
  constructor
  · intro h
    -- Not by constructor arity: whatever the premises of `writeOk`, its
    -- case must be refuted from the refused permission.
    cases h <;> first | rfl | simp_all [noWritePerms]
  · rintro rfl; exact .writeBad fun h => h

end VerifiedCC.Spike.TargetTests
