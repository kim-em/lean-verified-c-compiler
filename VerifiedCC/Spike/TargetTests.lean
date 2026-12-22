/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.Target.X64.Machine

/-!
# Regression tests of the target lifting, independent of the proofs

Checks of the definitions of `Target/X64/Machine.lean` that import nothing else,
complementing the machine-level checks of `CodegenProof/Guard.lean`.
`scripts/mutation-check.sh` checks that each rejects its mutation
(docs/design/MUTATIONS.md):

* `operand_stackInstr`: whatever the operation, a memory operand on the
  stack makes a stack access: `add [rsp], rax`, `movzx rax, byte [rsp -
  8]`, `xchg [rsp], rax` (fifteenth review; before, of the operations with
  memory operands only `mov`, `cmp` and `test` were);
* `nonOperand_not_stackInstr`: `add [rbx], rax` is not a stack access, nor
  are `movs` and `stos`, which access memory away from their operands, nor
  `lea rax, [rsp]`, which accesses none; nor, whatever the registers,
  `btc [rsp], rax`, which accesses the word of bit `rax` counted from
  `rsp` (a stack access only for some values of `rax`, `btcGuard_faults`);
* `pushMem_load_not_stack`, `popMem_store_not_stack`: the refused
  access of the explicit operand of `push [rbx]` (a read) or `pop [rbx]`
  (a write) is not a stack access; the implicit accesses' are;
* `only_unmapped_faults`: only refused reads and writes are guard faults;
* `unmapped_below_guard`: an access whose first byte is unmapped and
  below the guard is not a guard fault, whatever follows;
* `exec_refuses_past_codeHi`, `exec_two_ranges`, `exec_touching_ranges`,
  `exec_refuses_wrap`: execute permission stops at a code range's upper
  endpoint, grants a span only inside one range (two touching ranges are
  not merged), and refuses a span that wraps around the address space;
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
* `extRet_resumes_saved`, `extRet_slot_reused`: a return from the
  environment resumes at the return address saved at the call (eighth
  review), whatever the return slot holds afterwards: a response that
  leaves another byte in the slot, unlisted or by a listed write, returns
  to the saved address (twenty-second review; before, it had no `extRet`
  step, `extRet_slot_rewritten`);
* `extCall_needs_stack_slot`: at an external function's label, with the
  stack aligned, the direction flag clear and the eight bytes at `rsp`
  mapped (say, as a global), but `rsp` above `top`, the machine is stuck:
  no `extCall`, so the environment never gets a free stack reaching above
  `top` (ninth review);
* `read_refused`, `write_refused`: under permissions that refuse every
  read (resp. write), a read (resp. write) check has exactly one outcome,
  the fault `noRead` (resp. `noWrite`), never the successor state of its
  continuation (tenth review; until the fourteenth review the spike's
  `Image.perms` granted every read and write, so nothing else checked that
  the lifting consults these permissions);
* `exec_refused`: the same for instruction fetch: under permissions that
  refuse every fetch, an execute check has exactly one outcome, the fault
  `noExec` (eleventh review);
* `wrapNop_no_step`: a NOP whose directive claims `2 ^ 64` bytes, at
  `0x1000` in an image loaded but for its extent (`wrapNop_not_loaded`;
  since the twenty-fourth review `Loaded.extent` excludes the image, and
  `Fetch` still refuses the directive): Kraken fetches it on the
  empty span `[0x1000, 0x1000)`, which `Image.canExec` grants, and returns to
  the same state (`wrapNop_stutters`), yet the machine has no step there,
  since the directive's extent, computed without wrapping, runs past
  `codeHi` (`Fetch`; eleventh review);
* `jmp0_no_step`: a relative jump by `0` whose directive claims no bytes,
  followed by a one-byte NOP at the same address `0x1000`, in a loaded
  image (`jmp0_loaded`): Kraken executes the jump first, on the empty span,
  and returns to the same state (`jmp0_stutters`), yet the machine has no
  step there, since an instruction at `pc` has no size (`Fetch`; twelfth
  review);
* `sizedLabel_no_step`: a label whose directive claims one byte, at
  `0x1000`, followed by a one-byte NOP at `0x1001`, in a loaded image
  (`sizedLabel_loaded`): Kraken runs the label by moving on to `0x1001`
  (`sizedLabel_steps`), yet the machine has no step there, since no
  instruction at `pc` has a size (`Fetch`; thirteenth review);
* `loaded_code_refused`: in a loaded image every read or write of a span
  starting in the code is refused (`Image.perms` grants only mapped
  bytes; fourteenth review);
* `pushGuard_faults`: `push rax` with `rsp` at `stackLo`, in a loaded
  image (`perm_loaded`), steps to `fault`: its write into the guard is
  refused (`noWrite`), and the refusal is a witnessed exhaustion
  (fourteenth review);
* `guardRead_denied`: `mov rax, [0x10800]`, a load from the guard by an
  instruction that is not a stack access, in the same image: every
  outcome is the refused read (`noRead`) of `[0x10800, 0x10808)`, never a
  successor state; the refusal is a guard fault, but not by a stack
  access, so the machine's only step records the fault in `failHw`
  (fourteenth review; seventeenth: recorded, where it had no step);
* `codeRead_denied`: `mov rax, [0x1000]`, a load from the code: every
  outcome is the refused read of `[0x1000, 0x1008)`, which is no guard
  fault, so the machine's only step records it in `failHw` (fourteenth
  review);
* `movzxGuard_faults`, `addGuard_faults`: `movzx rax, byte [rsp - 8]`
  and `add [rsp - 8], rax` (a read and write of the slot) with `rsp` at
  `stackLo`, in a raw image with nothing mapped (`stkImage`), step to
  `fault`: the refused read is in the guard and the instructions are stack
  accesses (fifteenth review; `movzx` was stuck);
* `movzxRbx_stuck`: `movzx rax, byte [rbx]` with `rbx` in the guard: every
  outcome is the refused read, a guard fault, but not by a stack access,
  so the machine's only step records it in `failHw` (fifteenth review);
* `movzxIdxGuard_faults`: `movzx rax, byte [rsp + rcx*8 - 8]` with `rsp`
  at `stackLo` and `rcx = 0`: Kraken's address is `rsp - 8`, the stack
  slot the operand names (`StackAddr`), so the refused read in the guard
  is a stack access and the machine steps to `fault` (seventeenth review;
  every indexed operand was refused);
* `movzxIdxMoved_fails`: the same load with `rsp = 0x11008` and
  `rcx = -1`: Kraken's address `0x10FF8` is in the guard, but it is not
  the slot `rsp - 8`, so the refused read is a guard fault but no stack
  access: the step goes to `failHw`, not to `fault` (seventeenth review);
* `failed_stuck`, `divZero_failHw`, `unimpl_unsupported`: the failed
  states `failHw` and `unsupported` are stuck and are not the permitted
  `fault`; `div rcx` with `rcx = 0` steps only to `failHw s .divide`, so
  its behaviour is `stuck` and never `fault`; an unimplemented outcome
  steps to `unsupported` (seventeenth review);
* `movzxEspGuard_faults`: `movzx rax, byte [esp - 8]`, at the 32-bit
  address size, with `rsp` at `stackLo = 0x11000`: the truncated address
  is the full `rsp - 8`, in the guard, so the refused read is a stack
  access and the machine steps to `fault` (sixteenth review; it was
  stuck);
* `movzxEspMoved_stuck`: the same instruction with
  `rsp = 0x1_0001_1000`: the truncated address `0x10FF8` is in the guard,
  but it is not `rsp - 8`, so the refused read is not a stack access and
  the machine's only step records it in `failHw` (sixteenth review);
* `popEsp_accessRegs`: `pop [esp]` addresses its destination with `rsp`
  after the increment (`Operation.accessRegs`): with `rsp = 0xFFFF_FFF8`
  the truncation moves it, so it is not a stack access; with
  `rsp = 0x11000` it is (sixteenth review);
* `shl_af_both`: `shl rax, 1`, which leaves the adjust flag undefined, in
  a raw image: from the same state the machine has a `Step.exec` to a
  state with `af` set and one to a state with `af` clear, so the lifting
  keeps every choice of a loaded instruction (sixteenth review);
* `btcGuard_faults`: `btc qword [rsp - 8], rcx` with `rsp` at `stackLo`
  and `rcx = 0` or `rcx = 63`: the word offset is `0`, so Kraken reads the
  eight bytes at `rsp - 8`, in the guard, the stack slot the operand names
  (`StackAddr` with `Operation.wordOffset`), and the machine steps to
  `fault` (eighteenth review; it went to `failHw`);
* `btcMoved_fails`: the same instruction with `rsp = 0x10FF8` and
  `rcx = 64`: Kraken reads the next word, `0x10FF8`, in the guard, but not
  the slot `rsp - 8`, so the refused read is a guard fault but no stack
  access: the step goes to `failHw` (eighteenth review);
* `btcNeg_fails`: the same instruction with `rsp` at `stackLo` and
  `rcx = -1` or `rcx = -64`: Kraken divides the signed bit index rounding
  down, so it reads the word below, `0x10FF0`, in the guard, not the slot
  `rsp - 8`: the step goes to `failHw`, never `fault` (nineteenth review);
* `zData_no_step`: a one-byte `byteArray` declared with size zero before a
  NOP at `0x1000`, in a loaded raw image: Kraken runs the data first and
  reports `unimplemented` (`zData_unimplemented`), so the data is not
  inert (`Inert`), `Fetch` fails and the machine has no step (twenty-first
  review; it stepped to `unsupported`);
* `extNoAddr_not_boundary`, `envNoAddr_not_boundary`,
  `entryNoInstr_not_boundary`: an external with no address, an exported
  function with no address for `envRet` (so `callIn` has no step), and an
  exported function whose label is at no instruction (so the state after
  `callIn` has no step) are not loaded (`Boundary.extAddr`, `envAddr`,
  `entryFetch`; twenty-first review);
* `extRet_slot_reused`: see above (twenty-second review);
* `extGuard_not_boundary`: an external whose label is in the guard (where
  no instruction is) is not loaded, so `extCall` never intercepts a jump
  into the guard or the stack (`Boundary.offStack`; twenty-second review;
  `Boundary.inCode` since the twenty-third);
* `extSeven_not_boundary`: an external of seven arguments, at whose
  address the machine has no step, is not loaded (`Boundary.arity`;
  twenty-second review);
* `callIn_vacated_slot`: inside an external call, a call in whose return
  address is pushed into the call's own return slot, which the callee
  popped (`rsp` the call's `rsp`), steps (`bound` is the call's
  `rsp + 8`; twenty-third review, before which it had no step);
* `envData_not_boundary`: an image whose `envRet` is at a label in data
  outside the code, the guard and the stack, where `retOut` would return
  from data, is not loaded (`Boundary.inCode`; twenty-third review);
* `wrapStub_not_loaded`: an image whose oversized directive wraps a later
  instruction round onto an external's stub, where `Boundary.stub`, which
  sees only the first group of directives at an address, cannot see it,
  is not loaded (`Loaded.extent`; twenty-fourth review);
* `edge_extent_inclusive`, `edge_loaded`, `edge_not_loaded` (#490's
  second and third reviews): an executable ending exactly at `2 ^ 47`
  is loaded (with nothing mapped), and one ending a byte past it is not;
* `missJcc_not_loaded`: an image whose `jz` targets a label it does not
  have, fetchable and with its boundary holding, is not loaded
  (`Loaded.labels`; twenty-fifth review);
* `highCode_not_loaded`: an image whose code lies at the non-canonical
  address `2 ^ 47`, fetchable and below `2 ^ 64`, is not loaded
  (`Loaded.canonical`; twenty-fifth review).
-/

namespace VerifiedCC.Spike.TargetTests

open VerifiedCC.Target VerifiedCC.Target.X64

/-- `[B]`. -/
def at0 (B : Reg64) : AddrExpr := { base := some (.reg B), idx := none, disp := .int64 0 }

/-- `[B + off]`, any displacement. -/
def atD (B : Reg64) (off : Int64) : AddrExpr := { base := some (.reg B), idx := none, disp := .int64 off }

/-- **A memory operand on the stack makes a stack access, whatever the
operation** (fifteenth review): `add [rsp], rax`, `movzx rax, byte [rsp -
8]` and `xchg [rsp], rax` are stack accesses, as `mov` is. -/
theorem operand_stackInstr :
    StackInstr (.regular .W64 .W64 (.add (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rax .W64)))) false) ∧
      StackInstr (.regular .W64 .W64 (.movzx (w' := .W8) (.reg (.low .rax .W64)) (.mem (atD .rsp (-8)))) false) ∧
      StackInstr (.regular .W64 .W64 (.xchg (.mem (at0 .rsp)) (.low .rax .W64)) false) := by
  simp [StackInstr, StackOp, Operation.memOperands, RegOrMem.addrs, Operand.addrs, OnStack, at0, atD]

/-- **The memory operands of Kraken's scalar SSE, SSE bitwise and FMA3
operations are stack accesses** (the repin to Kraken `46dc5a28c`, which
added them to `AvxOperation`): `addsd xmm0, [rsp + 8]`, `andps xmm0,
[rsp]`, `cvtsi2sd xmm0, qword [rsp]`, `cvttsd2si rax, [rsp]` and
`vfmadd231sd xmm0, xmm1, [rsp]` each access their stack slot
(`AvxOperation.addrs`), so the guard rule sees them. -/
theorem sse_operand_stackInstr :
    StackInstr (.avx .W64 .W128 (.addsd (.xmm .mm0) (.mem (atD .rsp 8)))) ∧
      StackInstr (.avx .W64 .W128 (.andps (.avx (.xmm .mm0)) (.mem (at0 .rsp)))) ∧
      StackInstr (.avx .W64 .W128 (.cvtsi2sd .W64 (.xmm .mm0) (.mem (at0 .rsp)))) ∧
      StackInstr (.avx .W64 .W128 (.cvttsd2si .W64 (.low .rax .W64) (.mem (at0 .rsp)))) ∧
      StackInstr (.avx .W64 .W128 (.vfmadd231sd (.xmm .mm0) (.xmm .mm1) (.mem (at0 .rsp)))) := by
  simp [StackInstr, AvxOperation.addrs, AvxRegOrMem.addrs, RegOrMem.addrs, OnStack, at0, atD]

/-- **Accesses away from the stack are not stack accesses**: a memory
operand through another register (`add [rbx], rax`), and the operations
that access memory away from their operands, `movs` and `stos` (through
`rsi` and `rdi`), are not; nor is `lea rax, [rsp]`, which accesses no
memory. Nor is `btc [rsp], rax` whatever the registers: it accesses the
word of bit `rax` counted from `rsp` (`Operation.wordOffset`), which is
the stack slot `[rsp]` only for some values of `rax` (`StackInstrAt`;
`btcGuard_faults`, `btcMoved_fails`). -/
theorem nonOperand_not_stackInstr :
    ¬ StackInstr (.regular .W64 .W64 (.add (.mem (at0 .rbx)) (.regOrMem (.reg (.low .rax .W64)))) false) ∧
      ¬ StackInstr (.regular .W64 .W64 (.movs false) false) ∧ ¬ StackInstr (.regular .W64 .W64 (.stos true) false) ∧
      ¬ StackInstr (.regular .W64 .W64 (.btc (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rax .W64)))) false) ∧
      ¬ StackInstr (.regular .W64 .W64 (.lea (.low .rax .W64) (at0 .rsp)) false) := by
  simp [StackInstr, StackOp, Operation.memOperands, Operation.ImplicitStack, RegOrMem.addrs, Operand.addrs,
    OnStack, at0]

/-- **The operations and operands Kraken `b20d114` added.** An `rsp`-based
operand with an `fs:` override does not address the stack (`OnStack`);
`leave`, which reads at `rbp`, is never a stack access; `bt [rsp], rax`
has `btc`'s word offset (`Operation.offsetReg`), so it is not a stack
access whatever the registers; `xadd [rsp], rax` and `lock add [rsp], rax`
are. -/
theorem b20d114_stackInstr :
    ¬ StackInstr (.regular .W64 .W64 (.add (.mem { at0 .rsp with seg := some .fs })
        (.regOrMem (.reg (.low .rax .W64)))) false) ∧
      ¬ StackInstr (.regular .W64 .W64 .leave false) ∧
      ¬ StackInstr (.regular .W64 .W64 (.bt (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rax .W64)))) false) ∧
      StackInstr (.regular .W64 .W64 (.xadd (.mem (at0 .rsp)) (.low .rax .W64)) false) ∧
      StackInstr (.regular .W64 .W64 (.add (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rax .W64)))) true) := by
  simp [StackInstr, StackOp, Operation.memOperands, Operation.ImplicitStack, RegOrMem.addrs, Operand.addrs,
    OnStack, at0]

/-- **All four bit tests with a register bit index have a word offset**
(`Operation.offsetReg`, docs/TRUST.md): `bt`, `bts`, `btr` and `btc
[rsp], rax` each name `rax`, so none is a stack access whatever the
registers; with an immediate bit index none has one (its word offset is
0). -/
theorem bitTests_offsetReg :
    (Operation.offsetReg (w := .W64) (.bt (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rax .W64)))) = some (.low .rax .W64)) ∧
      (Operation.offsetReg (w := .W64) (.bts (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rax .W64)))) = some (.low .rax .W64)) ∧
      (Operation.offsetReg (w := .W64) (.btr (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rax .W64)))) = some (.low .rax .W64)) ∧
      (Operation.offsetReg (w := .W64) (.btc (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rax .W64)))) = some (.low .rax .W64)) ∧
      (Operation.offsetReg (w := .W64) (.bt (.mem (at0 .rsp)) (.imm (.int64 5))) = none) ∧
      (Operation.offsetReg (w := .W64) (.bts (.mem (at0 .rsp)) (.imm (.int64 5))) = none) ∧
      (Operation.offsetReg (w := .W64) (.btr (.mem (at0 .rsp)) (.imm (.int64 5))) = none) ∧
      (Operation.offsetReg (w := .W64) (.btc (.mem (at0 .rsp)) (.imm (.int64 5))) = none) ∧
      ¬ StackInstr (.regular .W64 .W64 (.bts (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rax .W64)))) false) ∧
      ¬ StackInstr (.regular .W64 .W64 (.btr (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rax .W64)))) false) ∧
      StackInstr (.regular .W64 .W64 (.bts (.mem (at0 .rsp)) (.imm (.int64 5))) false) ∧
      StackInstr (.regular .W64 .W64 (.btr (.mem (at0 .rsp)) (.imm (.int64 5))) false) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
  simp [StackInstr, StackOp, Operation.memOperands, Operation.ImplicitStack, RegOrMem.addrs, Operand.addrs,
    OnStack, at0]

/-- **The word boundary of `bts` and `btr` with a register bit index**
(`Operation.wordOffset`, which `StackInstrAt` adds to the operand's
address): with bit index `rcx = 63` the bit lies in the word at the
operand (offset 0), with `rcx = 64` in the next one (offset 8), as for
`btc` (`btcGuard_faults`, `btcMoved_fails`). -/
theorem bitTests_wordOffset_boundary (r : Reg64s) :
    (r.rcx = UInt64.ofNat 63 →
      Operation.wordOffset r (w := .W64) (.bts (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rcx .W64)))) = 0 ∧
      Operation.wordOffset r (w := .W64) (.btr (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rcx .W64)))) = 0) ∧
    (r.rcx = UInt64.ofNat 64 →
      Operation.wordOffset r (w := .W64) (.bts (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rcx .W64)))) = 8 ∧
      Operation.wordOffset r (w := .W64) (.btr (.mem (at0 .rsp)) (.regOrMem (.reg (.low .rcx .W64)))) = 8) := by
  have h63 : r.rcx = UInt64.ofNat 63 → r.get (Reg.low .rcx .W64) = BitVec.ofNat 64 63 := fun h => by
    show ((r.rcx.toBitVec).drop 0).take 64 = _; rw [h]; rfl
  have h64 : r.rcx = UInt64.ofNat 64 → r.get (Reg.low .rcx .W64) = BitVec.ofNat 64 64 := fun h => by
    show ((r.rcx.toBitVec).drop 0).take 64 = _; rw [h]; rfl
  refine ⟨fun h => ?_, fun h => ?_⟩
  · simp only [Operation.wordOffset, Operation.offsetReg, h63 h]; decide
  · simp only [Operation.wordOffset, Operation.offsetReg, h64 h]; decide

/-- `push [rbx]`: a refused read (of `[rbx]`) is not a stack access,
whatever its span; the refused write of the span at `rsp - 8` is. -/
theorem pushMem_load_not_stack (rsp : UInt64) (span span' : Std.Rco Kraken.AddressBound)
    (h : span'.lower.val = (rsp.toBitVec - 8).toNat) :
    ¬ (StackInstr (.regular .W64 .W64 (.push (.regOrMem (.mem (at0 .rbx)))) false) ∨
        ImplicitStackFault rsp (.regular .W64 .W64 (.push (.regOrMem (.mem (at0 .rbx)))) false) (.noRead span)) ∧
      ImplicitStackFault rsp (.regular .W64 .W64 (.push (.regOrMem (.mem (at0 .rbx)))) false) (.noWrite span') := by
  refine ⟨?_, h⟩
  simp [StackInstr, StackOp, Operation.memOperands, Operation.ImplicitStack, ImplicitStackFault,
      Operand.addrs, RegOrMem.addrs, OnStack, at0]

/-- `pop [rbx]`: a refused write (to `[rbx]`) is not a stack access,
whatever its span; the refused read of the span at `rsp` is. -/
theorem popMem_store_not_stack (rsp : UInt64) (span span' : Std.Rco Kraken.AddressBound)
    (h : span'.lower.val = rsp.toNat) :
    ¬ (StackInstr (.regular .W64 .W64 (.pop (.mem (at0 .rbx))) false) ∨
        ImplicitStackFault rsp (.regular .W64 .W64 (.pop (.mem (at0 .rbx))) false) (.noWrite span)) ∧
      ImplicitStackFault rsp (.regular .W64 .W64 (.pop (.mem (at0 .rbx))) false) (.noRead span') := by
  refine ⟨?_, h⟩
  simp [StackInstr, StackOp, Operation.memOperands, Operation.ImplicitStack, ImplicitStackFault,
      RegOrMem.addrs, OnStack, at0]

/-- A divide error, a misaligned stack pointer, a refused fetch, or one of
Kraken's unmapped-load and unmapped-store faults (which `Image.perms`
pre-empts) is never a guard fault: only refused reads and writes are. -/
theorem only_unmapped_faults (I : Image) (m m' : DataMem) (a : BitVec 64) (n : Nat) (sp : Std.Rco Int64) :
    ¬ GuardFault I m .divide ∧ ¬ GuardFault I m (.unalignedSp a) ∧ ¬ GuardFault I m (.noExec sp) ∧
      ¬ GuardFault I m (.unmappedLoad m' a n) ∧ ¬ GuardFault I m (.unmappedStore m' a n) := by
  simp [GuardFault]

/-- An access whose first byte is unmapped and below `guardLo` is not a
guard fault: its first unmapped byte is outside the guard, whatever the
bytes after it. -/
theorem unmapped_below_guard (I : Image) (m : DataMem) (span : Std.Rco Kraken.AddressBound)
    (hlo : span.lower.val < I.guardLo) (ha : byte m span.lower.val = none) :
    ¬ GuardFault I m (.noRead span) ∧ ¬ GuardFault I m (.noWrite span) := by
  have : ¬ FirstUnmappedInGuard I m span := fun ⟨a, h1, _, _, hall, hge, _⟩ => by
    by_cases he : a = span.lower.val
    · omega
    · have := hall span.lower.val (Nat.le_refl _) (by omega)
      rw [ha] at this; cases this
  exact ⟨this, fun h => this h.1⟩

/-- **A write touching read-only data is never a guard fault** (PR 10,
second review): a write span that covers a read-only byte (say mapped
`.rodata` just below `guardLo`) and then runs into the guard is refused
whether or not the guard is there, so even when its first unmapped byte is
in the guard it is not permitted stack exhaustion. A read of the same span
is (`FirstUnmappedInGuard` is all a refused read needs). -/
theorem readOnly_write_not_guard (I : Image) (m : DataMem) (span : Std.Rco Kraken.AddressBound) (a : Nat)
    (h1 : span.lower.val ≤ a) (h2 : a < span.upper.val) (hro : I.ReadOnlyAt a)
    (hg : FirstUnmappedInGuard I m span) :
    ¬ GuardFault I m (.noWrite span) ∧ GuardFault I m (.noRead span) :=
  ⟨fun h => h.2 a h1 h2 hro, hg⟩

/-- With code `[0x1000, 0x2000)`, an instruction straddling `codeHi` may
not execute; one ending at `codeHi` may. -/
theorem exec_refuses_past_codeHi (I : Image) (hc : I.code = [(0x1000, 0x2000)]) :
    ¬ I.canExec ⟨Int64.ofNat 0x1FF8, Int64.ofNat 0x2008⟩ ∧ I.canExec ⟨Int64.ofNat 0x1FF0, Int64.ofNat 0x2000⟩ := by
  simp only [Image.canExec, hc]
  decide

/-- With two code ranges `[0x1000, 0x2000)` and `[0x3000, 0x4000)`, a
span inside either may execute, and one running from the first into the
gap or across into the second may not. -/
theorem exec_two_ranges (I : Image) (hc : I.code = [(0x1000, 0x2000), (0x3000, 0x4000)]) :
    I.canExec ⟨Int64.ofNat 0x1FF0, Int64.ofNat 0x2000⟩ ∧ I.canExec ⟨Int64.ofNat 0x3000, Int64.ofNat 0x3008⟩ ∧
      ¬ I.canExec ⟨Int64.ofNat 0x1FF8, Int64.ofNat 0x2008⟩ ∧ ¬ I.canExec ⟨Int64.ofNat 0x1FF8, Int64.ofNat 0x3008⟩ := by
  simp only [Image.canExec, hc]
  decide

/-- With two touching code ranges `[0x1000, 0x2000)` and `[0x2000,
0x3000)`, a span ending exactly at `0x2000` may execute, and so may one
starting there, but a span crossing `0x2000` may not: a span lies in one
range, the ranges are not merged. -/
theorem exec_touching_ranges (I : Image) (hc : I.code = [(0x1000, 0x2000), (0x2000, 0x3000)]) :
    I.canExec ⟨Int64.ofNat 0x1FF8, Int64.ofNat 0x2000⟩ ∧ I.canExec ⟨Int64.ofNat 0x2000, Int64.ofNat 0x2008⟩ ∧
      ¬ I.canExec ⟨Int64.ofNat 0x1FF8, Int64.ofNat 0x2008⟩ := by
  simp only [Image.canExec, hc]
  decide

/-- Even with code covering the whole address space, a span that wraps
past `2 ^ 64` may not execute. -/
theorem exec_refuses_wrap (I : Image) (hc : I.code = [(0, 2 ^ 64)]) :
    ¬ I.canExec ⟨Int64.ofNat (2 ^ 64 - 8), Int64.ofNat 8⟩ := by
  simp only [Image.canExec, hc]
  decide

/-- A `jmp` or `call` whose target is loaded from the stack is a stack
access; through another register it is not. -/
theorem jmpRsp_stackInstr :
    StackInstr (.regular .W64 .W64 (.jmp (.mem (atD .rsp 8)) false) false) ∧
      StackInstr (.regular .W64 .W64 (.call (.mem (atD .rsp (-8))) false) false) ∧
      ¬ StackInstr (.regular .W64 .W64 (.jmp (.mem (at0 .rbx)) false) false) ∧
      ¬ StackInstr (.regular .W64 .W64 (.call (.mem (at0 .rbx)) false) false) := by
  simp [StackInstr, StackOp, Operation.memOperands, Operation.ImplicitStack, RelRegOrMem.addrs, OnStack,
      atD, at0]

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
  | guard hni | hwFault hni | unimpl hni => exact hni (Or.inr ⟨g, n, har, hpc⟩)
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
  | guard hni | hwFault hni | unimpl hni => exact hni (Or.inr ⟨g, n, har, hpc⟩)
  | extCall _ _ _ _ _ _ _ hhi => omega

/-- **No call out with the direction flag set** (twentieth review). At the
label of an external function, with the arity and the stack alignment of
`Step.extCall` met, but the direction flag set, the machine has no step:
in particular it emits no `extCall`. The SysV ABI requires the flag clear
at a call. -/
theorem extCall_needs_df_clear (I : Image) (s : MachineState) (g : Label) (n : Nat)
    (har : I.extArity g = some n) (hpc : I.addr g = some s.pc)
    (hdf : s.data.df = true) :
    ∀ e t, ¬ X64.Step I (.run s []) e t := by
  intro e t h
  cases h with
  | exec hni => exact hni (Or.inr ⟨g, n, har, hpc⟩)
  | guard hni | hwFault hni | unimpl hni => exact hni (Or.inr ⟨g, n, har, hpc⟩)
  | extCall _ _ _ _ hdf' => rw [hdf] at hdf'; cases hdf'

/-- **No return to the environment with the direction flag set**
(twentieth review). At `envRet`, with the callee-saved registers and the
stack pointer as the environment left them, the machine emits `retOut`
when the direction flag is clear, and has no `retOut` step when it is set:
the SysV ABI requires the flag clear on return. -/
theorem retOut_needs_df_clear (I : Image) (s : MachineState) (sv : Saved) (ctl : List Ctl)
    (hpc : I.addr I.envRet = some s.pc) (hsv : sv.Holds s.data.regs) :
    (s.data.df = true → ∀ v t, ¬ X64.Step I (.run s (.env sv :: ctl)) (some (.retOut v)) t) ∧
      (s.data.df = false →
        X64.Step I (.run s (.env sv :: ctl)) (some (.retOut s.data.regs.rax.toBitVec)) (.wait s ctl)) := by
  refine ⟨fun hdf v t h => ?_, fun hdf => .retOut hpc hsv (by simp [hdf])⟩
  cases h with
  | retOut _ _ hdf' => rw [hdf] at hdf'; cases hdf'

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
call, with `rsp` just above the return slot (eighth review; until the
twenty-second the slot also had to hold `ra` afterwards). -/
theorem extRet_resumes_saved (I : Image) (s : MachineState) (sv : Saved) (ra : BitVec 64) (ctl : List Ctl)
    (v : BitVec 64) (acc : List Access) (t : XState)
    (h : X64.Step I (.wait s (.ext sv ra :: ctl)) (some (.extRet v acc)) t) :
    ∃ d', t = .run ⟨d', Int64.ofBitVec ra⟩ ctl ∧ d'.regs.rsp = sv.rsp + 8 := by
  cases h with
  | extRet _ _ _ hrsp =>
    -- the state resumed is at `ra` itself
    refine ⟨_, ?_, hrsp⟩
    rfl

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

theorem byte_insert_ne (m : DataMem) {a a' : Nat} (ha : a < 2 ^ 64) (hne : a' ≠ a) (v : BitVec 8) :
    byte (m.insert (BitVec.ofNat 64 a) (UInt8.ofBitVec v)) a' = byte m a' := by
  unfold byte
  split
  · rename_i ha'
    rw [Std.ExtHashMap.get?_eq_getElem?, Std.ExtHashMap.getElem?_insert, Std.ExtHashMap.get?_eq_getElem?]
    have : (BitVec.ofNat 64 a == BitVec.ofNat 64 a') = false := by
      rw [beq_eq_false_iff_ne]; intro e
      have := congrArg BitVec.toNat e
      rw [BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at this
      exact hne this.symm
    rw [this]; rfl
  · rfl

/-- The registers after a return from the environment that preserves the
callee-saved registers and pops the return address, with result `v` and
memory `m'`. -/
def retData (d : MachineData) (sv : Saved) (v : BitVec 64) (m' : DataMem) : MachineData :=
  { d with
    regs := { d.regs with rbx := sv.rbx, rbp := sv.rbp, r12 := sv.r12, r13 := sv.r13, r14 := sv.r14, r15 := sv.r15,
                          rsp := sv.rsp + 8, rax := UInt64.ofBitVec v }
    dmem := m', df := false }

/-- **A callee may reuse the return slot** (twenty-second review). A SysV
callee may pop the return address, reuse its slot and jump to the saved
address. With the slot mapped and in the stack, a response that leaves
another byte `b` in the slot, unlisted (the environment's own use of its
stack: here the slot's first byte, which is not among the accesses), or
writes it by a listed access, returns: `extRet` resumes at the saved
address `ra` with the rewritten slot. Before the twenty-second review the
slot had to hold `ra` afterwards, and neither response had a step
(`extRet_slot_rewritten`, eighth review). -/
theorem extRet_slot_reused (I : Image) (s : MachineState) (sv : Saved) (ra : BitVec 64) (ctl : List Ctl)
    (v : BitVec 64) (b : BitVec 8) (hlo : I.stackLo ≤ sv.rsp.toNat)
    (hmap : (byte s.data.dmem sv.rsp.toNat).isSome) :
    X64.Step I (.wait s (.ext sv ra :: ctl)) (some (.extRet v []))
        (.run ⟨retData s.data sv v (s.data.dmem.insert (BitVec.ofNat 64 sv.rsp.toNat) (UInt8.ofBitVec b)),
          Int64.ofBitVec ra⟩ ctl) ∧
      X64.Step I (.wait s (.ext sv ra :: ctl)) (some (.extRet v [.write sv.rsp.toNat b]))
        (.run ⟨retData s.data sv v (s.data.dmem.insert (BitVec.ofNat 64 sv.rsp.toNat) (UInt8.ofBitVec b)),
          Int64.ofBitVec ra⟩ ctl) := by
  have hlt := sv.rsp.toNat_lt
  refine ⟨.extRet ⟨_, fun a => ⟨fun hout => ?_, fun _ => ?_⟩, .nil⟩ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl rfl
    rfl, .extRet ⟨_, fun a => ⟨fun _ => rfl, fun _ => rfl⟩, .write hmap .nil⟩ rfl ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    rfl rfl rfl⟩
  · -- outside the free stack and the slot, the byte is unchanged
    by_cases ha : a = sv.rsp.toNat
    · subst ha
      exact absurd ⟨hlo, by omega⟩ hout
    · exact byte_insert_ne _ hlt ha _
  · by_cases ha : a = sv.rsp.toNat
    · subst ha; show (byte (s.data.dmem.insert _ _) _).isSome = _; rw [byte_insert_self _ hlt, hmap]; rfl
    · show (byte (s.data.dmem.insert _ _) _).isSome = _; rw [byte_insert_ne _ hlt ha]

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

/-! ### Refused fetches and wrapped directives (eleventh review) -/

/-- An address space that permits every read and write and no instruction
fetch. -/
def noExecPerms : Perms := ⟨fun _ => True, fun _ => True, fun _ => False⟩

/-- **A refused fetch faults and does not continue.** Under permissions
that refuse every instruction fetch, an execute check whose continuation
would give the state `s` has exactly one outcome, the fault `noExec` of its
span: never `.next s`. -/
theorem exec_refused (s : MachineState) (span : Std.Rco Int64) (o : Outcome MachineData) :
    Out noExecPerms (.require_exec_access span fun _ => .done s) o ↔ o = .fault (.noExec span) := by
  constructor
  · intro h
    -- Not by constructor arity: whatever the premises of `execOk`, its
    -- case must be refuted from the refused permission.
    cases h <;> first | rfl | simp_all [noExecPerms]
  · rintro rfl; exact .execBad fun h => h

/-- A NOP whose directive claims `2 ^ 64` bytes. -/
def wrapNop : Kraken.Sized Directive := { directive := .instr (.regular .W64 .W64 (.nop 1) false), size := 2 ^ 64 }

/-- A raw image (not a compiled one) whose code `[0x1000, 0x2000)` holds
only `wrapNop`, at `0x1000`. -/
def wrapImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [wrapNop], fun _ => none⟩
  extArity := fun _ => none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem wrap_at : wrapImage.exe.directivesAtAddress (Int64.ofNat 0x1000) = [wrapNop] := by
  simp [wrapImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses]

theorem wrap_labels (l : Label) : wrapImage.addr l = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [wrapImage, Kraken.Executable.withAddresses, wrapNop, Kraken.Directive.isLabel]

/-- The loader assumption holds of `wrapImage` with nothing mapped, but
for the executable's extent (`Loaded.extent`, twenty-fourth review), which
`wrapNop` runs past `2 ^ 47` (it wraps): every other field holds. `Fetch` refuses the
wrapped directive in any case (`wrapNop_no_step`), whether or not the image
is loaded. -/
theorem wrapNop_not_loaded (s : MachineState) (hm : s.data.dmem = ∅) :
    ¬ Loaded wrapImage s ∧
      (∀ r ∈ wrapImage.code, ∀ a, r.1 ≤ a → a < r.2 → byte s.data.dmem a = none) ∧
      (∀ a, wrapImage.guardLo ≤ a → a < wrapImage.stackLo → byte s.data.dmem a = none) ∧
      (∀ a, wrapImage.stackLo ≤ a → a < wrapImage.top → (byte s.data.dmem a).isSome) ∧
      Boundary wrapImage := by
  have hb : ∀ a, byte s.data.dmem a = none := fun a => by unfold byte; split <;> simp [hm]
  refine ⟨fun h => ?_, fun _ _ a _ _ => hb a, fun a _ _ => hb a, fun a h1 h2 => by simp [wrapImage] at h1 h2; omega,
    Boundary.of_none (fun _ => rfl) (fun _ h => h) (wrap_labels _)⟩
  have := h.extent
  revert this
  simp [wrapImage, wrapNop]

/-- **Kraken's step at the wrapped NOP stutters.** Its span ends modulo
`2 ^ 64`, at `0x1000`, so `Image.canExec` grants the fetch, and the step
returns the same state: without `Fetch`, `Step.exec` would take it as a
silent self-loop. -/
theorem wrapNop_stutters (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) :
    Out (wrapImage.perms s.data.dmem) (Executable.step wrapImage.exe s .done) (.next s) := by
  unfold Executable.step
  rw [hpc, wrap_at]
  simp only [Directives.interp, wrapNop, Directive.interp, Instr.interp]
  refine .execOk (by simp only [Image.perms, Image.canExec, wrapImage]; decide) ?_
  have he : Int64.ofNat 4096 + Int64.ofNat (2 ^ 64) = s.pc := by rw [hpc]; decide
  simp only [Operation.interp, he]
  exact .done s

/-- **A directive whose extent wraps is not fetched.** At the wrapped NOP
the machine has no step at all: the directive's extent, `0x1000 + 2 ^ 64`
computed on natural numbers, runs past `codeHi`, so `Fetch` fails and
neither `Step.exec` nor `Step.guard` applies (and the boundary intercepts
nothing). The machine is stuck, not faulted: a fault outcome is only a
guard-page stack access. -/
theorem wrapNop_no_step (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (ctl : List Ctl) :
    ∀ e t, ¬ X64.Step wrapImage (.run s ctl) e t := by
  intro e t h
  have hf : ¬ Fetch wrapImage s.pc := fun ⟨_, _, _, h⟩ => by
    obtain ⟨r, hr, -, this⟩ := h wrapNop (by rw [hpc, wrap_at]; simp)
    simp only [wrapImage, List.mem_singleton] at hr; subst hr
    simp [hpc, wrapNop] at this
  cases h with
  | exec _ h => exact hf h
  | guard _ h | hwFault _ h | unimpl _ h => exact hf h
  | extCall h => simp [wrapImage] at h
  | retOut h => rw [wrap_labels] at h; cases h

/-- An executable none of whose directives references a label satisfies
`LabelsResolve` (twenty-fifth review). -/
theorem noLabels_resolve {I : Image} (h : ∀ d ∈ I.exe.program, Directive.usedLabels d.directive = []) :
    LabelsResolve I := fun d hd l hl => by rw [h d hd] at hl; cases hl

/-! ### Zero-size instructions (twelfth review) -/

/-- A relative jump by `0` whose directive claims no bytes. -/
def jmp0 : Kraken.Sized Directive := { directive := .instr (.regular .W64 .W64 (.jmp (.rel (.int64 0)) false) false), size := 0 }

/-- A one-byte NOP. -/
def nop1 : Kraken.Sized Directive := { directive := .instr (.regular .W64 .W64 (.nop 1) false), size := 1 }

/-- A raw image (not a compiled one) whose code `[0x1000, 0x2000)` holds
`jmp0` then `nop1`, both at `0x1000`. -/
def jmp0Image : Image where
  exe := ⟨Int64.ofNat 0x1000, [jmp0, nop1], fun _ => none⟩
  extArity := fun _ => none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem jmp0_at : jmp0Image.exe.directivesAtAddress (Int64.ofNat 0x1000) = [jmp0, nop1] := by
  simp [jmp0Image, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, jmp0, nop1]

theorem jmp0_labels (l : Label) : jmp0Image.addr l = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [jmp0Image, Kraken.Executable.withAddresses, jmp0, nop1, Kraken.Directive.isLabel]

/-- The loader assumption holds of `jmp0Image` with nothing mapped. -/
theorem jmp0_loaded (s : MachineState) (hm : s.data.dmem = ∅) : Loaded jmp0Image s := by
  have hb : ∀ a, byte s.data.dmem a = none := fun a => by unfold byte; split <;> simp [hm]
  exact ⟨fun _ _ a _ _ => hb a, by decide, by decide, fun a _ _ => hb a, fun a h1 h2 => by simp [jmp0Image] at h1 h2; omega,
    by decide, hb _, by decide, by decide,
    Boundary.of_none (fun _ => rfl) (fun _ h => h) (jmp0_labels _),
    by simp [jmp0Image, jmp0, nop1],
    noLabels_resolve (by simp [jmp0Image, jmp0, nop1, Directive.usedLabels, Instr.usedLabels, Operation.usedLabels,
      Operand.usedLabels, RegOrMem.usedLabels, RelRegOrMem.usedLabels, AddrExpr.usedLabels, ConstExpr.usedLabels]),
    ⟨by decide, by decide, fun a _ => hb a⟩,
    (fun _ h => by cases h), ⟨rfl, rfl⟩⟩

/-- **Kraken's step at the zero-size jump stutters.** Kraken runs the
directives at `0x1000` in order, so it executes `jmp0` first, on the empty
span `[0x1000, 0x1000)`, which `Image.canExec` grants, and the jump by `0`
returns to the same state; the NOP after it is never reached. A `Fetch`
that only asked for some sized directive at `pc` (here `nop1`) would let
`Step.exec` take this as a silent self-loop. -/
theorem jmp0_stutters (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) :
    Out (jmp0Image.perms s.data.dmem) (Executable.step jmp0Image.exe s .done) (.next s) := by
  unfold Executable.step
  rw [hpc, jmp0_at]
  simp only [Directives.interp, jmp0, Directive.interp, Instr.interp]
  refine .execOk (by simp only [Image.perms, Image.canExec, jmp0Image]; decide) ?_
  simp only [Operation.interp, RelRegOrMem.interp]
  refine (fun x (hx : x = s) => by subst hx; exact .done x : ∀ x, x = s → Out _ (.done x) (.next s)) _ ?_
  cases s with
  | mk d pc => simp only at hpc; subst hpc; congr 1

/-- **A zero-size instruction is not fetched.** At `0x1000` the image is
loaded (`jmp0_loaded`) and a directive there is sized (`nop1`), yet the
machine has no step: the instruction Kraken executes first, `jmp0`, has no
size, so `Fetch` fails and neither `Step.exec` nor `Step.guard` applies
(and the boundary intercepts nothing). -/
theorem jmp0_no_step (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (ctl : List Ctl) :
    ∀ e t, ¬ X64.Step jmp0Image (.run s ctl) e t := by
  intro e t h
  have hf : ¬ Fetch jmp0Image s.pc := fun ⟨_, h, _⟩ => by
    have := h jmp0 (by rw [hpc, jmp0_at]; simp) _ rfl
    simp [jmp0] at this
  cases h with
  | exec _ h => exact hf h
  | guard _ h | hwFault _ h | unimpl _ h => exact hf h
  | extCall h => simp [jmp0Image] at h
  | retOut h => rw [jmp0_labels] at h; cases h

/-! ### Sized non-instructions (thirteenth review) -/

/-- A label whose directive claims one byte. -/
def label1 : Kraken.Sized Directive := { directive := .label "skip", size := 1 }

/-- A raw image (not a compiled one) whose code `[0x1000, 0x2000)` holds
`label1` at `0x1000` then `nop1` at `0x1001`. -/
def sizedLabelImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [label1, nop1], fun _ => none⟩
  extArity := fun _ => none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem sizedLabel_at : sizedLabelImage.exe.directivesAtAddress (Int64.ofNat 0x1000) = [label1] := by
  simp [sizedLabelImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, label1, nop1]

theorem sizedLabel_env : sizedLabelImage.addr "env" = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [sizedLabelImage, Kraken.Executable.withAddresses, label1, nop1, Kraken.Directive.isLabel]

/-- The loader assumption holds of `sizedLabelImage` with nothing mapped. -/
theorem sizedLabel_loaded (s : MachineState) (hm : s.data.dmem = ∅) : Loaded sizedLabelImage s := by
  have hb : ∀ a, byte s.data.dmem a = none := fun a => by unfold byte; split <;> simp [hm]
  exact ⟨fun _ _ a _ _ => hb a, by decide, by decide, fun a _ _ => hb a,
      fun a h1 h2 => by simp [sizedLabelImage] at h1 h2; omega,
    by decide, hb _, by decide, by decide,
    Boundary.of_none (fun _ => rfl) (fun _ h => h) (sizedLabel_env),
    by simp [sizedLabelImage, label1, nop1],
    noLabels_resolve (by simp [sizedLabelImage, label1, nop1, Directive.usedLabels, Instr.usedLabels, Operation.usedLabels]),
    ⟨by decide, by decide, fun a _ => hb a⟩,
    (fun _ h => by cases h), ⟨rfl, rfl⟩⟩

/-- **Kraken's step at the sized label moves past it.** Kraken runs a label
by moving on to `pc + size`, so its step at `0x1000` gives the same data at
`0x1001`, the NOP: a `Fetch` that asked only for some sized directive at
`pc` would let `Step.exec` take this as a silent step from a label. -/
theorem sizedLabel_steps (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) :
    Out (sizedLabelImage.perms s.data.dmem) (Executable.step sizedLabelImage.exe s .done)
      (.next ⟨s.data, Int64.ofNat 0x1001⟩) := by
  unfold Executable.step
  rw [hpc, sizedLabel_at]
  simp only [Directives.interp, label1, Directive.interp]
  exact .done _

/-- **A sized label is not fetched.** At `0x1000` the image is loaded
(`sizedLabel_loaded`) and a directive there is sized (`label1`), yet the
machine has no step: no instruction there is sized, so `Fetch` fails and
neither `Step.exec` nor `Step.guard` applies (and the boundary intercepts
nothing). -/
theorem sizedLabel_no_step (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (ctl : List Ctl) :
    ∀ e t, ¬ X64.Step sizedLabelImage (.run s ctl) e t := by
  intro e t h
  have hf : ¬ Fetch sizedLabelImage s.pc := fun ⟨⟨d, hd, hi, _⟩, _⟩ => by
    rw [hpc, sizedLabel_at, List.mem_singleton] at hd
    subst hd
    simp [label1] at hi
  cases h with
  | exec _ h => exact hf h
  | guard _ h | hwFault _ h | unimpl _ h => exact hf h
  | extCall h => simp [sizedLabelImage] at h
  | retOut h => rw [show sizedLabelImage.envRet = "env" from rfl, sizedLabel_env] at h; cases h

/-! ### Permissions from the mapping (fourteenth review) -/

/-- An absolute memory operand `[c]`: no base, no index. -/
def absAt (c : Nat) : AddrExpr := { base := none, idx := none, disp := .int64 (Int64.ofNat c) }

/-- `push rax`. -/
def pushRax : Kraken.Sized Directive :=
  { directive := .instr (.regular .W64 .W64 (.push (.regOrMem (.reg (.low .rax .W64)))) false), size := 1 }

/-- `mov rax, [0x10800]`, a load from the guard through no register. -/
def loadGuard : Kraken.Sized Directive :=
  { directive := .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.mem (absAt 0x10800))) false), size := 1 }

/-- `mov rax, [0x1000]`, a load from the code. -/
def loadCode : Kraken.Sized Directive :=
  { directive := .instr (.regular .W64 .W64 (.mov (.reg (.low .rax .W64)) (.mem (absAt 0x1000))) false), size := 1 }

/-- A raw image (not a compiled one) whose code `[0x1000, 0x2000)` holds
`pushRax` at `0x1000`, `loadGuard` at `0x1001` and `loadCode` at `0x1002`,
with guard `[0x10000, 0x11000)` and an empty stack at `0x11000`. -/
def permImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [pushRax, loadGuard, loadCode], fun _ => none⟩
  extArity := fun _ => none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem perm_at0 : permImage.exe.directivesAtAddress (Int64.ofNat 0x1000) = [pushRax] := by
  simp [permImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, pushRax, loadGuard,
    loadCode]

theorem perm_at1 : permImage.exe.directivesAtAddress (Int64.ofNat 0x1001) = [loadGuard] := by
  simp [permImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, pushRax, loadGuard,
    loadCode]

theorem perm_at2 : permImage.exe.directivesAtAddress (Int64.ofNat 0x1002) = [loadCode] := by
  simp [permImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, pushRax, loadGuard,
    loadCode]

theorem perm_labels (l : Label) : permImage.addr l = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [permImage, Kraken.Executable.withAddresses, pushRax, loadGuard, loadCode, Kraken.Directive.isLabel]

theorem byte_empty (a : Nat) : byte (∅ : DataMem) a = none := by unfold byte; split <;> simp

/-- The loader assumption holds of `permImage` with nothing mapped. -/
theorem perm_loaded (s : MachineState) (hm : s.data.dmem = ∅) : Loaded permImage s := by
  have hb : ∀ a, byte s.data.dmem a = none := fun a => by rw [hm]; exact byte_empty a
  exact ⟨fun _ _ a _ _ => hb a, by decide, by decide, fun a _ _ => hb a, fun a h1 h2 => by simp [permImage] at h1 h2; omega,
    by decide, hb _, by decide, by decide,
    Boundary.of_none (fun _ => rfl) (fun _ h => h) (perm_labels _),
    by simp [permImage, pushRax, loadGuard, loadCode],
    noLabels_resolve (by simp [permImage, pushRax, loadGuard, loadCode, Directive.usedLabels, Instr.usedLabels, Operation.usedLabels,
      Operand.usedLabels, RegOrMem.usedLabels, RelRegOrMem.usedLabels, AddrExpr.usedLabels, ConstExpr.usedLabels, absAt]),
    ⟨by decide, by decide, fun a _ => hb a⟩,
    (fun _ h => by cases h), ⟨rfl, rfl⟩⟩

/-- Kraken's access check of `n` bytes at `a`, when they do not wrap: the
single span `[a, a + n)`. -/
theorem require_access_eq {acc : Std.Rco Kraken.AddressBound → (Unit → Effects) → Effects}
    (a : BitVec 64) (n : UInt64) (ok : Unit → Effects) (hA : a.toNat + n.toNat ≤ 2 ^ 64) :
    Kraken.require_access acc a n ok =
      acc ⟨a.toFin.castSucc, ⟨a.toNat + n.toNat, by simp only [UInt64.size]; omega⟩⟩ ok := by
  unfold Kraken.require_access
  rw [dite_eq_left (by simpa [UInt64.size] using hA)]; rfl

/-- **In a loaded image the code is neither readable nor writable.** Every
nonempty span starting in the code `[codeLo, codeHi)` is refused, for reads
and writes alike: the loader leaves the code unmapped (`Loaded.code`), and
permission is the mapping's. -/
theorem loaded_code_refused (I : Image) (s : MachineState) (hL : Loaded I s) (span : Std.Rco Kraken.AddressBound)
    {r : Nat × Nat} (hr : r ∈ I.code) (h1 : r.1 ≤ span.lower.val) (h2 : span.lower.val < r.2)
    (h3 : span.lower.val < span.upper.val) :
    ¬ (I.perms s.data.dmem).read span ∧ ¬ (I.perms s.data.dmem).write span := by
  have : ¬ SpanMapped s.data.dmem span := fun h => by
    have := h _ (Nat.le_refl _) h3
    rw [hL.code r hr _ h1 h2] at this; cases this
  exact ⟨this, fun h => this h.1⟩

/-- **A stack access into the guard still faults as exhaustion.** `push
rax` with `rsp` at `stackLo`, in the loaded `permImage`: the write of
`[0x10FF8, 0x11000)`, all in the guard, is refused (`noWrite`), its first
unmapped byte is in the guard and `push` is a stack access, so the machine
steps to `fault`. With every write granted, Kraken would go on to its
unmapped-store fault, which is no guard fault. -/
theorem pushGuard_faults (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (hm : s.data.dmem = ∅)
    (hsp : s.data.regs.rsp = UInt64.ofNat 0x11000) (ctl : List Ctl) :
    X64.Step permImage (.run s ctl) none .fault := by
  have hr : (s.data.regs.get64 .rsp - Width.W64.bytesv) = BitVec.ofNat 64 0x10FF8 := by
    show s.data.regs.rsp.toBitVec - _ = _; rw [hsp]; decide
  have ho : Out (permImage.perms s.data.dmem) (Executable.step permImage.exe s .done)
      (.fault (.noWrite ⟨⟨0x10FF8, by decide⟩, ⟨0x11000, by decide⟩⟩)) := by
    unfold Executable.step
    rw [hpc, perm_at0]
    simp only [Directives.interp, pushRax, Directive.interp, Instr.interp]
    refine .execOk (by simp only [Image.perms, Image.canExec, permImage]; decide) ?_
    simp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.store, MachineData.linear, hr]
    rw [require_access_eq _ _ _ (by decide)]
    refine .writeBad fun h => ?_
    have := h.1 0x10FF8 (Nat.le_refl _) (by show 0x10FF8 < 0x10FF8 + 8; decide)
    rw [hm, byte_empty] at this; cases this
  refine .guard (fun h => ?_) ⟨⟨pushRax, ?_, ⟨_, rfl⟩, by decide⟩, ?_, ?_, ?_⟩ ho ?_ ?_
  · rcases h with h | ⟨_, _, h, _⟩
    · rw [perm_labels] at h; cases h
    · cases h
  · rw [hpc, perm_at0]; simp
  · intro d hd _ _; rw [hpc, perm_at0, List.mem_singleton] at hd; subst hd; decide
  · intro d hd hni; rw [hpc, perm_at0, List.mem_singleton] at hd; subst hd; exact absurd rfl (hni _)
  · intro d hd; rw [hpc, perm_at0, List.mem_singleton] at hd; subst hd; rw [hpc]; decide
  · exact ⟨⟨0x10FF8, Nat.le_refl _, by decide, by rw [hm]; exact byte_empty _, fun b h1 h2 => by simp at h1; omega,
      by decide, by decide⟩, Image.spanWritable_of_nil rfl _⟩
  · intro d hd i hi
    rw [hpc, perm_at0, List.mem_singleton] at hd; subst hd
    cases hi
    exact .inl (StackInstr.at (by simp [StackInstr, StackOp, Operation.memOperands, Operation.ImplicitStack,
        Operand.addrs, RegOrMem.addrs]) _ _)

/-- **A read of the guard by a non-stack instruction is refused and
stuck.** `mov rax, [0x10800]` in the loaded `permImage` (nothing mapped):
every outcome of the step is the refused read (`noRead`) of the span
`[0x10800, 0x10808)`, never a successor state, and although that is a
guard fault (its first unmapped byte is in the guard), the load is not a
stack access, so the machine's only step records the fault in `failHw`,
not the permitted `fault`. With every read granted, the
step would go on to Kraken's own unmapped-load fault instead. -/
theorem guardRead_denied (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1001) (hm : s.data.dmem = ∅) (ctl : List Ctl) :
    (∀ o, Out (permImage.perms s.data.dmem) (Executable.step permImage.exe s .done) o →
      ∃ span : Std.Rco Kraken.AddressBound, o = .fault (.noRead span) ∧ span.lower.val = 0x10800 ∧
        GuardFault permImage s.data.dmem (.noRead span)) ∧
      ∀ e t, X64.Step permImage (.run s ctl) e t → e = none ∧ ∃ f, t = .failHw s f := by
  have hout : ∀ o, Out (permImage.perms s.data.dmem) (Executable.step permImage.exe s .done) o →
      ∃ span : Std.Rco Kraken.AddressBound, o = .fault (.noRead span) ∧ span.lower.val = 0x10800 ∧
        span.upper.val = 0x10800 + 8 := by
    intro o h
    unfold Executable.step at h
    rw [hpc, perm_at1] at h
    simp only [Directives.interp, loadGuard, Directive.interp, Instr.interp] at h
    cases h with
    | execBad hp => exact absurd (by simp only [Image.perms, Image.canExec, permImage]; decide) hp
    | execOk _ h =>
      simp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.load, MachineData.linear, AddrExpr.interp, absAt] at h
      rw [require_access_eq] at h
      rotate_left
      · decide
      cases h with
      | readOk hp _ =>
        -- A granted read would continue to Kraken's load; the mapping refuses it.
        have := hp 0x10800 (by decide) (by decide)
        rw [hm, byte_empty] at this; cases this
      | readBad _ => exact ⟨_, rfl, by decide, by decide⟩
  refine ⟨fun o h => ?_, fun e t h => ?_⟩
  · obtain ⟨span, ho, hl, hu⟩ := hout o h
    exact ⟨span, ho, hl, ⟨0x10800, by omega, by omega, by rw [hm]; exact byte_empty _, fun b h1 h2 => by omega, by decide, by decide⟩⟩
  cases h with
  | exec _ _ ho => obtain ⟨_, he, _⟩ := hout _ ho; cases he
  | guard _ _ ho _ hst =>
    obtain ⟨_, he, _⟩ := hout _ ho; cases he
    have := hst loadGuard (by rw [hpc, perm_at1]; simp) _ rfl
    simp [StackInstrAt, StackOp, Operation.memOperands, Operation.ImplicitStack, RegOrMem.addrs,
        Operand.addrs, OnStack, absAt, ImplicitStackFault] at this
  | hwFault => exact ⟨rfl, _, rfl⟩
  | unimpl _ _ ho => obtain ⟨_, he, _⟩ := hout _ ho; cases he
  | extCall h => simp [permImage] at h
  | retOut h => rw [perm_labels] at h; cases h

/-- **A read of the code is refused.** `mov rax, [0x1000]`, a load of the
first bytes of the code, in the loaded `permImage`: every outcome of the
step is the refused read (`noRead`) of the span `[0x1000, 0x1008)`, never
a successor state, and it is no guard fault, so the machine's only step
records it in `failHw`. -/
theorem codeRead_denied (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1002) (hm : s.data.dmem = ∅) (ctl : List Ctl) :
    (∀ o, Out (permImage.perms s.data.dmem) (Executable.step permImage.exe s .done) o →
      ∃ span : Std.Rco Kraken.AddressBound, o = .fault (.noRead span) ∧ span.lower.val = 0x1000 ∧
        ¬ GuardFault permImage s.data.dmem (.noRead span)) ∧
      ∀ e t, X64.Step permImage (.run s ctl) e t → e = none ∧ ∃ f, t = .failHw s f := by
  have hout : ∀ o, Out (permImage.perms s.data.dmem) (Executable.step permImage.exe s .done) o →
      ∃ span : Std.Rco Kraken.AddressBound, o = .fault (.noRead span) ∧ span.lower.val = 0x1000 ∧
        span.upper.val = 0x1000 + 8 := by
    intro o h
    unfold Executable.step at h
    rw [hpc, perm_at2] at h
    simp only [Directives.interp, loadCode, Directive.interp, Instr.interp] at h
    cases h with
    | execBad hp => exact absurd (by simp only [Image.perms, Image.canExec, permImage]; decide) hp
    | execOk _ h =>
      simp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.load, MachineData.linear, AddrExpr.interp, absAt] at h
      rw [require_access_eq] at h
      rotate_left
      · decide
      cases h with
      | readOk hp _ =>
        -- A granted read would continue to Kraken's load; the mapping refuses it.
        have := hp 0x1000 (by decide) (by decide)
        rw [hm, byte_empty] at this; cases this
      | readBad _ => exact ⟨_, rfl, by decide, by decide⟩
  refine ⟨fun o h => ?_, fun e t h => ?_⟩
  · obtain ⟨span, ho, hl, hu⟩ := hout o h
    exact ⟨span, ho, hl, fun ⟨_, h1, _, _, _, hg, _⟩ => by simp only [permImage] at hg; omega⟩
  cases h with
  | exec _ _ ho => obtain ⟨_, he, _⟩ := hout _ ho; cases he
  | guard _ _ ho _ hst =>
    obtain ⟨_, he, _⟩ := hout _ ho; cases he
    have := hst loadCode (by rw [hpc, perm_at2]; simp) _ rfl
    simp [StackInstrAt, StackOp, Operation.memOperands, Operation.ImplicitStack, RegOrMem.addrs,
        Operand.addrs, OnStack, absAt, ImplicitStackFault] at this
  | hwFault => exact ⟨rfl, _, rfl⟩
  | unimpl _ _ ho => obtain ⟨_, he, _⟩ := hout _ ho; cases he
  | extCall h => simp [permImage] at h
  | retOut h => rw [perm_labels] at h; cases h


/-! ### Stack accesses through any operation (fifteenth review) -/

namespace Stk15

/-- `movzx rax, byte [rsp - 8]`. -/
def movzxRsp : Kraken.Sized Directive :=
  { directive := .instr (.regular .W64 .W64 (.movzx (w' := .W8) (.reg (.low .rax .W64)) (.mem (atD .rsp (-8)))) false),
    size := 1 }

/-- `add [rsp - 8], rax`, a read and a write of the stack slot. -/
def addRsp : Kraken.Sized Directive :=
  { directive := .instr (.regular .W64 .W64 (.add (.mem (atD .rsp (-8))) (.regOrMem (.reg (.low .rax .W64)))) false),
    size := 1 }

/-- `movzx rax, byte [rbx]`. -/
def movzxRbx : Kraken.Sized Directive :=
  { directive := .instr (.regular .W64 .W64 (.movzx (w' := .W8) (.reg (.low .rax .W64)) (.mem (at0 .rbx))) false),
    size := 1 }

/-- As `permImage`, with `movzxRsp` at `0x1000`, `addRsp` at `0x1001` and
`movzxRbx` at `0x1002`. -/
def stkImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [movzxRsp, addRsp, movzxRbx], fun _ => none⟩
  extArity := fun _ => none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem stk_at0 : stkImage.exe.directivesAtAddress (Int64.ofNat 0x1000) = [movzxRsp] := by
  simp [stkImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, movzxRsp, addRsp,
    movzxRbx]

theorem stk_at1 : stkImage.exe.directivesAtAddress (Int64.ofNat 0x1001) = [addRsp] := by
  simp [stkImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, movzxRsp, addRsp,
    movzxRbx]

theorem stk_at2 : stkImage.exe.directivesAtAddress (Int64.ofNat 0x1002) = [movzxRbx] := by
  simp [stkImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, movzxRsp, addRsp,
    movzxRbx]

theorem stk_labels (l : Label) : stkImage.addr l = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [stkImage, Kraken.Executable.withAddresses, movzxRsp, addRsp, movzxRbx, Kraken.Directive.isLabel]

/-- **A `movzx` load from the guard through `rsp` faults as exhaustion.**
`movzx rax, byte [rsp - 8]` with `rsp` at `stackLo`, nothing mapped: the
read of `[0x10FF8, 0x10FF9)`, in the guard, is refused, and the load is a
stack access (its memory operand is on the stack), so the machine steps to
`fault`. Until the fifteenth review `StackOp` counted only `mov`, `cmp`
and `test` among the operations with a memory operand, so this step was
stuck. -/
theorem movzxGuard_faults (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (hm : s.data.dmem = ∅)
    (hsp : s.data.regs.rsp = UInt64.ofNat 0x11000) (ctl : List Ctl) :
    X64.Step stkImage (.run s ctl) none .fault := by
  have ho : Out (stkImage.perms s.data.dmem) (Executable.step stkImage.exe s .done)
      (.fault (.noRead ⟨⟨0x10FF8, by decide⟩, ⟨0x10FF9, by decide⟩⟩)) := by
    unfold Executable.step
    rw [hpc, stk_at0]
    simp only [Directives.interp, movzxRsp, Directive.interp, Instr.interp]
    refine .execOk (by simp only [Image.perms, Image.canExec, stkImage]; decide) ?_
    have hr : s.data.regs.get64 .rsp = BitVec.ofNat 64 0x11000 := by
      show s.data.regs.rsp.toBitVec = _; rw [hsp]; rfl
    simp only [Operation.interp, RegOrMem.interp, MachineData.load, MachineData.linear, AddrExpr.interp, atD, hr]
    rw [require_access_eq _ _ _ (by decide)]
    refine .readBad fun h => ?_
    have := h 0x10FF8 (Nat.le_refl _) (by decide)
    rw [hm, byte_empty] at this; cases this
  refine .guard (fun h => ?_) ⟨⟨movzxRsp, ?_, ⟨_, rfl⟩, by decide⟩, ?_, ?_, ?_⟩ ho ?_ ?_
  · rcases h with h | ⟨_, _, h, _⟩
    · rw [stk_labels] at h; cases h
    · cases h
  · rw [hpc, stk_at0]; simp
  · intro d hd _ _; rw [hpc, stk_at0, List.mem_singleton] at hd; subst hd; decide
  · intro d hd hni; rw [hpc, stk_at0, List.mem_singleton] at hd; subst hd; exact absurd rfl (hni _)
  · intro d hd; rw [hpc, stk_at0, List.mem_singleton] at hd; subst hd; rw [hpc]; decide
  · exact ⟨0x10FF8, Nat.le_refl _, by decide, by rw [hm]; exact byte_empty _, fun b h1 h2 => by simp at h1; omega,
      by decide, by decide⟩
  · intro d hd i hi
    rw [hpc, stk_at0, List.mem_singleton] at hd; subst hd
    cases hi
    exact .inl (StackInstr.at (by simp [StackInstr, StackOp, Operation.memOperands, RegOrMem.addrs, OnStack, atD]) _ _)

/-- **Arithmetic on a stack slot in the guard faults as exhaustion.**
`add [rsp - 8], rax`, which reads and writes `[rsp - 8]`, with `rsp` at
`stackLo`, nothing mapped: the read of `[0x10FF8, 0x11000)`, in the guard,
is refused, and the instruction is a stack access (its memory operand is on
the stack), so the machine steps to `fault`. -/
theorem addGuard_faults (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1001) (hm : s.data.dmem = ∅)
    (hsp : s.data.regs.rsp = UInt64.ofNat 0x11000) (ctl : List Ctl) :
    X64.Step stkImage (.run s ctl) none .fault := by
  have ho : Out (stkImage.perms s.data.dmem) (Executable.step stkImage.exe s .done)
      (.fault (.noRead ⟨⟨0x10FF8, by decide⟩, ⟨0x11000, by decide⟩⟩)) := by
    unfold Executable.step
    rw [hpc, stk_at1]
    simp only [Directives.interp, addRsp, Directive.interp, Instr.interp]
    refine .execOk (by simp only [Image.perms, Image.canExec, stkImage]; decide) ?_
    have hr : s.data.regs.get64 .rsp = BitVec.ofNat 64 0x11000 := by
      show s.data.regs.rsp.toBitVec = _; rw [hsp]; rfl
    simp only [Operation.interp, Operand.interp, RegOrMem.interp, MachineData.load, MachineData.linear, AddrExpr.interp, atD, hr]
    rw [require_access_eq _ _ _ (by decide)]
    refine .readBad fun h => ?_
    have := h 0x10FF8 (Nat.le_refl _) (by decide)
    rw [hm, byte_empty] at this; cases this
  refine .guard (fun h => ?_) ⟨⟨addRsp, ?_, ⟨_, rfl⟩, by decide⟩, ?_, ?_, ?_⟩ ho ?_ ?_
  · rcases h with h | ⟨_, _, h, _⟩
    · rw [stk_labels] at h; cases h
    · cases h
  · rw [hpc, stk_at1]; simp
  · intro d hd _ _; rw [hpc, stk_at1, List.mem_singleton] at hd; subst hd; decide
  · intro d hd hni; rw [hpc, stk_at1, List.mem_singleton] at hd; subst hd; exact absurd rfl (hni _)
  · intro d hd; rw [hpc, stk_at1, List.mem_singleton] at hd; subst hd; rw [hpc]; decide
  · exact ⟨0x10FF8, Nat.le_refl _, by decide, by rw [hm]; exact byte_empty _, fun b h1 h2 => by simp at h1; omega,
      by decide, by decide⟩
  · intro d hd i hi
    rw [hpc, stk_at1, List.mem_singleton] at hd; subst hd
    cases hi
    exact .inl (StackInstr.at (by simp [StackInstr, StackOp, Operation.memOperands, RegOrMem.addrs, Operand.addrs,
        OnStack, atD]) _ _)

/-- **A `movzx` load from the guard through another register is stuck.**
`movzx rax, byte [rbx]` with `rbx` in the guard, nothing mapped: every
outcome is the refused read of `[0x10800, 0x10801)`, a guard fault, but the
memory operand is not on the stack, so the machine's only step records the
fault in `failHw`, as for
`mov` (`guardRead_denied`). -/
theorem movzxRbx_stuck (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1002) (hm : s.data.dmem = ∅)
    (hbx : s.data.regs.rbx = UInt64.ofNat 0x10800) (ctl : List Ctl) :
    (∀ o, Out (stkImage.perms s.data.dmem) (Executable.step stkImage.exe s .done) o →
      ∃ span : Std.Rco Kraken.AddressBound, o = .fault (.noRead span) ∧ span.lower.val = 0x10800 ∧
        GuardFault stkImage s.data.dmem (.noRead span)) ∧
      ∀ e t, X64.Step stkImage (.run s ctl) e t → e = none ∧ ∃ f, t = .failHw s f := by
  have hout : ∀ o, Out (stkImage.perms s.data.dmem) (Executable.step stkImage.exe s .done) o →
      ∃ span : Std.Rco Kraken.AddressBound, o = .fault (.noRead span) ∧ span.lower.val = 0x10800 ∧
        span.upper.val = 0x10800 + 1 := by
    intro o h
    unfold Executable.step at h
    rw [hpc, stk_at2] at h
    simp only [Directives.interp, movzxRbx, Directive.interp, Instr.interp] at h
    have hr : s.data.regs.get64 .rbx = BitVec.ofNat 64 0x10800 := by
      show s.data.regs.rbx.toBitVec = _; rw [hbx]; rfl
    cases h with
    | execBad hp => exact absurd (by simp only [Image.perms, Image.canExec, stkImage]; decide) hp
    | execOk _ h =>
      simp only [Operation.interp, RegOrMem.interp, MachineData.load, MachineData.linear, AddrExpr.interp, at0, hr] at h
      rw [require_access_eq] at h
      rotate_left
      · decide
      cases h with
      | readOk hp _ =>
        have := hp 0x10800 (by decide) (by decide)
        rw [hm, byte_empty] at this; cases this
      | readBad _ => exact ⟨_, rfl, by decide, by decide⟩
  refine ⟨fun o h => ?_, fun e t h => ?_⟩
  · obtain ⟨span, ho, hl, hu⟩ := hout o h
    exact ⟨span, ho, hl, ⟨0x10800, by omega, by omega, by rw [hm]; exact byte_empty _, fun b h1 h2 => by omega,
      by decide, by decide⟩⟩
  cases h with
  | exec _ _ ho => obtain ⟨_, he, _⟩ := hout _ ho; cases he
  | guard _ _ ho _ hst =>
    obtain ⟨_, he, _⟩ := hout _ ho; cases he
    have := hst movzxRbx (by rw [hpc, stk_at2]; simp) _ rfl
    simp [StackInstrAt, StackOp, Operation.memOperands, Operation.ImplicitStack, RegOrMem.addrs, OnStack, at0,
      ImplicitStackFault] at this
  | hwFault => exact ⟨rfl, _, rfl⟩
  | unimpl _ _ ho => obtain ⟨_, he, _⟩ := hout _ ho; cases he
  | extCall h => simp [stkImage] at h
  | retOut h => rw [stk_labels] at h; cases h

end Stk15

/-! ### Indexed stack operands (seventeenth review, item 1) -/

namespace Stk17

/-- `[rsp + rcx*8 - 8]`. -/
def idxAt : AddrExpr := { base := some (.reg .rsp), idx := some ⟨.rcx, .W64⟩, disp := .int64 (-8) }

/-- `movzx rax, byte [rsp + rcx*8 - 8]`. -/
def movzxIdx : Kraken.Sized Directive :=
  { directive := .instr (.regular .W64 .W64 (.movzx (w' := .W8) (.reg (.low .rax .W64)) (.mem idxAt)) false), size := 1 }

/-- As `stkImage`, with `movzxIdx` at `0x1000`. -/
def idxImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [movzxIdx], fun _ => none⟩
  extArity := fun _ => none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem idx_at0 : idxImage.exe.directivesAtAddress (Int64.ofNat 0x1000) = [movzxIdx] := by
  simp [idxImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, movzxIdx]

theorem idx_labels (l : Label) : idxImage.addr l = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [idxImage, Kraken.Executable.withAddresses, movzxIdx, Kraken.Directive.isLabel]

theorem idx_plain (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) :
    ¬ Intercepted idxImage s.pc ∧ Fetch idxImage s.pc := by
  refine ⟨fun h => ?_, ⟨⟨movzxIdx, ?_, ⟨_, rfl⟩, by decide⟩, ?_, ?_, ?_⟩⟩
  · rcases h with h | ⟨_, _, h, _⟩
    · rw [idx_labels] at h; cases h
    · cases h
  · rw [hpc, idx_at0]; simp
  · intro d hd _ _; rw [hpc, idx_at0, List.mem_singleton] at hd; subst hd; decide
  · intro d hd hni; rw [hpc, idx_at0, List.mem_singleton] at hd; subst hd; exact absurd rfl (hni _)
  · intro d hd; rw [hpc, idx_at0, List.mem_singleton] at hd; subst hd; rw [hpc]; decide

/-- **An indexed load from the guard through `rsp` faults as exhaustion
when the index contributes nothing.** `movzx rax, byte [rsp + rcx*8 - 8]`
with `rsp` at `stackLo` and `rcx = 0`, nothing mapped: Kraken's address is
`rsp - 8 = 0x10FF8`, the byte `movzx rax, byte [rsp - 8]` reads
(`movzxGuard_faults`), in the guard; the read is refused, and the operand,
based on `rsp`, addresses the stack slot `rsp - 8` (`StackAddr`), so the
machine steps to `fault`, its only step. Until the seventeenth review
`OnStack` refused every indexed operand, so this step was stuck. -/
theorem movzxIdxGuard_faults (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (hm : s.data.dmem = ∅)
    (hsp : s.data.regs.rsp = UInt64.ofNat 0x11000) (hcx : s.data.regs.rcx = UInt64.ofNat 0) (ctl : List Ctl) :
    X64.Step idxImage (.run s ctl) none .fault ∧
      ∀ e t, X64.Step idxImage (.run s ctl) e t → e = none ∧ t = .fault := by
  have hr : s.data.regs.get64 .rsp = BitVec.ofNat 64 0x11000 := by
    show s.data.regs.rsp.toBitVec = _; rw [hsp]; rfl
  have hc : s.data.regs.get64 .rcx = BitVec.ofNat 64 0 := by
    show s.data.regs.rcx.toBitVec = _; rw [hcx]; rfl
  have hout : ∀ o, Out (idxImage.perms s.data.dmem) (Executable.step idxImage.exe s .done) o ↔
      o = .fault (.noRead ⟨⟨0x10FF8, by decide⟩, ⟨0x10FF9, by decide⟩⟩) := by
    intro o
    unfold Executable.step
    rw [hpc, idx_at0]
    simp only [Directives.interp, movzxIdx, Directive.interp, Instr.interp, Operation.interp, RegOrMem.interp,
      MachineData.load, MachineData.linear, AddrExpr.interp, idxAt, hr, hc]
    rw [require_access_eq _ _ _ (by decide)]
    have hbad : ¬ (idxImage.perms s.data.dmem).read ⟨⟨0x10FF8, by decide⟩, ⟨0x10FF9, by decide⟩⟩ := fun h => by
      have := h 0x10FF8 (Nat.le_refl _) (by decide)
      rw [hm, byte_empty] at this; cases this
    have hex : (idxImage.perms s.data.dmem).exec ⟨Int64.ofNat 0x1000, Int64.ofNat 0x1000 + Int64.ofNat 1⟩ := by
      simp only [Image.perms, Image.canExec, idxImage]; decide
    constructor
    · intro h
      cases h with
      | execBad hp => exact absurd hex hp
      | execOk _ h =>
        cases h with
        | readOk hp _ => exact absurd hp hbad
        | readBad _ => rfl
    · rintro rfl
      exact .execOk hex (.readBad hbad)
  have hg : GuardFault idxImage s.data.dmem (.noRead ⟨⟨0x10FF8, by decide⟩, ⟨0x10FF9, by decide⟩⟩) :=
    ⟨0x10FF8, Nat.le_refl _, by decide, by rw [hm]; exact byte_empty _, fun b h1 h2 => by simp at h1; omega,
      by decide, by decide⟩
  have hst : ∀ f, StackFaultAt idxImage s.pc s.data.regs f := by
    intro f d hd i hi
    rw [hpc, idx_at0, List.mem_singleton] at hd; subst hd
    cases hi
    refine .inl ⟨by simp [StackOp, Operation.memOperands, RegOrMem.addrs, OnStack, idxAt], fun a ha => ?_⟩
    simp only [Operation.memOperands, RegOrMem.addrs, Option.getD, List.nil_append, List.mem_singleton] at ha
    subst ha
    simp only [StackAddr, Operation.wordOffset, Operation.offsetReg, opAddrOff_zero, opAddr, AddrExpr.interp, idxAt, Operation.accessRegs, Reg64s.get64, hsp, hcx,
      ConstExpr.interp!]
    decide
  obtain ⟨hni, hf⟩ := idx_plain s hpc
  refine ⟨.guard hni hf ((hout _).2 rfl) hg (hst _), fun e t h => ?_⟩
  cases h with
  | exec _ _ ho => cases (hout _).1 ho
  | guard => exact ⟨rfl, rfl⟩
  | hwFault _ _ ho hn => cases (hout _).1 ho; exact absurd ⟨hg, hst _⟩ hn
  | unimpl _ _ ho => cases (hout _).1 ho
  | extCall h => simp [idxImage] at h
  | retOut h => rw [idx_labels] at h; cases h

/-- **An index that moves the address makes the access no stack access.**
The same load with `rsp = 0x11008` and `rcx = 2 ^ 64 - 1` (that is, `-1`),
nothing mapped: Kraken's address is `rsp - 8 - 8 = 0x10FF8`, in the guard,
and the refused read there is a guard fault, but the stack slot the
operand names, `rsp - 8 = 0x11000`, is another byte (`StackAddr` fails),
so the only step records the fault in `failHw`, not the permitted
`fault`. -/
theorem movzxIdxMoved_fails (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (hm : s.data.dmem = ∅)
    (hsp : s.data.regs.rsp = UInt64.ofNat 0x11008) (hcx : s.data.regs.rcx = UInt64.ofNat (2 ^ 64 - 1))
    (ctl : List Ctl) :
    GuardFault idxImage s.data.dmem (.noRead ⟨⟨0x10FF8, by decide⟩, ⟨0x10FF9, by decide⟩⟩) ∧
      X64.Step idxImage (.run s ctl) none (.failHw s (.noRead ⟨⟨0x10FF8, by decide⟩, ⟨0x10FF9, by decide⟩⟩)) ∧
      ¬ X64.Step idxImage (.run s ctl) none .fault := by
  have hg : GuardFault idxImage s.data.dmem (.noRead ⟨⟨0x10FF8, by decide⟩, ⟨0x10FF9, by decide⟩⟩) :=
    ⟨0x10FF8, Nat.le_refl _, by decide, by rw [hm]; exact byte_empty _, fun b h1 h2 => by simp at h1; omega,
      by decide, by decide⟩
  have hns : ∀ f, ¬ StackFaultAt idxImage s.pc s.data.regs f := by
    intro f h
    rcases h movzxIdx (by rw [hpc, idx_at0]; simp) _ rfl with ⟨_, h⟩ | h
    · have := h idxAt (by simp [Operation.memOperands, RegOrMem.addrs])
      simp only [StackAddr, Operation.wordOffset, Operation.offsetReg, opAddrOff_zero, opAddr, AddrExpr.interp, idxAt, Operation.accessRegs, Reg64s.get64, hsp, hcx,
      ConstExpr.interp!] at this
      exact absurd this (by decide)
    · exact h
  obtain ⟨hni, hf⟩ := idx_plain s hpc
  have ho : Out (idxImage.perms s.data.dmem) (Executable.step idxImage.exe s .done)
      (.fault (.noRead ⟨⟨0x10FF8, by decide⟩, ⟨0x10FF9, by decide⟩⟩)) := by
    unfold Executable.step
    rw [hpc, idx_at0]
    simp only [Directives.interp, movzxIdx, Directive.interp, Instr.interp]
    refine .execOk (by simp only [Image.perms, Image.canExec, idxImage]; decide) ?_
    have hr : s.data.regs.get64 .rsp = BitVec.ofNat 64 0x11008 := by
      show s.data.regs.rsp.toBitVec = _; rw [hsp]; rfl
    have hc : s.data.regs.get64 .rcx = BitVec.ofNat 64 (2 ^ 64 - 1) := by
      show s.data.regs.rcx.toBitVec = _; rw [hcx]; rfl
    simp only [Operation.interp, RegOrMem.interp, MachineData.load, MachineData.linear, AddrExpr.interp, idxAt, hr, hc]
    rw [require_access_eq _ _ _ (by decide)]
    refine .readBad fun h => ?_
    have := h 0x10FF8 (Nat.le_refl _) (by decide)
    rw [hm, byte_empty] at this; cases this
  refine ⟨hg, .hwFault hni hf ho fun ⟨_, h⟩ => hns _ h, fun h => ?_⟩
  cases h with
  | guard _ _ _ _ h => exact hns _ h

end Stk17

/-! ### Failures recorded apart from exhaustion (seventeenth review, item 2) -/

namespace Fail17

open VerifiedCC.Sem (Behaves Star)

/-- **A failed state is stuck, and is no permitted fault.** `failHw` and
`unsupported` have no step and are neither final, undefined behaviour, a
fault of `lts` (stack exhaustion) nor an environment contract violation. -/
theorem failed_stuck (I : Image) {t : XState} (h : t.Failed) : (X64.lts I).Stuck t ∧ ¬ (X64.lts I).fault t := by
  cases t with
  | failHw s f =>
    exact ⟨⟨id, id, id, id, id, fun _ _ h => by cases (show X64.Step I _ _ _ from h)⟩, id⟩
  | unsupported s m =>
    exact ⟨⟨id, id, id, id, id, fun _ _ h => by cases (show X64.Step I _ _ _ from h)⟩, id⟩
  | _ => exact h.elim

/-- `div rcx`. -/
def divRcx : Kraken.Sized Directive :=
  { directive := .instr (.regular .W64 .W64 (.div (.reg (.low .rcx .W64))) false), size := 1 }

/-- As `stkImage`, with `divRcx` at `0x1000`. -/
def divImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [divRcx], fun _ => none⟩
  extArity := fun _ => none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem div_at0 : divImage.exe.directivesAtAddress (Int64.ofNat 0x1000) = [divRcx] := by
  simp [divImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, divRcx]

theorem div_labels (l : Label) : divImage.addr l = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [divImage, Kraken.Executable.withAddresses, divRcx, Kraken.Directive.isLabel]

/-- **A divide error is recorded in `failHw`, not as exhaustion.** `div rcx`
with `rcx = 0`: Kraken's only outcome is the divide error, which is no
guard fault, so the machine's only step is the silent one to
`failHw s .divide`; that state is stuck and is not the permitted `fault`,
so the execution's behaviour is `stuck`, never `fault`. Until the
seventeenth review the machine had no step here, and nothing recorded why. -/
theorem divZero_failHw (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (hcx : s.data.regs.rcx = 0)
    (ctl : List Ctl) :
    X64.Step divImage (.run s ctl) none (.failHw s .divide) ∧
      (∀ e t, X64.Step divImage (.run s ctl) e t → e = none ∧ t = .failHw s .divide) ∧
      Behaves (X64.lts divImage) (.run s ctl) (.stuck []) ∧ ¬ Behaves (X64.lts divImage) (.run s ctl) (.fault []) := by
  have hout : ∀ o, Out (divImage.perms s.data.dmem) (Executable.step divImage.exe s .done) o ↔ o = .fault .divide := by
    intro o
    unfold Executable.step
    rw [hpc, div_at0]
    simp only [Directives.interp, divRcx, Directive.interp, Instr.interp]
    have hc : s.data.regs.get (.low .rcx .W64) = 0 := by
      have : s.data.regs.get64 .rcx = 0 := by show s.data.regs.rcx.toBitVec = _; rw [hcx]; rfl
      simp only [Reg64s.get, Reg.base, Reg.offset, this]; decide
    simp only [Operation.interp, RegOrMem.interp, hc]
    constructor
    · intro h
      cases h with
      | execBad hp => exact absurd (by simp only [Image.perms, Image.canExec, divImage]; decide) hp
      | execOk _ h => cases h; rfl
    · rintro rfl
      exact .execOk (by simp only [Image.perms, Image.canExec, divImage]; decide) .divide
  have hni : ¬ Intercepted divImage s.pc := fun h => by
    rcases h with h | ⟨_, _, h, _⟩
    · rw [div_labels] at h; cases h
    · cases h
  have hf : Fetch divImage s.pc := by
    refine ⟨⟨divRcx, ?_, ⟨_, rfl⟩, by decide⟩, ?_, ?_, ?_⟩
    · rw [hpc, div_at0]; simp
    · intro d hd _ _; rw [hpc, div_at0, List.mem_singleton] at hd; subst hd; decide
    · intro d hd hni; rw [hpc, div_at0, List.mem_singleton] at hd; subst hd; exact absurd rfl (hni _)
    · intro d hd; rw [hpc, div_at0, List.mem_singleton] at hd; subst hd; rw [hpc]; decide
  have hstep : X64.Step divImage (.run s ctl) none (.failHw s .divide) :=
    .hwFault hni hf ((hout _).2 rfl) fun ⟨h, _⟩ => h
  have honly : ∀ e t, X64.Step divImage (.run s ctl) e t → e = none ∧ t = .failHw s .divide := by
    intro e t h
    cases h with
    | exec _ _ ho => cases (hout _).1 ho
    | guard _ _ ho hg => cases (hout _).1 ho; exact hg.elim
    | hwFault _ _ ho => cases (hout _).1 ho; exact ⟨rfl, rfl⟩
    | unimpl _ _ ho => cases (hout _).1 ho
    | extCall h => simp [divImage] at h
    | retOut h => rw [div_labels] at h; cases h
  refine ⟨hstep, honly, ?_, fun hb => ?_⟩
  · exact .stuck (by simpa using Star.single (L := X64.lts divImage) hstep) (failed_stuck _ (t := .failHw s .divide) trivial).1
  · have hreach : ∀ {a tr t}, Star (X64.lts divImage) a tr t → a = .run s ctl →
        t = .run s ctl ∨ t = .failHw s .divide := by
      intro a tr t h
      induction h with
      | refl => exact .inl
      | step h₁ h₂ _ =>
        intro ha; subst ha
        obtain ⟨-, rfl⟩ := honly _ _ h₁
        cases h₂ with
        | refl => exact .inr rfl
        | step h _ => cases (show X64.Step divImage _ _ _ from h)
    cases hb with
    | fault hst hfa => rcases hreach hst rfl with rfl | rfl <;> exact hfa

/-- **An unimplemented instruction is recorded in `unsupported`.** At any
`pc` where the boundary does not intercept and the directives may be
fetched, an outcome Kraken reports as unimplemented is a silent step to
`unsupported s msg`, a failed state apart from `failHw`: stuck, and not the
permitted `fault`. (With the mapping's permissions and `Fetch`, no
instruction of the current Kraken reaches this outcome: Kraken reports it
only for data directives that execution reaches, which `Fetch` excludes
(every directive at `pc` other than the instruction is `Inert`; the
twenty-first review, `zData_no_step`),
and for AVX loads and stores of unmapped bytes, which the permission check
refuses first; the rule keeps the reason should a Kraken version add
others.) -/
theorem unimpl_unsupported (I : Image) (s : MachineState) (ctl : List Ctl) (msg : String)
    (hni : ¬ Intercepted I s.pc) (hf : Fetch I s.pc)
    (ho : Out (I.perms s.data.dmem) (Executable.step I.exe s .done) (.unimplemented msg)) :
    X64.Step I (.run s ctl) none (.unsupported s msg) ∧ (X64.lts I).Stuck (.unsupported s msg) ∧
      ¬ (X64.lts I).fault (.unsupported s msg) ∧ (∀ f, XState.unsupported s msg ≠ .failHw s f) :=
  ⟨.unimpl hni hf ho, (failed_stuck I (t := .unsupported s msg) trivial).1,
    (failed_stuck I (t := .unsupported s msg) trivial).2, fun _ h => by cases h⟩

end Fail17

/-! ### Stack accesses at the 32-bit address size, and undefined flags (sixteenth review) -/

namespace Stk16

/-- `movzx rax, byte [esp - 8]`: the address-size override truncates the
address to 32 bits. -/
def movzxEsp : Kraken.Sized Directive :=
  { directive := .instr (.regular .W32 .W64 (.movzx (w' := .W8) (.reg (.low .rax .W64)) (.mem (atD .rsp (-8)))) false),
    size := 1 }

/-- `shl rax, 1`, which leaves the adjust flag undefined. -/
def shlRax : Kraken.Sized Directive :=
  { directive := .instr (.regular .W64 .W64 (.shl (.reg (.low .rax .W64)) (.imm8 (.int64 1))) false), size := 1 }

/-- As `stkImage`, with `movzxEsp` at `0x1000` and `shlRax` at `0x1001`. -/
def espImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [movzxEsp, shlRax], fun _ => none⟩
  extArity := fun _ => none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem esp_at0 : espImage.exe.directivesAtAddress (Int64.ofNat 0x1000) = [movzxEsp] := by
  simp [espImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, movzxEsp, shlRax]

theorem esp_at1 : espImage.exe.directivesAtAddress (Int64.ofNat 0x1001) = [shlRax] := by
  simp [espImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, movzxEsp, shlRax]

theorem esp_labels (l : Label) : espImage.addr l = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [espImage, Kraken.Executable.withAddresses, movzxEsp, shlRax, Kraken.Directive.isLabel]

/-- `[B + off]` has no index to drop. -/
theorem atD_noIdx (B : Reg64) (off : Int64) : { atD B off with idx := none } = atD B off := rfl

/-- The address of `[esp - 8]` (or `[rsp - 8]`) at address size `aw`. -/
theorem opAddr_esp (aw : Width) (r : Reg64s) (p : Std.Rco Int64) :
    opAddr espImage aw (atD .rsp (-8)) r p =
      (BitVec.ofInt aw.bits ((@BitVec.toAddressSize ⟨aw⟩ r.rsp.toBitVec).signed + 0 + (-8 : Int64).toInt)).zeroExtend 64 :=
  rfl

/-- **A 32-bit stack access that keeps its address faults as exhaustion.**
`movzx rax, byte [esp - 8]` with `rsp` at `stackLo = 0x11000`, nothing
mapped: the truncated address is the full one, `0x10FF8`, in the guard;
the read is refused, and the instruction accesses the byte
`movzx rax, byte [rsp - 8]` would, a stack access (`StackInstrAt`), so the
machine steps to `fault`. Until the sixteenth review `StackInstr` refused
every explicit operand at the 32-bit address size, so this step was
stuck. -/
theorem movzxEspGuard_faults (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (hm : s.data.dmem = ∅)
    (hsp : s.data.regs.rsp = UInt64.ofNat 0x11000) (ctl : List Ctl) :
    X64.Step espImage (.run s ctl) none .fault := by
  have hr : s.data.regs.get64 .rsp = BitVec.ofNat 64 0x11000 := by
    show s.data.regs.rsp.toBitVec = _; rw [hsp]; rfl
  have ho : Out (espImage.perms s.data.dmem) (Executable.step espImage.exe s .done)
      (.fault (.noRead ⟨⟨0x10FF8, by decide⟩, ⟨0x10FF9, by decide⟩⟩)) := by
    unfold Executable.step
    rw [hpc, esp_at0]
    simp only [Directives.interp, movzxEsp, Directive.interp, Instr.interp]
    refine .execOk (by simp only [Image.perms, Image.canExec, espImage]; decide) ?_
    simp only [Operation.interp, RegOrMem.interp, MachineData.load, MachineData.linear, AddrExpr.interp, atD, hr]
    rw [require_access_eq _ _ _ (by decide)]
    refine .readBad fun h => ?_
    have := h 0x10FF8 (Nat.le_refl _) (by decide)
    rw [hm, byte_empty] at this; cases this
  refine .guard (fun h => ?_) ⟨⟨movzxEsp, ?_, ⟨_, rfl⟩, by decide⟩, ?_, ?_, ?_⟩ ho ?_ ?_
  · rcases h with h | ⟨_, _, h, _⟩
    · rw [esp_labels] at h; cases h
    · cases h
  · rw [hpc, esp_at0]; simp
  · intro d hd _ _; rw [hpc, esp_at0, List.mem_singleton] at hd; subst hd; decide
  · intro d hd hni; rw [hpc, esp_at0, List.mem_singleton] at hd; subst hd; exact absurd rfl (hni _)
  · intro d hd; rw [hpc, esp_at0, List.mem_singleton] at hd; subst hd; rw [hpc]; decide
  · exact ⟨0x10FF8, Nat.le_refl _, by decide, by rw [hm]; exact byte_empty _, fun b h1 h2 => by simp at h1; omega,
      by decide, by decide⟩
  · intro d hd i hi
    rw [hpc, esp_at0, List.mem_singleton] at hd; subst hd
    cases hi
    refine .inl ⟨by simp [StackOp, Operation.memOperands, RegOrMem.addrs, OnStack, atD], fun a ha => ?_⟩
    simp only [Operation.memOperands, RegOrMem.addrs, Option.getD, List.nil_append, List.mem_singleton] at ha
    subst ha
    simp only [StackAddr, Operation.wordOffset, Operation.offsetReg, opAddrOff_zero, atD_noIdx, Operation.accessRegs, opAddr_esp, hsp]
    decide

/-- **A 32-bit access whose truncation moves it is not a stack access.**
The same `movzx rax, byte [esp - 8]` with `rsp = 0x1_0001_1000`, nothing
mapped: Kraken truncates the address to `0x10FF8`, in the guard, and every
outcome is the refused read there, a guard fault; but the full
`rsp - 8 = 0x1_0001_0FF8` is another byte, so the read is not of the stack
(`StackAddr` fails) and the machine's only step records the fault in
`failHw`. -/
theorem movzxEspMoved_stuck (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (hm : s.data.dmem = ∅)
    (hsp : s.data.regs.rsp = UInt64.ofNat 0x100011000) (ctl : List Ctl) :
    (∀ o, Out (espImage.perms s.data.dmem) (Executable.step espImage.exe s .done) o →
      ∃ span : Std.Rco Kraken.AddressBound, o = .fault (.noRead span) ∧ span.lower.val = 0x10FF8 ∧
        GuardFault espImage s.data.dmem (.noRead span)) ∧
      ∀ e t, X64.Step espImage (.run s ctl) e t → e = none ∧ ∃ f, t = .failHw s f := by
  have hr : s.data.regs.get64 .rsp = BitVec.ofNat 64 0x100011000 := by
    show s.data.regs.rsp.toBitVec = _; rw [hsp]; rfl
  have hout : ∀ o, Out (espImage.perms s.data.dmem) (Executable.step espImage.exe s .done) o →
      ∃ span : Std.Rco Kraken.AddressBound, o = .fault (.noRead span) ∧ span.lower.val = 0x10FF8 ∧
        span.upper.val = 0x10FF8 + 1 := by
    intro o h
    unfold Executable.step at h
    rw [hpc, esp_at0] at h
    simp only [Directives.interp, movzxEsp, Directive.interp, Instr.interp] at h
    cases h with
    | execBad hp => exact absurd (by simp only [Image.perms, Image.canExec, espImage]; decide) hp
    | execOk _ h =>
      simp only [Operation.interp, RegOrMem.interp, MachineData.load, MachineData.linear, AddrExpr.interp, atD, hr] at h
      rw [require_access_eq] at h
      rotate_left
      · decide
      cases h with
      | readOk hp _ =>
        have := hp 0x10FF8 (by decide) (by decide)
        rw [hm, byte_empty] at this; cases this
      | readBad _ => exact ⟨_, rfl, by decide, by decide⟩
  refine ⟨fun o h => ?_, fun e t h => ?_⟩
  · obtain ⟨span, ho, hl, hu⟩ := hout o h
    exact ⟨span, ho, hl, ⟨0x10FF8, by omega, by omega, by rw [hm]; exact byte_empty _, fun b h1 h2 => by omega,
      by decide, by decide⟩⟩
  cases h with
  | exec _ _ ho => obtain ⟨_, he, _⟩ := hout _ ho; cases he
  | guard _ _ ho _ hst =>
    obtain ⟨_, he, _⟩ := hout _ ho; cases he
    exfalso
    rcases hst movzxEsp (by rw [hpc, esp_at0]; simp) _ rfl with ⟨_, hfull⟩ | himp
    · revert hfull
      simp only [Operation.memOperands, RegOrMem.addrs, Option.getD, List.nil_append, List.mem_singleton,
        forall_eq]
      simp only [StackAddr, Operation.wordOffset, Operation.offsetReg, opAddrOff_zero, atD_noIdx, Operation.accessRegs, opAddr_esp, hsp]
      decide
    · exact himp
  | hwFault => exact ⟨rfl, _, rfl⟩
  | unimpl _ _ ho => obtain ⟨_, he, _⟩ := hout _ ho; cases he
  | extCall h => simp [espImage] at h
  | retOut h => rw [esp_labels] at h; cases h

/-- `pop qword [esp]`. -/
def popEsp : Instr := .regular .W32 .W64 (.pop (.mem (at0 .rsp))) false

/-- **`pop` addresses its operand after moving `rsp`.** Kraken computes the
address of `pop [esp]` with `rsp` already incremented by eight
(`Operation.accessRegs`): with `rsp = 0xFFFF_FFF8` the incremented
`rsp = 2 ^ 32` truncates to `esp = 0`, so the destination is byte `0`,
not the full `2 ^ 32`, and the instruction is not a stack access, though
the address computed before the increment, `0xFFFF_FFF8`, survives
truncation. With `rsp = 0x11000` it is a stack access. -/
theorem popEsp_accessRegs (r : Reg64s) (p : Std.Rco Int64) :
    (r.rsp = UInt64.ofNat 0xFFFFFFF8 → ¬ StackInstrAt espImage r p popEsp) ∧
      (r.rsp = UInt64.ofNat 0x11000 → StackInstrAt espImage r p popEsp) := by
  constructor
  · intro hsp ⟨_, h⟩
    have := h (at0 .rsp) (by simp [Operation.memOperands, RegOrMem.addrs])
    simp only [StackAddr, Operation.wordOffset, Operation.offsetReg, opAddrOff_zero, opAddr, AddrExpr.interp, at0, Operation.accessRegs, Reg64s.get64, Reg64s.set64, hsp,
      ConstExpr.interp!] at this
    exact absurd this (by decide)
  · intro hsp
    refine ⟨by simp [StackOp, Operation.memOperands, Operation.ImplicitStack, RegOrMem.addrs, OnStack, at0],
      fun a ha => ?_⟩
    simp only [Operation.memOperands, RegOrMem.addrs, Option.getD, List.mem_singleton] at ha
    subst ha
    simp only [StackAddr, Operation.wordOffset, Operation.offsetReg, opAddrOff_zero, opAddr, AddrExpr.interp, at0, Operation.accessRegs, Reg64s.get64, Reg64s.set64, hsp,
      ConstExpr.interp!]
    decide

/-- **Both values of an undefined flag are steps.** `shl rax, 1` leaves the
adjust flag undefined (Kraken's `undefined`): from the same state the
machine has a step to a state with `af` set and a step to one with `af`
clear. `undefined_all_choices` checks `Out` on a synthetic tree; this
checks that `X64.Step.exec` keeps every choice of a loaded instruction
(sixteenth review). -/
theorem shl_af_both (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1001) (ctl : List Ctl) :
    ∃ s₁ s₂, X64.Step espImage (.run s ctl) none (.run s₁ ctl) ∧ X64.Step espImage (.run s ctl) none (.run s₂ ctl) ∧
      s₁.data.status.af = true ∧ s₂.data.status.af = false := by
  have hni : ¬ Intercepted espImage s.pc := fun h => by
    rcases h with h | ⟨_, _, h, _⟩
    · rw [esp_labels] at h; cases h
    · cases h
  have hf : Fetch espImage s.pc := by
    refine ⟨⟨shlRax, ?_, ⟨_, rfl⟩, by decide⟩, ?_, ?_, ?_⟩
    · rw [hpc, esp_at1]; simp
    · intro d hd _ _; rw [hpc, esp_at1, List.mem_singleton] at hd; subst hd; decide
    · intro d hd hni; rw [hpc, esp_at1, List.mem_singleton] at hd; subst hd; exact absurd rfl (hni _)
    · intro d hd; rw [hpc, esp_at1, List.mem_singleton] at hd; subst hd; rw [hpc]; decide
  have hstep : ∀ b : Bool, ∃ s', X64.Step espImage (.run s ctl) none (.run s' ctl) ∧ s'.data.status.af = b := by
    intro b
    refine ⟨?s', .exec hni hf ?ho, ?haf⟩
    case ho =>
      unfold Executable.step
      rw [hpc, esp_at1]
      simp only [Directives.interp, shlRax, Directive.interp, Instr.interp]
      refine .execOk (by simp only [Image.perms, Image.canExec, espImage]; decide) ?_
      letI := espImage.exe.labels
      letI := espImage.exe.resolver
      have hc : (ShiftCountExpr.imm8 (.int64 1)).interpMasked s.data
          ⟨Int64.ofNat 0x1001, Int64.ofNat 0x1001 + Int64.ofNat 1⟩ .W64 = 1 := by
        simp only [ShiftCountExpr.interpMasked, ShiftCountExpr.interp, ConstExpr.interp!]; decide
      simp only [Operation.interp, RegOrMem.interp, hc]
      simp (config := { decide := true }) only [ite_false]
      refine .undefined _ b ?_
      simp (config := { decide := true }) only [ite_true, MachineData.set]
      exact .done _
    case haf => rfl
  obtain ⟨s₁, h₁, a₁⟩ := hstep true
  obtain ⟨s₂, h₂, a₂⟩ := hstep false
  exact ⟨s₁, s₂, h₁, h₂, a₁, a₂⟩

end Stk16

/-! ### Word offsets of `btc [m], r` (eighteenth review) -/

namespace Stk18

/-- `btc qword [rsp - 8], rcx`. -/
def btcRcx : Kraken.Sized Directive :=
  { directive := .instr (.regular .W64 .W64 (.btc (.mem (atD .rsp (-8))) (.regOrMem (.reg (.low .rcx .W64)))) false),
    size := 1 }

/-- As `stkImage`, with `btcRcx` at `0x1000`. -/
def btcImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [btcRcx], fun _ => none⟩
  extArity := fun _ => none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem btc_at0 : btcImage.exe.directivesAtAddress (Int64.ofNat 0x1000) = [btcRcx] := by
  simp [btcImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, btcRcx]

theorem btc_labels (l : Label) : btcImage.addr l = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [btcImage, Kraken.Executable.withAddresses, btcRcx, Kraken.Directive.isLabel]

theorem btc_plain (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) :
    ¬ Intercepted btcImage s.pc ∧ Fetch btcImage s.pc := by
  refine ⟨fun h => ?_, ⟨⟨btcRcx, ?_, ⟨_, rfl⟩, by decide⟩, ?_, ?_, ?_⟩⟩
  · rcases h with h | ⟨_, _, h, _⟩
    · rw [btc_labels] at h; cases h
    · cases h
  · rw [hpc, btc_at0]; simp
  · intro d hd _ _; rw [hpc, btc_at0, List.mem_singleton] at hd; subst hd; decide
  · intro d hd hni; rw [hpc, btc_at0, List.mem_singleton] at hd; subst hd; exact absurd rfl (hni _)
  · intro d hd; rw [hpc, btc_at0, List.mem_singleton] at hd; subst hd; rw [hpc]; decide

/-- The refused read of the eight bytes at `0x10FF8`. -/
def readAt : Fault := .noRead ⟨⟨0x10FF8, by decide⟩, ⟨0x11000, by decide⟩⟩

theorem readAt_guard (s : MachineState) (hm : s.data.dmem = ∅) : GuardFault btcImage s.data.dmem readAt :=
  ⟨0x10FF8, Nat.le_refl _, by decide, by rw [hm]; exact byte_empty _, fun b h1 h2 => by simp at h1; omega,
    by decide, by decide⟩

/-- The outcomes of `btcRcx` with nothing mapped, when Kraken's address
(`rsp - 8` displaced by the word of bit `rcx`) is `0x10FF8`: only the
refused read there. -/
theorem btc_out (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (hm : s.data.dmem = ∅) (sp c : BitVec 64)
    (hr : s.data.regs.get64 .rsp = sp) (hc : s.data.regs.get (Reg.low .rcx .W64) = c)
    (hA : (BitVec.ofInt 64 ((@BitVec.toAddressSize ⟨.W64⟩ sp).signed + 0 + (-8 : Int64).toInt) +
        BitVec.ofInt 64 (c.toInt.fdiv 64 * 8)).zeroExtend 64 = BitVec.ofNat 64 0x10FF8) :
    ∀ o, Out (btcImage.perms s.data.dmem) (Executable.step btcImage.exe s .done) o ↔ o = .fault readAt := by
  intro o
  unfold Executable.step
  rw [hpc, btc_at0]
  simp only [Directives.interp, btcRcx, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.bitTest, MachineData.load, MachineData.linear, AddrExpr.interp, atD, hr, hc,
    ConstExpr.interp!]
  erw [hA]
  rw [require_access_eq _ _ _ (by decide)]
  have hbad : ¬ (btcImage.perms s.data.dmem).read ⟨⟨0x10FF8, by decide⟩, ⟨0x11000, by decide⟩⟩ := fun h => by
    have := h 0x10FF8 (Nat.le_refl _) (by decide)
    rw [hm, byte_empty] at this; cases this
  have hex : (btcImage.perms s.data.dmem).exec ⟨Int64.ofNat 0x1000, Int64.ofNat 0x1000 + Int64.ofNat 1⟩ := by
    simp only [Image.perms, Image.canExec, btcImage]; decide
  constructor
  · intro h
    cases h with
    | execBad hp => exact absurd hex hp
    | execOk _ h =>
      cases h with
      | readOk hp _ => exact absurd hp hbad
      | readBad _ => rfl
  · rintro rfl
    exact .execOk hex (.readBad hbad)

/-- **`btc` whose word offset is zero faults as exhaustion.**
`btc qword [rsp - 8], rcx` with `rsp` at `stackLo` and `rcx = 0` or
`rcx = 63`, nothing mapped: the bit lies in the word at `rsp - 8`
(Kraken's word offset, `rcx` divided by 64 rounded down, times 8 bytes, is
`0`), so Kraken reads the eight bytes `btc qword [rsp - 8], 0` would, at
`0x10FF8`, in the guard; the read is refused, and the operand, based on
`rsp`, addresses the stack slot `rsp - 8` (`StackAddr` with
`Operation.wordOffset`), so the machine steps to `fault`, its only step.
Until the eighteenth review `Operation.memOperands` gave the register form
of `btc` no operand, so it was never a stack access and the step went to
`failHw`. -/
theorem btcGuard_faults (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (hm : s.data.dmem = ∅)
    (hsp : s.data.regs.rsp = UInt64.ofNat 0x11000)
    (hcx : s.data.regs.rcx = UInt64.ofNat 0 ∨ s.data.regs.rcx = UInt64.ofNat 63) (ctl : List Ctl) :
    X64.Step btcImage (.run s ctl) none .fault ∧
      ∀ e t, X64.Step btcImage (.run s ctl) e t → e = none ∧ t = .fault := by
  have hr : s.data.regs.get64 .rsp = BitVec.ofNat 64 0x11000 := by
    show s.data.regs.rsp.toBitVec = _; rw [hsp]; rfl
  obtain ⟨c, hc, hc'⟩ : ∃ c : BitVec 64, s.data.regs.get (Reg.low .rcx .W64) = c ∧ (c = 0 ∨ c = 63) := by
    rcases hcx with h | h
    · exact ⟨BitVec.ofNat 64 0, by show ((s.data.regs.rcx.toBitVec).drop 0).take 64 = _; rw [h]; rfl, .inl rfl⟩
    · exact ⟨BitVec.ofNat 64 63, by show ((s.data.regs.rcx.toBitVec).drop 0).take 64 = _; rw [h]; rfl, .inr rfl⟩
  have hout := btc_out s hpc hm _ _ hr hc (by rcases hc' with rfl | rfl <;> decide)
  have hst : ∀ f, StackFaultAt btcImage s.pc s.data.regs f := by
    intro f d hd i hi
    rw [hpc, btc_at0, List.mem_singleton] at hd; subst hd
    cases hi
    refine .inl ⟨by simp [StackOp, Operation.memOperands, RegOrMem.addrs, Operand.addrs, OnStack, atD],
      fun a ha => ?_⟩
    simp only [Operation.memOperands, RegOrMem.addrs, Operand.addrs, Option.getD, List.append_nil,
      List.mem_singleton] at ha
    subst ha
    simp only [StackAddr, opAddrOff, opAddr, AddrExpr.interp, atD, Operation.wordOffset, Operation.offsetReg,
      Operation.accessRegs, hr, hc, ConstExpr.interp!]
    rcases hc' with rfl | rfl <;> decide
  obtain ⟨hni, hf⟩ := btc_plain s hpc
  refine ⟨.guard hni hf ((hout _).2 rfl) (readAt_guard s hm) (hst _), fun e t h => ?_⟩
  cases h with
  | exec _ _ ho => cases (hout _).1 ho
  | guard => exact ⟨rfl, rfl⟩
  | hwFault _ _ ho hn => cases (hout _).1 ho; exact absurd ⟨readAt_guard s hm, hst _⟩ hn
  | unimpl _ _ ho => cases (hout _).1 ho
  | extCall h => simp [btcImage] at h
  | retOut h => rw [btc_labels] at h; cases h

/-- **`btc` whose word offset moves the address is no stack access.** The
same instruction with `rsp = 0x10FF8` and `rcx = 64`, nothing mapped: the
bit lies in the next word, so Kraken reads the eight bytes at
`rsp - 8 + 8 = 0x10FF8`, in the guard, and the refused read there is a
guard fault, but the stack slot the operand names, `rsp - 8 = 0x10FF0`,
is another word (`StackAddr` fails), so the only step records the fault
in `failHw`, not the permitted `fault`. -/
theorem btcMoved_fails (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (hm : s.data.dmem = ∅)
    (hsp : s.data.regs.rsp = UInt64.ofNat 0x10FF8) (hcx : s.data.regs.rcx = UInt64.ofNat 64) (ctl : List Ctl) :
    GuardFault btcImage s.data.dmem readAt ∧ X64.Step btcImage (.run s ctl) none (.failHw s readAt) ∧
      ¬ X64.Step btcImage (.run s ctl) none .fault := by
  have hr : s.data.regs.get64 .rsp = BitVec.ofNat 64 0x10FF8 := by
    show s.data.regs.rsp.toBitVec = _; rw [hsp]; rfl
  have hc : s.data.regs.get (Reg.low .rcx .W64) = BitVec.ofNat 64 64 := by
    show ((s.data.regs.rcx.toBitVec).drop 0).take 64 = _; rw [hcx]; rfl
  have hout := btc_out s hpc hm _ _ hr hc (by decide)
  have hns : ∀ f, ¬ StackFaultAt btcImage s.pc s.data.regs f := by
    intro f h
    rcases h btcRcx (by rw [hpc, btc_at0]; simp) _ rfl with ⟨_, h⟩ | h
    · have := h (atD .rsp (-8)) (by simp [Operation.memOperands, RegOrMem.addrs, Operand.addrs])
      simp only [StackAddr, opAddrOff, opAddr, AddrExpr.interp, atD, Operation.wordOffset, Operation.offsetReg,
        Operation.accessRegs, hr, hc, ConstExpr.interp!] at this
      exact absurd this (by decide)
    · exact h
  obtain ⟨hni, hf⟩ := btc_plain s hpc
  refine ⟨readAt_guard s hm, .hwFault hni hf ((hout _).2 rfl) fun ⟨_, h⟩ => hns _ h, fun h => ?_⟩
  cases h with
  | guard _ _ _ _ h => exact hns _ h

/-- The refused read of the eight bytes at `0x10FF0`, the word below
`readAt`'s. -/
def readBelow : Fault := .noRead ⟨⟨0x10FF0, by decide⟩, ⟨0x10FF8, by decide⟩⟩

theorem readBelow_guard (s : MachineState) (hm : s.data.dmem = ∅) : GuardFault btcImage s.data.dmem readBelow :=
  ⟨0x10FF0, Nat.le_refl _, by decide, by rw [hm]; exact byte_empty _, fun b h1 h2 => by simp at h1; omega,
    by decide, by decide⟩

/-- As `btc_out`, when Kraken's address is `0x10FF0`: only the refused
read there. -/
theorem btc_outBelow (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (hm : s.data.dmem = ∅) (sp c : BitVec 64)
    (hr : s.data.regs.get64 .rsp = sp) (hc : s.data.regs.get (Reg.low .rcx .W64) = c)
    (hA : (BitVec.ofInt 64 ((@BitVec.toAddressSize ⟨.W64⟩ sp).signed + 0 + (-8 : Int64).toInt) +
        BitVec.ofInt 64 (c.toInt.fdiv 64 * 8)).zeroExtend 64 = BitVec.ofNat 64 0x10FF0) :
    ∀ o, Out (btcImage.perms s.data.dmem) (Executable.step btcImage.exe s .done) o ↔ o = .fault readBelow := by
  intro o
  unfold Executable.step
  rw [hpc, btc_at0]
  simp only [Directives.interp, btcRcx, Directive.interp, Instr.interp, Operation.interp, Operand.interp,
    RegOrMem.interp, MachineData.bitTest, MachineData.load, MachineData.linear, AddrExpr.interp, atD, hr, hc,
    ConstExpr.interp!]
  erw [hA]
  rw [require_access_eq _ _ _ (by decide)]
  have hbad : ¬ (btcImage.perms s.data.dmem).read ⟨⟨0x10FF0, by decide⟩, ⟨0x10FF8, by decide⟩⟩ := fun h => by
    have := h 0x10FF0 (Nat.le_refl _) (by decide)
    rw [hm, byte_empty] at this; cases this
  have hex : (btcImage.perms s.data.dmem).exec ⟨Int64.ofNat 0x1000, Int64.ofNat 0x1000 + Int64.ofNat 1⟩ := by
    simp only [Image.perms, Image.canExec, btcImage]; decide
  constructor
  · intro h
    cases h with
    | execBad hp => exact absurd hex hp
    | execOk _ h =>
      cases h with
      | readOk hp _ => exact absurd hp hbad
      | readBad _ => rfl
  · rintro rfl
    exact .execOk hex (.readBad hbad)

/-- **`btc` with a negative bit index is no stack access.** The same
instruction with `rsp` at `stackLo` and `rcx = -1` or `rcx = -64`, nothing
mapped: Kraken divides the (signed) bit index by 64 rounding down
(`Int.fdiv`), so the bit lies in the word below, and Kraken reads the eight
bytes at `rsp - 8 - 8 = 0x10FF0`, in the guard; the refused read there is a
guard fault, but the stack slot the operand names, `rsp - 8 = 0x10FF8`, is
another word (`StackAddr` fails), so the only step records the fault in
`failHw`, never the permitted `fault`. Dividing by truncation toward zero
would give the word offset `0` for `rcx = -1` and wrongly call the access
a stack access (nineteenth review). -/
theorem btcNeg_fails (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (hm : s.data.dmem = ∅)
    (hsp : s.data.regs.rsp = UInt64.ofNat 0x11000)
    (hcx : s.data.regs.rcx = UInt64.ofNat 0xFFFFFFFFFFFFFFFF ∨ s.data.regs.rcx = UInt64.ofNat 0xFFFFFFFFFFFFFFC0)
    (ctl : List Ctl) :
    GuardFault btcImage s.data.dmem readBelow ∧ X64.Step btcImage (.run s ctl) none (.failHw s readBelow) ∧
      ¬ X64.Step btcImage (.run s ctl) none .fault := by
  have hr : s.data.regs.get64 .rsp = BitVec.ofNat 64 0x11000 := by
    show s.data.regs.rsp.toBitVec = _; rw [hsp]; rfl
  obtain ⟨c, hc, hc'⟩ : ∃ c : BitVec 64, s.data.regs.get (Reg.low .rcx .W64) = c ∧
      (c = BitVec.ofNat 64 0xFFFFFFFFFFFFFFFF ∨ c = BitVec.ofNat 64 0xFFFFFFFFFFFFFFC0) := by
    rcases hcx with h | h
    · exact ⟨_, by show ((s.data.regs.rcx.toBitVec).drop 0).take 64 = _; rw [h]; rfl, .inl rfl⟩
    · exact ⟨_, by show ((s.data.regs.rcx.toBitVec).drop 0).take 64 = _; rw [h]; rfl, .inr rfl⟩
  have hout := btc_outBelow s hpc hm _ _ hr hc (by rcases hc' with rfl | rfl <;> decide)
  have hns : ∀ f, ¬ StackFaultAt btcImage s.pc s.data.regs f := by
    intro f h
    rcases h btcRcx (by rw [hpc, btc_at0]; simp) _ rfl with ⟨_, h⟩ | h
    · have := h (atD .rsp (-8)) (by simp [Operation.memOperands, RegOrMem.addrs, Operand.addrs])
      simp only [StackAddr, opAddrOff, opAddr, AddrExpr.interp, atD, Operation.wordOffset, Operation.offsetReg,
        Operation.accessRegs, hr, hc, ConstExpr.interp!] at this
      rcases hc' with rfl | rfl <;> exact absurd this (by decide)
    · exact h
  obtain ⟨hni, hf⟩ := btc_plain s hpc
  refine ⟨readBelow_guard s hm, .hwFault hni hf ((hout _).2 rfl) fun ⟨_, h⟩ => hns _ h, fun h => ?_⟩
  cases h with
  | guard _ _ _ _ h => exact hns _ h

end Stk18

/-! ### Data before the instruction, and the boundary's labels (twenty-first review) -/

namespace Rev21

/-- A one-byte data block whose directive declares size zero. -/
def zData : Kraken.Sized Directive := { directive := .byteArray ⟨#[0xCC]⟩, size := 0 }

/-- A raw image (not a compiled one) whose code `[0x1000, 0x2000)` holds
`zData` then `nop1`, both at `0x1000`. -/
def zDataImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [zData, nop1], fun _ => none⟩
  extArity := fun _ => none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem zData_at : zDataImage.exe.directivesAtAddress (Int64.ofNat 0x1000) = [zData, nop1] := by
  simp [zDataImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, zData, nop1]

theorem zData_labels (l : Label) : zDataImage.addr l = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [zDataImage, Kraken.Executable.withAddresses, zData, nop1, Kraken.Directive.isLabel]

/-- The loader assumption holds of `zDataImage` with nothing mapped. -/
theorem zData_loaded (s : MachineState) (hm : s.data.dmem = ∅) : Loaded zDataImage s := by
  have hb : ∀ a, byte s.data.dmem a = none := fun a => by rw [hm]; exact byte_empty a
  exact ⟨fun _ _ a _ _ => hb a, by decide, by decide, fun a _ _ => hb a, fun a h1 h2 => by simp [zDataImage] at h1 h2; omega,
    by decide, hb _, by decide, by decide,
    Boundary.of_none (fun _ => rfl) (fun _ h => h) (zData_labels _),
    by simp [zDataImage, zData, nop1],
    noLabels_resolve (by simp [zDataImage, zData, nop1, Directive.usedLabels, Instr.usedLabels, Operation.usedLabels,
      Operand.usedLabels, RegOrMem.usedLabels, RelRegOrMem.usedLabels, AddrExpr.usedLabels]),
    ⟨by decide, by decide, fun a _ => hb a⟩,
    (fun _ h => by cases h), ⟨rfl, rfl⟩⟩

/-- **Kraken runs the data before the instruction.** At `0x1000` Kraken's
step runs `zData` first, whatever size it declares, and reports
`unimplemented`: the NOP at the same address is never reached. -/
theorem zData_unimplemented (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) :
    ∃ msg, Out (zDataImage.perms s.data.dmem) (Executable.step zDataImage.exe s .done) (.unimplemented msg) := by
  unfold Executable.step
  rw [hpc, zData_at]
  simp only [Directives.interp, zData, Directive.interp]
  exact ⟨_, .unimplemented _⟩

/-- `zData` is not inert as Kraken runs it: from the machine data `d`,
Kraken's step of it is `unimplemented`, not its fall-through. -/
theorem zData_not_inert (d : MachineData) : ¬ Inert zDataImage zData.directive := fun h => by
  have hne : (⟨#[0xCC]⟩ : ByteArray).isEmpty = false := by decide
  have := h d ⟨0, 0⟩ (fun d => .done ⟨d, 0⟩) (fun _ d => .done ⟨d, 0⟩)
  simp only [zData, Directive.interp, hne] at this
  cases this

/-- **Data before the instruction is not fetched.** At `0x1000` the image
is loaded (`zData_loaded`), a sized instruction is there and every
instruction there is sized, yet the machine has no step: `zData` is not
inert as Kraken runs it (`Inert`), so `Fetch` fails, and neither
`Step.exec` nor `Step.unimpl` applies (and the boundary intercepts
nothing). Before the twenty-first review `Fetch` held, and the step went
to `unsupported`, although the image declares the NOP at `0x1000`. -/
theorem zData_no_step (s : MachineState) (hpc : s.pc = Int64.ofNat 0x1000) (ctl : List Ctl) :
    ∀ e t, ¬ X64.Step zDataImage (.run s ctl) e t := by
  intro e t h
  -- `Fetch` requires `zData`, which is not an instruction, to be inert:
  -- what `Fetch` asserts of it is refuted by `zData_not_inert`
  have hf : ¬ Fetch zDataImage s.pc := fun ⟨_, _, h, _⟩ => by
    have hI := h zData (by rw [hpc, zData_at]; simp) (fun i hi => by cases hi)
    revert hI
    simp [zData_not_inert s.data]
  cases h with
  | exec _ h => exact hf h
  | guard _ h | hwFault _ h | unimpl _ h => exact hf h
  | extCall h => simp [zDataImage] at h
  | retOut h => rw [zData_labels] at h; cases h

/-- A raw image with the external `g` (no arguments) and no directive at
all: `g` has no address. -/
def extNoAddrImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [nop1], fun _ => none⟩
  extArity := fun g => if g = "g" then some 0 else none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem extNoAddr_labels (l : Label) : extNoAddrImage.addr l = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [extNoAddrImage, Kraken.Executable.withAddresses, nop1, Kraken.Directive.isLabel]

/-- **An external must have an address.** `extNoAddrImage` declares the
external `g`, which has no label, so the unit's calls to it never reach
the boundary: the image is not loaded (`Boundary.extAddr`; before the
twenty-first review the boundary constrained only labels that resolve,
and it was). -/
theorem extNoAddr_not_boundary : ¬ Boundary extNoAddrImage := fun hB => by
  have := hB.extAddr "g" 0 rfl
  simp only [extNoAddr_labels, reduceCtorEq, exists_const] at this

/-- An exported function `f` at `0x1000`, a NOP, and no label `envRet`. -/
def envNoAddrImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [{ directive := .label "f", size := 0 }, nop1], fun _ => none⟩
  extArity := fun _ => none
  exported := fun f => f = "f"
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem envNoAddr_env : envNoAddrImage.addr "env" = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [envNoAddrImage, Kraken.Executable.withAddresses, nop1, Kraken.Directive.isLabel]

/-- **`envRet` must have an address when a function is exported.** In
`envNoAddrImage`, `f` is exported but `envRet` has no address, so the
environment's `callIn f` has no step: the image is not loaded
(`Boundary.envAddr`), and indeed no state waiting for the environment
has a `callIn` step (before the twenty-first review it was loaded). -/
theorem envNoAddr_not_boundary : ¬ Boundary envNoAddrImage ∧
    ∀ s ctl f args acc t, ¬ X64.Step envNoAddrImage (.wait s ctl) (some (.callIn f args acc)) t := by
  refine ⟨fun hB => ?_, fun s ctl f args acc t h => ?_⟩
  · have := hB.envAddr "f" rfl
    simp only [show envNoAddrImage.envRet = "env" from rfl, envNoAddr_env, reduceCtorEq, exists_const] at this
  · cases h with
    | callIn _ _ _ h => rw [show envNoAddrImage.envRet = "env" from rfl, envNoAddr_env] at h; cases h

/-- An exported function `f` whose label is last, at `0x1001`, after the
return label `env` and its one-byte stub at `0x1000`: no instruction
follows `f`'s label. -/
def entryNoInstrImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [{ directive := .label "env", size := 0 },
    { directive := .byteArray ⟨#[0xCC]⟩, size := 1 }, { directive := .label "f", size := 0 }], fun _ => none⟩
  extArity := fun _ => none
  exported := fun f => f = "f"
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem entryNoInstr_f : entryNoInstrImage.addr "f" = some (Int64.ofNat 0x1001) := by
  unfold Image.addr Kraken.Executable.labels
  simp [entryNoInstrImage, Kraken.Executable.withAddresses, Kraken.Directive.isLabel]

theorem entryNoInstr_at :
    entryNoInstrImage.exe.directivesAtAddress (Int64.ofNat 0x1001) = [{ directive := .label "f", size := 0 }] := by
  simp [entryNoInstrImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses]

/-- **An exported function must be at a fetchable instruction.** In
`entryNoInstrImage` the exported `f` is at `0x1001`, where only its label
is: after `callIn f` the machine at `0x1001` has no step, a stuck state
the environment's call reaches at once. So the image is not loaded
(`Boundary.entryFetch`; before the twenty-first review it was). -/
theorem entryNoInstr_not_boundary : ¬ Boundary entryNoInstrImage ∧
    ∀ s ctl, s.pc = Int64.ofNat 0x1001 → ∀ e t, ¬ X64.Step entryNoInstrImage (.run s ctl) e t := by
  have hf : ¬ Fetch entryNoInstrImage (Int64.ofNat 0x1001) := fun ⟨⟨d, hd, ⟨i, hi⟩, _⟩, _⟩ => by
    rw [entryNoInstr_at, List.mem_singleton] at hd
    subst hd; cases hi
  refine ⟨fun hB => ?_, fun s ctl hpc e t h => ?_⟩
  · -- what `Boundary` asserts of `f`'s address is refuted by `hf`
    obtain ⟨pc, h, hF⟩ := hB.entryFetch "f" rfl
    rw [entryNoInstr_f] at h; cases h
    have hf' : ¬ Fetch entryNoInstrImage 4097 := hf
    revert hF
    simp [hf']
  · cases h with
    | exec _ h => exact hf (hpc ▸ h)
    | guard _ h | hwFault _ h | unimpl _ h => exact hf (hpc ▸ h)
    | extCall h => simp [entryNoInstrImage] at h
    | retOut h =>
      unfold Image.addr Kraken.Executable.labels at h
      simp [entryNoInstrImage, Kraken.Executable.withAddresses, Kraken.Directive.isLabel, hpc] at h

end Rev21

/-! ### The boundary inside the stack, and arity (twenty-second review) -/

namespace Rev22

/-- A raw image whose external `g` (no arguments) has its label, and a
one-byte stub, at `0x10800`, inside the guard `[0x10000, 0x11000)`; the
code range `[0x1000, 0x2000)` is elsewhere. -/
def extGuardImage : Image where
  exe := ⟨Int64.ofNat 0x10800, [{ directive := .label "g", size := 0 }, { directive := .byteArray ⟨#[0xCC]⟩, size := 1 }], fun _ => none⟩
  extArity := fun g => if g = "g" then some 0 else none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem extGuard_g : extGuardImage.addr "g" = some (Int64.ofNat 0x10800) := by
  unfold Image.addr Kraken.Executable.labels
  simp [extGuardImage, Kraken.Executable.withAddresses, Kraken.Directive.isLabel]

/-- **No boundary label in the guard or the stack.** In `extGuardImage`
the external `g` is at `0x10800`, in the guard, where no instruction is,
so `Boundary.stub` holds there; a jump into the guard at `0x10800` would
be intercepted as a call to `g` (`Step.extCall`, which checks no guard)
instead of being a fault. The image is not loaded (`Boundary.offStack`
in the twenty-second review, `Boundary.inCode` since the twenty-third:
the guard is outside the code; before the twenty-second review it was
loaded). -/
theorem extGuard_not_boundary : ¬ Boundary extGuardImage := fun hB => by
  -- what `Boundary` asserts of `g`'s address, which is in the guard
  have h := hB.inCode _ (Or.inr ⟨"g", 0, rfl, extGuard_g⟩)
  revert h
  simp [extGuardImage, Image.InCode]

/-- A raw image whose external `g` takes seven arguments, with its label
and a one-byte stub at `0x1000`, in the code. -/
def extSevenImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [{ directive := .label "g", size := 0 }, { directive := .byteArray ⟨#[0xCC]⟩, size := 1 }], fun _ => none⟩
  extArity := fun g => if g = "g" then some 7 else none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem extSeven_g : extSevenImage.addr "g" = some (Int64.ofNat 0x1000) := by
  unfold Image.addr Kraken.Executable.labels
  simp [extSevenImage, Kraken.Executable.withAddresses, Kraken.Directive.isLabel]

theorem extSeven_env : extSevenImage.addr "env" = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [extSevenImage, Kraken.Executable.withAddresses, Kraken.Directive.isLabel]

/-- **Externals take at most six arguments.** In `extSevenImage` the
external `g` takes seven: at its address the machine has no step at all
(`Step.extCall` passes six argument registers and requires `n ≤ 6`), so a
call to it is stuck. The image is not loaded (`Boundary.arity`; before the
twenty-second review it was). -/
theorem extSeven_not_boundary : ¬ Boundary extSevenImage ∧
    ∀ s ctl, s.pc = Int64.ofNat 0x1000 → ∀ e t, ¬ X64.Step extSevenImage (.run s ctl) e t := by
  have hint : Intercepted extSevenImage (Int64.ofNat 0x1000) := Or.inr ⟨"g", 7, rfl, extSeven_g⟩
  refine ⟨fun hB => ?_, fun s ctl hpc e t h => ?_⟩
  · -- what `Boundary` asserts of `g`'s arity
    have h := hB.arity "g" 7 rfl
    revert h
    simp
  · cases h with
    | exec h => exact h (hpc ▸ hint)
    | guard h | hwFault h | unimpl h => exact h (hpc ▸ hint)
    | @extCall _ _ g n _ har h6 =>
      by_cases hg : g = "g"
      · subst hg; simp [extSevenImage] at har; omega
      · simp [extSevenImage, hg] at har
    | retOut h => rw [show extSevenImage.envRet = "env" from rfl, extSeven_env] at h; cases h

end Rev22

/-! ### Calls in at the vacated return slot, and the boundary in data (twenty-third review) -/

namespace Rev23

/-- **A call in may use the vacated return slot** (twenty-third review).
Inside an external call made at `sv.rsp` (aligned as the ABI requires,
in the stack), the callee may pop the return address, leaving `rsp` at
`sv.rsp + 8`, and then make an ABI-aligned call in: its `call` pushes the
return address (here that of `envRet`, as `callIn` requires) into the
vacated slot `[sv.rsp, sv.rsp + 8)`, so the callback runs with
`rsp = sv.rsp`. The environment's change of the slot is its own use of
its stack (`m'` differs from the memory only in the slot). `callIn` steps.
Before the twenty-third review the callback's whole return slot had to
lie below `sv.rsp` (`bound` was `sv.rsp`), and this call in had no step,
although `extRet` already treated the slot as the environment's. -/
theorem callIn_vacated_slot (I : Image) (s : MachineState) (sv : Saved) (ra : BitVec 64) (ctl : List Ctl)
    (f : Label) (pc ret : Int64) (hexp : I.exported f) (hf : I.addr f = some pc)
    (hret : I.addr I.envRet = some ret)
    (hal : (sv.rsp.toNat + 8) % 16 = 0) (hlo : I.stackLo ≤ sv.rsp.toNat) (m' : DataMem)
    (hout : ∀ a, ¬ (sv.rsp.toNat ≤ a ∧ a < sv.rsp.toNat + 8) → byte m' a = byte s.data.dmem a)
    (hmap : ∀ a, (byte m' a).isSome = (byte s.data.dmem a).isSome)
    (hload : load64 m' sv.rsp.toNat = some ret.toBitVec) :
    X64.Step I (.wait s (.ext sv ra :: ctl)) (some (.callIn f [] []))
      (.run ⟨{ s.data with regs := { s.data.regs with rsp := sv.rsp }, dmem := m', df := false }, pc⟩
        (.env { Saved.of { s.data.regs with rsp := sv.rsp } with rsp := sv.rsp + 8 } :: .ext sv ra :: ctl)) := by
  refine .callIn (fun sv' ctl' h => by cases h) hexp hf hret (by simp)
    ⟨m', fun a => ⟨fun h => hout a ?_, fun _ => hmap a⟩, .nil⟩ hal hlo ?_ hload rfl rfl rfl
  · -- outside the free stack below the bound, the byte is not in the slot
    simp only [bound] at h
    omega
  · -- the callback's return slot ends at the bound
    simp only [bound]
    omega

/-- A raw image whose `envRet` label, and a one-byte stub, are at
`0x30000`: above the stack `[0x11000, 0x20000)` and its guard, and outside
the code `[0x1000, 0x2000)`, where a loader may map data. -/
def envDataImage : Image where
  exe := ⟨Int64.ofNat 0x30000, [{ directive := .label "env", size := 0 }, { directive := .byteArray ⟨#[0xCC]⟩, size := 1 }], fun _ => none⟩
  extArity := fun _ => none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x20000

theorem envData_env : envDataImage.addr "env" = some (Int64.ofNat 0x30000) := by
  unfold Image.addr Kraken.Executable.labels
  simp [envDataImage, Kraken.Executable.withAddresses, Kraken.Directive.isLabel]

/-- **No boundary label outside the code** (twenty-third review). In
`envDataImage`, `envRet` is at `0x30000`, outside the guard and the stack
(so the twenty-second review's `offStack` held there) and holding no
instruction (so `Boundary.stub` holds), but outside the code, where a
loader may map non-executable data. A jump there, which execute
permission refuses, is then intercepted: `retOut` accepts it with no
fetch check, returning to the environment from data. The image is not
loaded (`Boundary.inCode`; before the twenty-third review it was, as far
as the boundary goes). -/
theorem envData_not_boundary : ¬ Boundary envDataImage ∧
    ¬ (envDataImage.guardLo ≤ (Int64.ofNat 0x30000).toBitVec.toNat ∧
      (Int64.ofNat 0x30000).toBitVec.toNat < envDataImage.top) ∧
    ∀ s sv ctl, s.pc = Int64.ofNat 0x30000 → sv.Holds s.data.regs → s.data.df = false →
      X64.Step envDataImage (.run s (.env sv :: ctl)) (some (.retOut s.data.regs.rax.toBitVec)) (.wait s ctl) := by
  refine ⟨fun hB => ?_, by simp [envDataImage], fun s sv ctl hpc hsv hdf => .retOut (by rw [hpc]; exact envData_env) hsv hdf⟩
  -- what `Boundary` asserts of `envRet`'s address, which is in data
  have h := hB.inCode _ (Or.inl envData_env)
  revert h
  simp [envDataImage, Image.InCode]

end Rev23

section Rev24

/-! ### The executable's extent (twenty-fourth review) -/

/-- A NOP whose directive claims `2 ^ 64 - 1` bytes. -/
def bigNop : Kraken.Sized Directive := { directive := .instr (.regular .W64 .W64 (.nop 1) false), size := 2 ^ 64 - 1 }

/-- A raw image whose code `[0x1000, 0x2000)` holds the external `g`'s
label and one-byte stub at `0x1000`, then `bigNop` at `0x1001`, then a
one-byte NOP, which `bigNop`'s size wraps round to `0x1000`, the stub's
address. -/
def wrapStubImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [{ directive := .label "g", size := 0 }, { directive := .byteArray ⟨#[0xCC]⟩, size := 1 },
    bigNop, nop1], fun _ => none⟩
  extArity := fun g => if g = "g" then some 0 else none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem wrapStub_g : wrapStubImage.addr "g" = some (Int64.ofNat 0x1000) := by
  unfold Image.addr Kraken.Executable.labels
  simp [wrapStubImage, Kraken.Executable.withAddresses, Kraken.Directive.isLabel, bigNop, nop1]

theorem wrapStub_env : wrapStubImage.addr "env" = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [wrapStubImage, Kraken.Executable.withAddresses, Kraken.Directive.isLabel, bigNop, nop1]

theorem wrapStub_at : wrapStubImage.exe.directivesAtAddress (Int64.ofNat 0x1000) =
    [{ directive := .label "g", size := 0 }, { directive := .byteArray ⟨#[0xCC]⟩, size := 1 }] := by
  simp [wrapStubImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, bigNop, nop1]

/-- An executable of one data directive of `n` bytes from `2 ^ 47 - 1`
(no code; #490's second review): with `n = 1` its extent ends exactly at
`2 ^ 47`, which `Loaded.extent` allows; with `n = 2` it ends past it,
and the image is not loaded. -/
def edgeImage (n : Nat) : Image where
  exe := ⟨Int64.ofNat (2 ^ 47 - 1), [{ directive := .byteArray ⟨Array.replicate n 0⟩, size := n }], fun _ => none⟩
  extArity := fun _ => none
  exported := fun _ => False
  envRet := "env"
  code := [(0, 0)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem edge_extent_inclusive :
    (edgeImage 1).exe.startAddr.toBitVec.toNat + ((edgeImage 1).exe.program.map (·.size)).sum = 2 ^ 47 := by
  decide

theorem edge_labels (n : Nat) (l : Label) : (edgeImage n).addr l = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [edgeImage, Kraken.Executable.withAddresses, Kraken.Directive.isLabel]

/-- The inclusive end, through `Loaded` (#490's third review): with
nothing mapped, `edgeImage 1`, whose one byte is the last below `2 ^ 47`,
is loaded, so `Loaded.extent` admits an executable ending exactly at
`2 ^ 47`. -/
theorem edge_loaded (s : MachineState) (hm : s.data.dmem = ∅) : Loaded (edgeImage 1) s := by
  have hb : ∀ a, byte s.data.dmem a = none := fun a => by rw [hm]; exact byte_empty a
  exact ⟨fun _ _ a _ _ => hb a, by decide, by decide, fun a _ _ => hb a, fun a h1 h2 => by simp [edgeImage] at h1 h2; omega,
    by decide, hb _, by decide, by decide,
    Boundary.of_none (fun _ => rfl) (fun _ h => h) (edge_labels 1 _),
    by decide,
    noLabels_resolve (by simp [edgeImage, Directive.usedLabels]),
    ⟨by decide, by decide, fun a _ => hb a⟩,
    (fun _ h => by cases h), ⟨rfl, rfl⟩⟩

theorem edge_not_loaded (s : MachineState) : ¬ Loaded (edgeImage 2) s := fun hL => by
  have h := hL.extent
  revert h
  decide

/-- **No directive wraps round the address space** (twenty-fourth
review). In `wrapStubImage` the NOP after `bigNop` is at `0x1000`, the
address of the external `g`'s stub, but Kraken's `directivesAtAddress`
returns only the first group of directives at an address (the label and
the stub), so `Boundary.stub` cannot see it, and the boundary holds. The
image is not loaded: its directives' sizes, from the start address,
run past `2 ^ 47` (`Loaded.extent`, which since PR 10's first review bounds
the executable by the canonical lower half rather than by `codeHi`; before the twenty-fourth review it
was loaded, as far as the boundary and the code range go). -/
theorem wrapStub_not_loaded (s : MachineState) :
    ¬ Loaded wrapStubImage s ∧ Boundary wrapStubImage ∧
      { nop1 with addr := Int64.ofNat 0x1000 } ∈ wrapStubImage.exe.withAddresses := by
  have hint : ∀ pc, Intercepted wrapStubImage pc → pc = Int64.ofNat 0x1000 := by
    rintro pc (h | ⟨g, n, hg, h⟩)
    · rw [show wrapStubImage.envRet = "env" from rfl, wrapStub_env] at h; cases h
    · simp only [wrapStubImage] at hg
      split at hg
      · subst g; rw [wrapStub_g] at h; exact (Option.some.inj h).symm
      · cases hg
  refine ⟨fun hL => ?_, ⟨fun pc hpc d hd i hi => ?_, fun pc hpc => ?_, fun g n hg => ?_,
    fun g g' n n' pc hg hg' _ _ => ?_, fun g n pc _ _ h => ?_, fun f _ hf => hf.elim, fun g n hg => ?_,
    fun f hf => hf.elim, fun f hf => hf.elim⟩, ?_⟩
  · -- what `Loaded` asserts of the executable's extent, which wraps
    have h := hL.extent
    revert h
    simp [wrapStubImage, bigNop, nop1]
  · rw [hint pc hpc, wrapStub_at] at hd
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> cases hi
  · rw [hint pc hpc]; unfold Image.InCode; decide
  · simp only [wrapStubImage] at hg; split at hg <;> cases hg; decide
  · simp only [wrapStubImage] at hg hg'
    split at hg <;> split at hg' <;> simp_all
  · rw [show wrapStubImage.envRet = "env" from rfl, wrapStub_env] at h; cases h
  · simp only [wrapStubImage] at hg; split at hg
    · subst g; exact ⟨_, wrapStub_g⟩
    · cases hg
  · simp [wrapStubImage, Kraken.Executable.withAddresses, bigNop, nop1]

end Rev24

section Rev25

/-! ### Labels the executable references (twenty-fifth review) -/

/-- `jz missing`: a two-byte conditional jump to a label the executable
does not have. -/
def jzMissing : Kraken.Sized Directive := { directive := .instr (.regular .W64 .W64 (.jcc .z "missing") false), size := 2 }

/-- A raw image whose code `[0x1000, 0x2000)` holds `jzMissing` at
`0x1000` then a one-byte NOP. -/
def missImage : Image where
  exe := ⟨Int64.ofNat 0x1000, [jzMissing, nop1], fun _ => none⟩
  extArity := fun _ => none
  exported := fun _ => False
  envRet := "env"
  code := [(0x1000, 0x2000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem miss_labels (l : Label) : missImage.addr l = none := by
  unfold Image.addr Kraken.Executable.labels
  simp [missImage, Kraken.Executable.withAddresses, jzMissing, nop1, Kraken.Directive.isLabel]

theorem miss_at : missImage.exe.directivesAtAddress (Int64.ofNat 0x1000) = [jzMissing] := by
  simp [missImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, jzMissing, nop1]

/-- **A jump to a missing label is not loaded** (twenty-fifth review). In
`missImage` the jump at `0x1000` may be fetched (`Fetch`), the boundary
holds and the executable's extent lies in the code, but its target
`missing` has no address: Kraken would evaluate it to its opaque
`unresolvedLabel` value, so a taken jump would continue at an address the
model does not determine. The image is not loaded (`Loaded.labels`; before
the twenty-fifth review it was, as `Loaded` required only the boundary's
labels to resolve). -/
theorem missJcc_not_loaded (s : MachineState) :
    ¬ Loaded missImage s ∧ Fetch missImage (Int64.ofNat 0x1000) ∧ Boundary missImage ∧
      missImage.addr "missing" = none := by
  refine ⟨fun hL => ?_, ?_, Boundary.of_none (fun _ => rfl) (fun _ h => h) (miss_labels _), miss_labels _⟩
  · -- what `Loaded` asserts of the label the jump references
    have h := hL.labels jzMissing (by simp [missImage]) "missing" (by simp [jzMissing, Directive.usedLabels,
      Instr.usedLabels, Operation.usedLabels])
    simp [miss_labels] at h
  · unfold Fetch
    rw [miss_at]
    refine ⟨⟨jzMissing, by simp, ⟨_, rfl⟩, by decide⟩, fun d hd i _ => ?_, fun d hd hi => ?_, fun d hd => ?_⟩
    all_goals simp only [List.mem_singleton] at hd; subst hd
    · decide
    · exact absurd rfl (hi _)
    · simp [missImage, jzMissing]

/-! ### The canonical address space (twenty-fifth review) -/

/-- A raw image whose code `[2 ^ 47, 2 ^ 47 + 0x1000)`, at the first
non-canonical address of 48-bit mode, holds a one-byte NOP. -/
def highImage : Image where
  exe := ⟨Int64.ofNat (2 ^ 47), [nop1], fun _ => none⟩
  extArity := fun _ => none
  exported := fun _ => False
  envRet := "env"
  code := [(2 ^ 47, 2 ^ 47 + 0x1000)]
  guardLo := 0x10000
  stackLo := 0x11000
  top := 0x11000

theorem high_at : highImage.exe.directivesAtAddress (Int64.ofNat (2 ^ 47)) = [nop1] := by
  simp [highImage, Kraken.Executable.directivesAtAddress, Kraken.Executable.withAddresses, nop1]

/-- **Code at a non-canonical address is not loaded** (twenty-fifth
review). The NOP of `highImage` at `2 ^ 47` may be fetched (`Fetch`), and
the code range lies below `2 ^ 64`, but the hardware faults on a fetch
there, which the model does not: the image is not loaded
(`Loaded.canonical`; before the twenty-fifth review it was, as `Loaded`
bounded the code only by `2 ^ 64`). -/
theorem highCode_not_loaded (s : MachineState) :
    ¬ Loaded highImage s ∧ Fetch highImage (Int64.ofNat (2 ^ 47)) ∧ ∀ r ∈ highImage.code, r.2 < 2 ^ 64 := by
  refine ⟨fun hL => ?_, ?_, by decide⟩
  · -- what `Loaded` asserts of the code range
    have h := hL.canonical.1
    revert h
    simp [highImage]
  · unfold Fetch
    rw [high_at]
    refine ⟨⟨nop1, by simp, ⟨_, rfl⟩, by decide⟩, fun d hd i _ => ?_, fun d hd hi => ?_, fun d hd => ?_⟩
    all_goals simp only [List.mem_singleton] at hd; subst hd
    · decide
    · exact absurd rfl (hi _)
    · simp [highImage, nop1]

end Rev25

/-! ### The stack's alignment (milestone 3, integration round 3) -/

namespace StackAlign

/-- `highImage`'s bounds with the code in the canonical half and a stack
whose `top` is 8 bytes off a multiple of 16. -/
def topOffImage : Image := { highImage with code := [(0x1000, 0x2000)], top := 0x12008 }

/-- `stackLo` 8 bytes off a multiple of 16. -/
def loOffImage : Image := { highImage with code := [(0x1000, 0x2000)], stackLo := 0x11008, top := 0x12000 }

/-- **A stack whose top is not 16-byte aligned is not loaded**
(`Loaded.stackAlign`: the psABI's process-entry stack pointer and page
size). -/
theorem unaligned_stack_not_loaded (s : MachineState) : ¬ Loaded topOffImage s := fun hL => by
  have h := hL.stackAlign.2
  revert h; simp [topOffImage, highImage]

/-- **Nor is one whose lowest byte is not.** -/
theorem unaligned_stackLo_not_loaded (s : MachineState) : ¬ Loaded loOffImage s := fun hL => by
  have h := hL.stackAlign.1
  revert h; simp [loOffImage, highImage]

end StackAlign

end VerifiedCC.Spike.TargetTests
