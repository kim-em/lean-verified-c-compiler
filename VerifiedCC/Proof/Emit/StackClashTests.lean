/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.StackClash

/-!
# Tests of `StackProbed` (milestone 11, S1a)

`StackProbed` (`VerifiedCC/Target/StackProbed.lean`) is the criterion
`emit_stackProbed` proves of every emitted code section. These tests
check that it rejects each way of moving `%rsp` past the guard without
an access, so that a weakening of one of its clauses fails a named
test:

* `growStep_guard_probed`, `growStep_over_guard`: a step of exactly
  `guardMin` bytes is probed, one of `guardMin + 1` is not;
* `grow_no_probe_end`, `grow_no_probe_mov`: a `sub rsp` with no next
  directive, or with a next instruction that accesses no memory, is not
  probed;
* `grow_probe_off_top`: an access at `[rsp + 8]` is not a probe of the
  new top;
* `grow_probe_writes_rsp`, `grow_probe_load`, `grow_probe_locked`: a
  `pop` reads `[rsp]` but writes `%rsp`, a load from `[rsp]` is not the
  exact probe form, and a `lock`ed `cmp` faults (`#UD`) before its access,
  so none is a probe;
* `add_negative`: `add rsp, -8` grows the stack, so it is not safe;
* `mov_rsp`, `lea_rsp`, `push_rsp`: any other write of `%rsp` is
  rejected, including `push` (a decrement by 8 the criterion does not
  admit; emission never pushes);
* `call_mem`, `call_notrack`: a `call` through memory (which may fault
  on its operand before its push) and a `notrack` one are rejected;
* `grow_large_probed`, `shrink_large_probed`: the emitter's `grow` and
  `shrink` of a frame spanning several guard pages are probed.
-/

namespace VerifiedCC.Proof.Emit.StackClashTests
open VerifiedCC.Backend.X64 VerifiedCC.Proof.Emit VerifiedCC.Proof.Emit.StackClash
open VerifiedCC.Target.X64 (StackProbed RspSafe GrowStep Probe Instr.regWrites)

/-- A directive list is not `StackProbed` if some instruction writes
`%rsp`, is not `RspSafe`, and is not a `GrowStep` followed by a
`Probe`. -/
theorem not_probed {ds : List Directive} (n : Nat) {i : _root_.Instr}
    (hn : ds[n]? = some (.instr i)) (hw : Reg64.rsp ∈ Instr.regWrites i) (hs : ¬ RspSafe i)
    (hg : ¬ GrowStep i ∨ ∀ p, ds[n + 1]? = some (.instr p) → ¬ Probe p) : ¬ StackProbed ds := by
  intro h
  rcases h n i hn hw with h | ⟨h, p, hp, hq⟩
  · exact hs h
  · rcases hg with hg | hg
    · exact hg h
    · exact hg p hp hq

def subRsp (k : Int) : Directive := i64 (.sub (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofInt k))))

def probeAt (d : Int) : Directive := i64 (w := .W8) (.cmp (.mem (atReg .rsp d)) (.imm (.int64 0)))

theorem growStep_guard_probed : StackProbed (growStep 4096) := growStep_probed (by decide)

theorem growStep_over_guard : ¬ StackProbed (growStep 4097) :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem grow_no_probe_end : ¬ StackProbed [subRsp 8] :=
  not_probed 0 rfl (by decide) (by decide) (.inr fun _ h => nomatch h)

theorem grow_no_probe_mov : ¬ StackProbed [subRsp 8, i64 (.mov (.reg (r64 .rax)) (.regOrMem (.reg (r64 .rbx))))] :=
  not_probed 0 rfl (by decide) (by decide) (.inr fun p h => by cases h; decide)

theorem grow_probe_off_top : ¬ StackProbed [subRsp 8, probeAt 8] :=
  not_probed 0 rfl (by decide) (by decide) (.inr fun p h => by cases h; decide)

theorem grow_probe_writes_rsp : ¬ StackProbed [subRsp 8, i64 (.pop (.reg (r64 .rax)))] :=
  not_probed 0 rfl (by decide) (by decide) (.inr fun p h => by cases h; decide)

theorem grow_probe_load :
    ¬ StackProbed [subRsp 8, i64 (.mov (.reg (r64 .rax)) (.regOrMem (.mem (atReg .rsp 0))))] :=
  not_probed 0 rfl (by decide) (by decide) (.inr fun p h => by cases h; decide)

theorem grow_probe_locked :
    ¬ StackProbed [subRsp 8, .instr (.regular .W64 .W8 (.cmp (.mem (atReg .rsp 0)) (.imm (.int64 0))) true)] :=
  not_probed 0 rfl (by decide) (by decide) (.inr fun p h => by cases h; decide)

theorem grow_probe_ok : StackProbed [subRsp 8, probeAt 0] :=
  stackProbed_step (by decide) (by decide)

theorem add_negative : ¬ StackProbed [i64 (.add (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofInt (-8)))))] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem mov_rsp : ¬ StackProbed [i64 (.mov (.reg (r64 .rsp)) (.regOrMem (.reg (r64 .rax))))] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem lea_rsp : ¬ StackProbed [i64 (.lea (r64 .rsp) (atReg .rsp (-8)))] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem push_rsp : ¬ StackProbed [i64 (.push (.regOrMem (.reg (r64 .rax))))] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem call_mem : ¬ StackProbed [i64 (w := .W64) (.call (.mem (atReg .rax 0)) false)] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem call_notrack : ¬ StackProbed [i64 (w := .W64) (.call (.reg (r64 .rax)) true)] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem grow_large_probed : StackProbed (grow 10000) := grow_probed 10000

theorem shrink_large_probed : StackProbed (shrink (2 ^ 31)) := shrink_probed _

end VerifiedCC.Proof.Emit.StackClashTests
