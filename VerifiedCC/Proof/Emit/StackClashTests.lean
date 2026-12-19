/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.StackClash

/-!
# Tests of `StackProbed` (milestone 11, S1a)

`StackProbed` (`VerifiedCC/Target/StackProbed.lean`) is the criterion
`emit_stackProbed` proves of every code section `emit` produces from a
placement that keeps values out of `%rsp`, and `compileObj_stackProbed`
of every code section `compileObj` produces. These tests check the
listed cases of moving `%rsp` past the guard without an access, and
one-field witnesses for the clauses of `GrowStep`, `Probe`, `RspSafe`
and the register classifier `Instr.regWrites`:

* `growStep_guard_probed`, `growStep_over_guard`: a step of exactly
  `guardMin` bytes is probed, one of `guardMin + 1` is not;
* `grow_no_probe_end`, `grow_no_probe_mov`, `grow_label_probe`,
  `grow_quiet_probe`: a `sub rsp` with no next directive, with a next
  instruction that accesses no memory, or with a probe only after a
  label or a quiet instruction, is not probed;
* `grow_probe_off_top`: an access at `[rsp + 8]` is not a probe of the
  new top;
* `grow_probe_writes_rsp`, `grow_probe_load`, `grow_probe_locked`: a
  `pop` reads `[rsp]` but writes `%rsp`, a load from `[rsp]` is not the
  probe form the criterion selects, and a `lock`ed `cmp` is not a
  `Probe` (`Probe` requires no `lock` prefix; on hardware `lock cmp`
  raises `#UD`, while Kraken ignores the prefix);
* `grow_negative`, `grow_reg_src`, `grow_addr32`, `grow_esp`,
  `grow_locked`: a `sub rsp` with a negative immediate, a register
  source, a 32-bit address size, a 32-bit `%esp` destination or a
  `lock` prefix is not a `GrowStep`, even when the probe follows;
* `add_negative`: `add rsp, -8` grows the stack, so it is not safe;
* `mov_rsp`, `lea_rsp`, `push_rsp`, `pop_rsp`: any other write of
  `%rsp` is rejected, including `push` (a decrement by 8 the criterion
  does not admit; emission never pushes) and `pop`;
* `call_mem`, `call_notrack`: a `call` through memory (which may fault
  on its operand before its push) and a `notrack` one are rejected;
* the `Probe`, `RspSafe` and `Instr.regWrites` examples vary one field
  of an accepted form, and pin the classifier's footprints;
* `grow_large_steps`, `shrink_large_steps`: the emitter's `grow` of
  10000 bytes is three probed steps of 4096, 4096 and 1808 bytes, and
  its `shrink` of `2 ^ 31` bytes is two `add rsp, 2 ^ 30`.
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

theorem grow_label_probe : ¬ StackProbed [subRsp 8, .label "l", probeAt 0] :=
  not_probed 0 rfl (by decide) (by decide) (.inr fun p h => by cases h)

theorem grow_quiet_probe :
    ¬ StackProbed [subRsp 8, i64 (.mov (.reg (r64 .rax)) (.regOrMem (.reg (r64 .rbx)))), probeAt 0] :=
  not_probed 0 rfl (by decide) (by decide) (.inr fun p h => by cases h; decide)

theorem pop_rsp : ¬ StackProbed [i64 (.pop (.reg (r64 .rax)))] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

/-! ## One-field witnesses -/

/-- An instruction at address size `aw`, with or without `lock`. -/
def rI {w : Width} (op : Operation w) (aw : Width := .W64) (lock : Bool := false) : _root_.Instr :=
  .regular aw w op lock

def rsp64 : Reg .W64 := r64 .rsp

def sub8 : Operation .W64 := .sub (.reg rsp64) (.imm (.int64 8))

def probe0 : Operation .W8 := .cmp (.mem (atReg .rsp 0)) (.imm (.int64 0))

/-! ### `GrowStep`, in front of a valid probe -/

example : GrowStep (rI sub8) := by decide
example : GrowStep (rI (.sub (.reg rsp64) (.imm (.int64 0)))) := by decide

theorem grow_negative : ¬ StackProbed [.instr (rI (.sub (.reg rsp64) (.imm (.int64 (-8))))), probeAt 0] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem grow_reg_src :
    ¬ StackProbed [.instr (rI (.sub (.reg rsp64) (.regOrMem (.reg (r64 .rax))))), probeAt 0] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem grow_addr32 : ¬ StackProbed [.instr (rI sub8 (aw := .W32)), probeAt 0] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem grow_esp :
    ¬ StackProbed [.instr (rI (w := .W32) (.sub (.reg (.low .rsp .W32)) (.imm (.int64 8)))), probeAt 0] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem grow_locked : ¬ StackProbed [.instr (rI sub8 (lock := true)), probeAt 0] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

/-! ### `Probe` -/

example : Probe (rI probe0) := by decide
example : Probe (rI (w := .W64) (.cmp (.mem (atReg .rsp 0)) (.imm (.int64 0)))) := by decide
example : ¬ Probe (rI (w := .W8) (.cmp (.mem (atReg .rbp 0)) (.imm (.int64 0)))) := by decide
example : ¬ Probe (rI (w := .W8) (.cmp (.mem { atReg .rsp 0 with base := some .rip }) (.imm (.int64 0)))) := by
  decide
example : ¬ Probe (rI (w := .W8) (.cmp (.mem { atReg .rsp 0 with idx := some ⟨.rax, .W8⟩ })
    (.imm (.int64 0)))) := by decide
example : ¬ Probe (rI (w := .W8) (.cmp (.mem { atReg .rsp 0 with seg := some .fs }) (.imm (.int64 0)))) := by
  decide
example : ¬ Probe (rI probe0 (aw := .W32)) := by decide
example : ¬ Probe (rI probe0 (lock := true)) := by decide
example : ¬ Probe (rI (w := .W8) (.cmp (.mem (atReg .rsp 0)) (.regOrMem (.reg (.low .rax .W8))))) := by decide
example : ¬ Probe (rI (w := .W8) (.cmp (.mem (atReg .rsp 0)) (.regOrMem (.mem (atReg .rax 0))))) := by decide
example : ¬ Probe (rI (w := .W8) (.cmp (.reg (.low .rax .W8)) (.regOrMem (.mem (atReg .rsp 0))))) := by decide

/-! ### `RspSafe` -/

example : RspSafe (rI (.add (.reg rsp64) (.imm (.int64 0)))) := by decide
example : RspSafe (rI (w := .W64) (.call (.rel (.label "f")) false)) := by decide
example : RspSafe (rI (w := .W64) (.call (.reg (r64 .r10)) false)) := by decide
example : RspSafe (rI (w := .W64) .ret) := by decide
example : ¬ RspSafe (rI (.add (.reg rsp64) (.regOrMem (.reg (r64 .rax))))) := by decide
example : ¬ RspSafe (rI (w := .W32) (.add (.reg (.low .rsp .W32)) (.imm (.int64 8)))) := by decide
example : ¬ RspSafe (rI (.add (.reg rsp64) (.imm (.int64 8))) (aw := .W32)) := by decide
example : ¬ RspSafe (rI (.add (.reg rsp64) (.imm (.int64 8))) (lock := true)) := by decide
example : ¬ RspSafe (rI (w := .W64) .ret (lock := true)) := by decide
example : ¬ RspSafe (rI (w := .W64) .ret (aw := .W32)) := by decide
example : ¬ RspSafe (rI (w := .W32) .ret) := by decide
example : ¬ RspSafe (rI (w := .W64) (.call (.rel (.label "f")) false) (lock := true)) := by decide
example : ¬ RspSafe (rI (w := .W64) (.call (.reg (r64 .r10)) false) (lock := true)) := by decide
example : ¬ RspSafe (rI (w := .W64) (.call (.rel (.label "f")) true)) := by decide
example : ¬ RspSafe (rI (w := .W64) (.call (.reg (r64 .r10)) false) (aw := .W32)) := by decide

/-! ### `Instr.regWrites` -/

example : Instr.regWrites (rI (w := .W64) .ret) = [.rsp] := rfl
example : Instr.regWrites (rI (w := .W64) .leave) = [.rsp, .rbp] := rfl
example : Instr.regWrites (rI (.pop (.reg (r64 .rax)))) = [.rsp, .rax] := rfl
example : Instr.regWrites (rI (w := .W32) (.mov (.reg (.low .rsp .W32)) (.regOrMem (.reg (.low .rax .W32))))) =
    [.rsp] := rfl
example : Instr.regWrites (rI (w := .W8) (.mov (.reg (.low .rsp .W8)) (.imm (.int64 0)))) = [.rsp] := rfl
example : Instr.regWrites (rI (w := .W8) (.mov (.reg .ah) (.imm (.int64 1)))) = [.rax] := rfl
example : Instr.regWrites (rI (.xchg (.reg (r64 .rax)) rsp64)) = [.rsp, .rax] := rfl
example : Instr.regWrites (rI (.xchg (.reg rsp64) (r64 .rax))) = [.rax, .rsp] := rfl
example : Instr.regWrites (rI (.xadd (.reg (r64 .rax)) rsp64)) = [.rsp, .rax] := rfl
example : Instr.regWrites (rI (.xadd (.reg rsp64) (r64 .rax))) = [.rax, .rsp] := rfl
example : Instr.regWrites (rI (.cmpxchg (.reg rsp64) (r64 .rbx))) = [.rax, .rsp] := rfl
example : Instr.regWrites (rI (.imul (some (.reg rsp64)) (.reg (r64 .rax)) (.imm (.int64 3)))) = [.rsp] := rfl
example : Instr.regWrites (rI (.imul none (.reg rsp64) (.imm (.int64 3)))) = [.rsp] := rfl
example : Instr.regWrites (rI (.mulx rsp64 (r64 .rax) (.reg (r64 .rbx)))) = [.rsp, .rax] := rfl
example : Instr.regWrites (rI (.mulx (r64 .rax) rsp64 (.reg (r64 .rbx)))) = [.rax, .rsp] := rfl
example : Instr.regWrites (.avx .W64 .W128 (.movOut .W64 (.reg rsp64) (.xmm .mm0))) = [.rsp] := rfl
example : Instr.regWrites (.avx .W64 .W128 (.vmovOut .W64 (.reg rsp64) (.xmm .mm0))) = [.rsp] := rfl
example : Instr.regWrites (.avx .W64 .W128 (.cvttss2si .W64 rsp64 (.avx (.xmm .mm0)))) = [.rsp] := rfl
example : Instr.regWrites (.avx .W64 .W128 (.cvttsd2si .W64 rsp64 (.avx (.xmm .mm0)))) = [.rsp] := rfl
example : Instr.regWrites (rI (w := .W64) .cwd) = [.rdx] := rfl
example : Instr.regWrites (rI (w := .W8) (.movs false)) = [.rsi, .rdi] := rfl
example : Instr.regWrites (rI (w := .W8) (.movs true)) = [.rsi, .rdi, .rcx] := rfl
example : Instr.regWrites (rI (w := .W8) (.stos false)) = [.rdi] := rfl
example : Instr.regWrites (rI (w := .W8) (.stos true)) = [.rdi, .rcx] := rfl
example : Instr.regWrites (rI (w := .W8) (.mul (.reg (.low .rbx .W8)))) = [.rax] := rfl
example : Instr.regWrites (rI (w := .W8) (.imul1 (.reg (.low .rbx .W8)))) = [.rax] := rfl
example : Instr.regWrites (rI (w := .W8) (.div (.reg (.low .rbx .W8)))) = [.rax] := rfl
example : Instr.regWrites (rI (w := .W8) (.idiv (.reg (.low .rbx .W8)))) = [.rax] := rfl
example : Instr.regWrites (rI (.mul (.reg (r64 .rbx)))) = [.rax, .rdx] := rfl
example : Instr.regWrites (rI (.div (.reg (r64 .rbx)))) = [.rax, .rdx] := rfl

/-! ## The emitter's large frames -/

theorem grow_large_steps : grow 10000 = growStep 4096 ++ growStep 4096 ++ growStep 1808 := by
  rw [grow, dite_eq_right (by decide), grow, dite_eq_right (by decide), grow, dite_eq_left (by decide),
    ite_eq_right (by decide)]
  rfl

theorem shrink_large_steps :
    shrink (2 ^ 31) = [i64 (.add (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofNat (2 ^ 30))))),
      i64 (.add (.reg (r64 .rsp)) (.imm (.int64 (Int64.ofNat (2 ^ 30)))))] := by
  rw [shrink, dite_eq_right (by decide), shrink, dite_eq_left (by decide), ite_eq_right (by decide)]
  rfl

end VerifiedCC.Proof.Emit.StackClashTests
