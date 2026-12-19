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
of every code section `compileObj` produces. These named tests check the criterion's accepted and rejected forms:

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
* `grow_negative`, `grow_reg_src`, `grow_mem_src`, `grow_addr32`,
  `grow_esp`, `grow_locked`: a `sub rsp` with a negative immediate, a
  register or memory source, a 32-bit address size, a 32-bit `%esp`
  destination or a `lock` prefix is not a `GrowStep`, even when the
  probe follows;
* `add_negative`: `add rsp, -8` grows the stack, so it is not safe;
* `mov_rsp`, `lea_rsp`, `push_rsp`, `pop_rsp`: any other write of
  `%rsp` is rejected, including `push` (a decrement by 8 the criterion
  does not admit; emission never pushes) and `pop`;
* `call_mem`, `call_notrack`: a `call` through memory (which may fault
  on its operand before its push) and a `notrack` one are rejected;
* `growStep_*`, `probe_*`, `rspSafe_*`: one-field witnesses for
  `GrowStep`, `Probe` and `RspSafe`, each varying one field of an
  accepted form (`growStep_guardMin` states the boundary directly);
* `regWrites_*`: the classifier's exact footprints: `%rsp` and its
  aliases, the high-byte registers, memory destinations and the
  implicit writers;
* `grow_*` and `shrink_*` with `zero`, `limit`, `limit_succ` and
  `large_steps`: the emitter's `grow` and `shrink` at 0, at the step
  limit, one past it and across several steps, against explicitly
  written instructions.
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

def add8 : Operation .W64 := .add (.reg rsp64) (.imm (.int64 8))

def probe0 : Operation .W8 := .cmp (.mem (atReg .rsp 0)) (.imm (.int64 0))

def callRel : Operation .W64 := .call (.rel (.label "f")) false

def callR10 : Operation .W64 := .call (.reg (r64 .r10)) false

/-! ### `GrowStep` -/

theorem growStep_sub8 : GrowStep (rI sub8) := by decide
theorem growStep_zero : GrowStep (rI (.sub (.reg rsp64) (.imm (.int64 0)))) := by decide
theorem growStep_guardMin : GrowStep (rI (.sub (.reg rsp64) (.imm (.int64 4096)))) := by decide
theorem growStep_not_guardMin_succ : ¬ GrowStep (rI (.sub (.reg rsp64) (.imm (.int64 4097)))) := by
  decide
theorem growStep_not_rax : ¬ GrowStep (rI (.sub (.reg (r64 .rax)) (.imm (.int64 8)))) := by decide
theorem growStep_not_mem_dst :
    ¬ GrowStep (rI (w := .W64) (.sub (.mem (atReg .rsp 0)) (.imm (.int64 8)))) := by
  decide

theorem grow_negative : ¬ StackProbed [.instr (rI (.sub (.reg rsp64) (.imm (.int64 (-8))))), probeAt 0] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem grow_reg_src :
    ¬ StackProbed [.instr (rI (.sub (.reg rsp64) (.regOrMem (.reg (r64 .rax))))), probeAt 0] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem grow_mem_src :
    ¬ StackProbed [.instr (rI (.sub (.reg rsp64) (.regOrMem (.mem (atReg .rax 0))))), probeAt 0] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem grow_addr32 : ¬ StackProbed [.instr (rI sub8 (aw := .W32)), probeAt 0] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem grow_esp :
    ¬ StackProbed [.instr (rI (w := .W32) (.sub (.reg (.low .rsp .W32)) (.imm (.int64 8)))), probeAt 0] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

theorem grow_locked : ¬ StackProbed [.instr (rI sub8 (lock := true)), probeAt 0] :=
  not_probed 0 rfl (by decide) (by decide) (.inl (by decide))

/-! ### `Probe` -/

theorem probe_w8 : Probe (rI probe0) := by decide
theorem probe_w16 : Probe (rI (w := .W16) (.cmp (.mem (atReg .rsp 0)) (.imm (.int64 7)))) := by decide
theorem probe_w32 : Probe (rI (w := .W32) (.cmp (.mem (atReg .rsp 0)) (.imm (.int64 0)))) := by decide
theorem probe_w64 : Probe (rI (w := .W64) (.cmp (.mem (atReg .rsp 0)) (.imm (.int64 0)))) := by decide
theorem probe_not_rbp : ¬ Probe (rI (w := .W8) (.cmp (.mem (atReg .rbp 0)) (.imm (.int64 0)))) := by
  decide
theorem probe_not_rip :
    ¬ Probe (rI (w := .W8) (.cmp (.mem { atReg .rsp 0 with base := some .rip }) (.imm (.int64 0)))) := by
  decide
theorem probe_not_nobase :
    ¬ Probe (rI (w := .W8) (.cmp (.mem { atReg .rsp 0 with base := none }) (.imm (.int64 0)))) := by
  decide
theorem probe_not_idx : ¬ Probe (rI (w := .W8) (.cmp (.mem { atReg .rsp 0 with idx := some ⟨.rax, .W8⟩ })
    (.imm (.int64 0)))) := by decide
theorem probe_not_seg :
    ¬ Probe (rI (w := .W8) (.cmp (.mem { atReg .rsp 0 with seg := some .fs }) (.imm (.int64 0)))) := by
  decide
theorem probe_not_addr32 : ¬ Probe (rI probe0 (aw := .W32)) := by decide
theorem probe_not_locked : ¬ Probe (rI probe0 (lock := true)) := by decide
theorem probe_not_reg_src :
    ¬ Probe (rI (w := .W8) (.cmp (.mem (atReg .rsp 0)) (.regOrMem (.reg (.low .rax .W8))))) := by decide
theorem probe_not_mem_src :
    ¬ Probe (rI (w := .W8) (.cmp (.mem (atReg .rsp 0)) (.regOrMem (.mem (atReg .rax 0))))) := by decide
theorem probe_not_reg_dst : ¬ Probe (rI (w := .W8) (.cmp (.reg (.low .rax .W8)) (.imm (.int64 0)))) := by
  decide
theorem probe_not_reversed :
    ¬ Probe (rI (w := .W8) (.cmp (.reg (.low .rax .W8)) (.regOrMem (.mem (atReg .rsp 0))))) := by decide

/-! ### `RspSafe` -/

theorem rspSafe_add0 : RspSafe (rI (.add (.reg rsp64) (.imm (.int64 0)))) := by decide
theorem rspSafe_callRel : RspSafe (rI callRel) := by decide
theorem rspSafe_callReg : RspSafe (rI callR10) := by decide
theorem rspSafe_ret : RspSafe (rI (w := .W64) .ret) := by decide
theorem rspSafe_not_add_reg_src : ¬ RspSafe (rI (.add (.reg rsp64) (.regOrMem (.reg (r64 .rax))))) := by
  decide
theorem rspSafe_not_add_mem_src :
    ¬ RspSafe (rI (.add (.reg rsp64) (.regOrMem (.mem (atReg .rax 0))))) := by decide
theorem rspSafe_not_add_rax : ¬ RspSafe (rI (.add (.reg (r64 .rax)) (.imm (.int64 8)))) := by decide
theorem rspSafe_not_add_mem_dst :
    ¬ RspSafe (rI (w := .W64) (.add (.mem (atReg .rsp 0)) (.imm (.int64 8)))) := by
  decide
theorem rspSafe_not_add_esp :
    ¬ RspSafe (rI (w := .W32) (.add (.reg (.low .rsp .W32)) (.imm (.int64 8)))) := by decide
theorem rspSafe_not_add_addr32 : ¬ RspSafe (rI add8 (aw := .W32)) := by decide
theorem rspSafe_not_add_locked : ¬ RspSafe (rI add8 (lock := true)) := by decide
theorem rspSafe_not_ret_locked : ¬ RspSafe (rI (w := .W64) .ret (lock := true)) := by decide
theorem rspSafe_not_ret_addr32 : ¬ RspSafe (rI (w := .W64) .ret (aw := .W32)) := by decide
theorem rspSafe_not_ret_op32 : ¬ RspSafe (rI (w := .W32) .ret) := by decide
theorem rspSafe_not_callRel_locked : ¬ RspSafe (rI callRel (lock := true)) := by decide
theorem rspSafe_not_callReg_locked : ¬ RspSafe (rI callR10 (lock := true)) := by decide
theorem rspSafe_not_callRel_notrack : ¬ RspSafe (rI (w := .W64) (.call (.rel (.label "f")) true)) := by
  decide
theorem rspSafe_not_callRel_addr32 : ¬ RspSafe (rI callRel (aw := .W32)) := by decide
theorem rspSafe_not_callReg_addr32 : ¬ RspSafe (rI callR10 (aw := .W32)) := by decide
theorem rspSafe_not_callRel_op32 : ¬ RspSafe (rI (w := .W32) (.call (.rel (.label "f")) false)) := by
  decide
theorem rspSafe_not_callReg_op32 : ¬ RspSafe (rI (w := .W32) (.call (.reg (r64 .r10)) false)) := by
  decide

/-! ### `Instr.regWrites` -/

theorem regWrites_ret : Instr.regWrites (rI (w := .W64) .ret) = [.rsp] := rfl
theorem regWrites_leave : Instr.regWrites (rI (w := .W64) .leave) = [.rsp, .rbp] := rfl
theorem regWrites_pop : Instr.regWrites (rI (.pop (.reg (r64 .rax)))) = [.rsp, .rax] := rfl
theorem regWrites_pop_mem : Instr.regWrites (rI (w := .W64) (.pop (.mem (atReg .rax 0)))) = [.rsp] := rfl
theorem regWrites_esp :
    Instr.regWrites (rI (w := .W32) (.mov (.reg (.low .rsp .W32)) (.regOrMem (.reg (.low .rax .W32))))) =
      [.rsp] := rfl
theorem regWrites_sp :
    Instr.regWrites (rI (w := .W16) (.mov (.reg (.low .rsp .W16)) (.imm (.int64 0)))) = [.rsp] := rfl
theorem regWrites_spl :
    Instr.regWrites (rI (w := .W8) (.mov (.reg (.low .rsp .W8)) (.imm (.int64 0)))) = [.rsp] := rfl
theorem regWrites_ah : Instr.regWrites (rI (w := .W8) (.mov (.reg .ah) (.imm (.int64 1)))) = [.rax] := rfl
theorem regWrites_bh : Instr.regWrites (rI (w := .W8) (.mov (.reg .bh) (.imm (.int64 1)))) = [.rbx] := rfl
theorem regWrites_ch : Instr.regWrites (rI (w := .W8) (.mov (.reg .ch) (.imm (.int64 1)))) = [.rcx] := rfl
theorem regWrites_dh : Instr.regWrites (rI (w := .W8) (.mov (.reg .dh) (.imm (.int64 1)))) = [.rdx] := rfl
theorem regWrites_cmp_rsp :
    Instr.regWrites (rI (.cmp (.reg rsp64) (.regOrMem (.mem (atReg .rsp 0))))) = [] := rfl
theorem regWrites_bt_rsp : Instr.regWrites (rI (.bt (.reg rsp64) (.imm (.int64 3)))) = [] := rfl
theorem regWrites_xchg_src : Instr.regWrites (rI (.xchg (.reg (r64 .rax)) rsp64)) = [.rsp, .rax] := rfl
theorem regWrites_xchg_dst : Instr.regWrites (rI (.xchg (.reg rsp64) (r64 .rax))) = [.rax, .rsp] := rfl
theorem regWrites_xchg_mem : Instr.regWrites (rI (.xchg (.mem (atReg .rsp 0)) rsp64)) = [.rsp] := rfl
theorem regWrites_xadd_src : Instr.regWrites (rI (.xadd (.reg (r64 .rax)) rsp64)) = [.rsp, .rax] := rfl
theorem regWrites_xadd_dst : Instr.regWrites (rI (.xadd (.reg rsp64) (r64 .rax))) = [.rax, .rsp] := rfl
theorem regWrites_xadd_mem : Instr.regWrites (rI (.xadd (.mem (atReg .rsp 0)) rsp64)) = [.rsp] := rfl
theorem regWrites_cmpxchg : Instr.regWrites (rI (.cmpxchg (.reg rsp64) (r64 .rbx))) = [.rax, .rsp] := rfl
theorem regWrites_cmpxchg_mem :
    Instr.regWrites (rI (.cmpxchg (.mem (atReg .rsp 0)) (r64 .rbx))) = [.rax] := rfl
theorem regWrites_imul_dst :
    Instr.regWrites (rI (.imul (some (.reg rsp64)) (.reg (r64 .rax)) (.imm (.int64 3)))) = [.rsp] := rfl
theorem regWrites_imul_src :
    Instr.regWrites (rI (.imul none (.reg rsp64) (.imm (.int64 3)))) = [.rsp] := rfl
theorem regWrites_mulx_hi :
    Instr.regWrites (rI (.mulx rsp64 (r64 .rax) (.reg (r64 .rbx)))) = [.rsp, .rax] := rfl
theorem regWrites_mulx_lo :
    Instr.regWrites (rI (.mulx (r64 .rax) rsp64 (.reg (r64 .rbx)))) = [.rax, .rsp] := rfl
theorem regWrites_movOut :
    Instr.regWrites (.avx .W64 .W128 (.movOut .W64 (.reg rsp64) (.xmm .mm0))) = [.rsp] := rfl
theorem regWrites_movOut_mem :
    Instr.regWrites (.avx .W64 .W128 (.movOut .W64 (.mem (atReg .rsp 0)) (.xmm .mm0))) = [] := rfl
theorem regWrites_vmovOut :
    Instr.regWrites (.avx .W64 .W128 (.vmovOut .W64 (.reg rsp64) (.xmm .mm0))) = [.rsp] := rfl
theorem regWrites_vmovOut_mem :
    Instr.regWrites (.avx .W64 .W128 (.vmovOut .W64 (.mem (atReg .rsp 0)) (.xmm .mm0))) = [] := rfl
theorem regWrites_cvttss2si :
    Instr.regWrites (.avx .W64 .W128 (.cvttss2si .W64 rsp64 (.avx (.xmm .mm0)))) = [.rsp] := rfl
theorem regWrites_cvttsd2si :
    Instr.regWrites (.avx .W64 .W128 (.cvttsd2si .W64 rsp64 (.avx (.xmm .mm0)))) = [.rsp] := rfl
theorem regWrites_cbw : Instr.regWrites (rI (w := .W64) .cbw) = [.rax] := rfl
theorem regWrites_cwd : Instr.regWrites (rI (w := .W64) .cwd) = [.rdx] := rfl
theorem regWrites_cmpxchg16b :
    Instr.regWrites (rI (w := .W64) (.cmpxchg16b (atReg .rsp 0))) = [.rax, .rdx] := rfl
theorem regWrites_movs : Instr.regWrites (rI (w := .W8) (.movs false)) = [.rsi, .rdi] := rfl
theorem regWrites_rep_movs : Instr.regWrites (rI (w := .W8) (.movs true)) = [.rsi, .rdi, .rcx] := rfl
theorem regWrites_stos : Instr.regWrites (rI (w := .W8) (.stos false)) = [.rdi] := rfl
theorem regWrites_rep_stos : Instr.regWrites (rI (w := .W8) (.stos true)) = [.rdi, .rcx] := rfl
theorem regWrites_mul8 : Instr.regWrites (rI (w := .W8) (.mul (.reg (.low .rbx .W8)))) = [.rax] := rfl
theorem regWrites_imul1_8 : Instr.regWrites (rI (w := .W8) (.imul1 (.reg (.low .rbx .W8)))) = [.rax] := rfl
theorem regWrites_div8 : Instr.regWrites (rI (w := .W8) (.div (.reg (.low .rbx .W8)))) = [.rax] := rfl
theorem regWrites_idiv8 : Instr.regWrites (rI (w := .W8) (.idiv (.reg (.low .rbx .W8)))) = [.rax] := rfl
theorem regWrites_mul64 : Instr.regWrites (rI (.mul (.reg (r64 .rbx)))) = [.rax, .rdx] := rfl
theorem regWrites_imul1_64 : Instr.regWrites (rI (.imul1 (.reg (r64 .rbx)))) = [.rax, .rdx] := rfl
theorem regWrites_div64 : Instr.regWrites (rI (.div (.reg (r64 .rbx)))) = [.rax, .rdx] := rfl
theorem regWrites_idiv64 : Instr.regWrites (rI (.idiv (.reg (r64 .rbx)))) = [.rax, .rdx] := rfl

/-! ## The emitter's frames, against explicit instructions -/

/-- `sub rsp, k` as an explicit instruction. -/
def subI (k : Int64) : Directive :=
  .instr (.regular .W64 .W64 (.sub (.reg (.low .rsp .W64)) (.imm (.int64 k))) false)

/-- `cmp byte [rsp], 0` as an explicit instruction. -/
def probeI : Directive :=
  .instr (.regular .W64 .W8 (.cmp (.mem { base := some (.reg .rsp), idx := none, disp := .int64 0 })
    (.imm (.int64 0))) false)

/-- `add rsp, k` as an explicit instruction. -/
def addI (k : Int64) : Directive :=
  .instr (.regular .W64 .W64 (.add (.reg (.low .rsp .W64)) (.imm (.int64 k))) false)

theorem grow_zero : grow 0 = [] := by
  rw [grow, dite_eq_left (by decide), ite_eq_left (by decide)]

theorem grow_limit : grow 4096 = [subI 4096, probeI] := by
  rw [grow, dite_eq_left (by decide), ite_eq_right (by decide)]
  rfl

theorem grow_limit_succ : grow 4097 = [subI 4096, probeI, subI 1, probeI] := by
  rw [grow, dite_eq_right (by decide), grow, dite_eq_left (by decide), ite_eq_right (by decide)]
  rfl

theorem grow_large_steps :
    grow 10000 = [subI 4096, probeI, subI 4096, probeI, subI 1808, probeI] := by
  rw [grow, dite_eq_right (by decide), grow, dite_eq_right (by decide), grow, dite_eq_left (by decide),
    ite_eq_right (by decide)]
  rfl

theorem shrink_zero : shrink 0 = [] := by
  rw [shrink, dite_eq_left (by decide), ite_eq_left (by decide)]

theorem shrink_limit : shrink (2 ^ 30) = [addI (Int64.ofNat (2 ^ 30))] := by
  rw [shrink, dite_eq_left (by decide), ite_eq_right (by decide)]
  rfl

theorem shrink_limit_succ : shrink (2 ^ 30 + 1) = [addI (Int64.ofNat (2 ^ 30)), addI 1] := by
  rw [shrink, dite_eq_right (by decide), shrink, dite_eq_left (by decide), ite_eq_right (by decide)]
  rfl

theorem shrink_large_steps :
    shrink (2 ^ 31) = [addI (Int64.ofNat (2 ^ 30)), addI (Int64.ofNat (2 ^ 30))] := by
  rw [shrink, dite_eq_right (by decide), shrink, dite_eq_left (by decide), ite_eq_right (by decide)]
  rfl

end VerifiedCC.Proof.Emit.StackClashTests
