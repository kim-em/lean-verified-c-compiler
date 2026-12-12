/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.CodegenProof.Simple

/-!
# Codegen proof: growing the stack

`grow n` (`sub rsp, n` and a one-byte probe at the new `rsp`): if the new
stack pointer stays at or above `stackLo`, the probe reads a mapped stack
byte and the code runs on; otherwise (the flat machine faults too) the
probe hits the unmapped guard, since `n` is at most the guard's size.
-/

set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

namespace VerifiedCC.Spike.CodegenProof

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Spike VerifiedCC.Spike.Codegen
open Kraken (WellFormedLayout Layout)

variable {I : Image} {ctl : List Ctl} {stk : Prop} {prog : Program} [l : WellFormedLayout prog]

theorem sub_toNat_of_le {x : BitVec 64} {n : Nat} (h : n ≤ x.toNat) : (x - BitVec.ofNat 64 n).toNat = x.toNat - n := by
  have := x.isLt
  have hn : (BitVec.ofNat 64 n).toNat = n := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [BitVec.toNat_sub_of_le (by rw [BitVec.le_def, hn]; exact h), hn]

theorem grow_reach (hG : Good I prog) {n k : Nat} {s : MachineState} {Q : MachineState → Prop}
    (hk : At prog k (grow n)) (hpc : s.pc = prog.toExecutable.addrOf k)
    (hn0 : 0 < n) (hn : n ≤ guardSize) (hgl : I.guardLo + guardSize ≤ I.stackLo)
    (hS : I.stackLo ≤ (s.data.regs.get64 .rsp).toNat)
    (hmap : ∀ a, I.stackLo ≤ a → a < (s.data.regs.get64 .rsp).toNat → (byte s.data.dmem a).isSome)
    (hgu : ∀ a, I.guardLo ≤ a → a < I.stackLo → byte s.data.dmem a = none)
    (htop : byte s.data.dmem (2 ^ 64 - 1) = none)
    (hQ : I.stackLo + n ≤ (s.data.regs.get64 .rsp).toNat → ∀ d : MachineData,
      d.regs = s.data.regs.set64 .rsp (s.data.regs.get64 .rsp - BitVec.ofNat 64 n) → d.dmem = s.data.dmem →
      d.df = s.data.df → Q ⟨d, prog.toExecutable.addrOf (k + 2)⟩) :
    Reach I ctl stk Q 2 s := by
  have h0 := hk.get (i := 0) rfl
  have h1 := hk.get (i := 1) rfl
  refine reach_subRsp hG h0 hpc fun d ⟨hd1, hd2, hd3⟩ => ?_
  have hS' : n ≤ (s.data.regs.get64 .rsp).toNat := by unfold guardSize at hn hgl; omega
  have hrsp : (d.regs.get64 .rsp).toNat = (s.data.regs.get64 .rsp).toNat - n := by
    rw [hd1, get64_set64, ite_t rfl, sub_toNat_of_le hS']
  by_cases hok : I.stackLo + n ≤ (s.data.regs.get64 .rsp).toNat
  · have hb := hmap ((s.data.regs.get64 .rsp).toNat - n) (by omega) (by omega)
    rw [← hd2, ← hrsp] at hb
    obtain ⟨b, hb⟩ := Option.isSome_iff_exists.mp hb
    refine reach_probe hG h1 rfl (bs := [b]) (mapM_range_of 1 [b] rfl fun i hi => ?_) fun st => .done ?_
    · have : i = 0 := by omega
      subst this; simpa using hb
    · exact hQ hok _ hd1 hd2 hd3
  · refine reach_probe_guard hG h1 rfl ?_ (by rw [hd2]; exact htop) ?_
    · rw [hd2, hrsp]; unfold guardSize at hn hgl; exact hgu _ (by omega) (by omega)
    · rw [hrsp]; unfold guardSize at hn hgl; omega

end VerifiedCC.Spike.CodegenProof
