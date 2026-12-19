/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.Emit.StackFrontier
import VerifiedCC.Proof.Emit.StackFrontierTests

/-!
# Tests of the stack frontier through its proof (milestone 11, S1b2)

On the image of `StackFrontierTests.lean`, in the domain, by
`frontier_of_probed`:

* `add_at_top`: from `%rsp = top = 2 ^ 47`, in the domain (the bound's
  equality), `add rsp, 16` succeeds, to `2 ^ 47 + 16`, above `stackLo`,
  and `StackFrontier` holds.
* `call_at_stackLo`: from `%rsp = stackLo`, `call r10` faults on its
  push (at `stackLo - 8`, in the guard): it has a step, every step is
  the permitted fault, and `StackFrontier` holds with no running
  successor.
* `frame_fits`: from `%rsp = stackLo + 4096`, `sub rsp, 4096` (a frame
  that fits, ending exactly at `stackLo`) succeeds to `%rsp = stackLo`,
  the frontier's first case and not the guard's.
* `sub_into_guard`: from `%rsp = stackLo + 8`, `sub rsp, 4096` succeeds
  into the guard, so the frontier's second case holds: the probe, the
  next instruction, has a step and faults in the guard on every step.
* `sub_to_guardLo`: the same from `%rsp = stackLo`, to `guardLo` exactly.
-/

set_option linter.unusedVariables false

namespace VerifiedCC.Proof.Emit.StackFrontierProofTests

open VerifiedCC.Target VerifiedCC.Target.X64 VerifiedCC.Proof.Emit VerifiedCC.Proof.Emit.StackFrontier
open VerifiedCC.Proof.Emit.StackFrontierTests

/-- `StackFrontier` at a state at an instruction of `prog`, in the
domain. -/
theorem frontier (k : Nat) (hk : k < 5) (rsp : BitVec 64) (hlo : 0x11000 ≤ rsp.toNat) (htop : rsp.toNat ≤ 2 ^ 47) :
    Open.StackFrontier img (st k rsp) [] [] := by
  have hm : prog[k]? = some (prog[k]'(by simp [prog]; omega)) := List.getElem?_eq_getElem _
  obtain ⟨i, hi⟩ : ∃ i, (prog[k]'(by simp [prog]; omega)).directive = .instr i := by
    match k, hk with
    | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ => exact ⟨_, rfl⟩
  exact frontier_of_probed codeAt prog_probed (by decide) hm hi (by simp [st, img, base]) canonical_empty
    (fun a _ _ => byte_empty a) (by rw [rsp_st]; exact hlo) (by rw [rsp_st]; exact htop)

/-- **The bound's equality**: from `%rsp = top = 2 ^ 47`, `add rsp, 16`
succeeds, to `2 ^ 47 + 16`, at or above `stackLo`, and `StackFrontier`
holds. -/
theorem add_at_top :
    (st 0 (2 ^ 47)).data.regs.rsp.toNat = img.base.top ∧
      (∃ s', Open.Step img (.run (st 0 (2 ^ 47)) [] []) none (.run s' [] []) ∧
        s'.data.regs.rsp.toNat = 2 ^ 47 + 16 ∧ img.base.stackLo ≤ s'.data.regs.rsp.toNat) ∧
      Open.StackFrontier img (st 0 (2 ^ 47)) [] [] := by
  refine ⟨by rw [rsp_st]; rfl, ?_, frontier 0 (by decide) _ (by decide) (by decide)⟩
  obtain ⟨s', hs, hr, -⟩ := add_step (2 ^ 47)
  refine ⟨s', hs, by rw [hr]; decide, by rw [hr]; decide⟩

/-- **A `call` from `%rsp = stackLo` faults on its push**: its push at
`stackLo - 8` is in the guard, so the step has no running successor:
it has a step, every step is the permitted fault (to `.fault`), and
`StackFrontier` holds. -/
theorem call_at_stackLo :
    (st 3 0x11000).data.regs.rsp.toNat = img.base.stackLo ∧
      (∃ l, Open.Step img (.run (st 3 0x11000) [] []) l .fault) ∧
      (∀ l t, Open.Step img (.run (st 3 0x11000) [] []) l t → t = .fault) ∧
      Open.StackFrontier img (st 3 0x11000) [] [] := by
  obtain ⟨h1, h2⟩ := only_fault (I := img) (ctl := []) (h := []) (ourAt 3 (by decide))
    (fun ⟨_, _, _, h, _⟩ => by cases h) (fetchAt 3 (by decide)) call_outs
  exact ⟨by rw [rsp_st]; rfl, h1, h2, frontier 3 (by decide) _ (by decide) (by decide)⟩

/-- **A frame that fits, ending exactly at `stackLo`**: from
`%rsp = stackLo + 4096`, `sub rsp, 4096` succeeds to `%rsp = stackLo`:
the frontier's first case, not the guard's. (The probe after it is not
run here: the memory is empty, so its read at `stackLo` would be
refused outside the guard; a fitting frame's bytes are mapped in a real
stack.) -/
theorem frame_fits :
    (∃ s', Open.Step img (.run (st 1 0x12000) [] []) none (.run s' [] []) ∧
      s'.data.regs.rsp.toNat = img.base.stackLo) ∧
      Open.StackFrontier img (st 1 0x12000) [] [] := by
  obtain ⟨s', hs, hr, -⟩ := sub_step 0x12000
  exact ⟨⟨s', hs, by rw [hr]; rfl⟩, frontier 1 (by decide) _ (by decide) (by decide)⟩

/-- **Into the guard**: from `%rsp = stackLo + 8`, `sub rsp, 4096`
succeeds to `%rsp = stackLo - 4088`, in the guard, so the frontier's
second case holds: the next instruction is the probe (directive 2), ours,
has a step, and faults in the guard on every step. -/
theorem sub_into_guard :
    ∃ s', Open.Step img (.run (st 1 0x11008) [] []) none (.run s' [] []) ∧
      s'.data.regs.rsp.toNat = 0x10008 ∧ s'.pc = exe.addrOf 2 ∧ Open.OurCode img s'.pc ∧
      (∃ l, Open.Step img (.run s' [] []) l .fault) ∧
      ∀ l t, Open.Step img (.run s' [] []) l t → t = .fault := by
  obtain ⟨s', hs, hr, hpc⟩ := sub_step 0x11008
  have h8 : s'.data.regs.rsp.toNat = 0x10008 := by rw [hr]; rfl
  rcases frontier 1 (by decide) _ (by decide) (by decide) _ _ _ _ hs with h | ⟨-, -, ho, he, ha⟩
  · simp only [img, base, h8] at h; omega
  · exact ⟨s', hs, h8, hpc, ho, he, ha⟩

/-- **To the guard's lower end**: from `%rsp = stackLo`, `sub rsp, 4096`
succeeds to `%rsp = guardLo` exactly, so the frontier's second case
holds there, at the probe (directive 2). -/
theorem sub_to_guardLo :
    ∃ s', Open.Step img (.run (st 1 0x11000) [] []) none (.run s' [] []) ∧
      s'.data.regs.rsp.toNat = img.base.guardLo ∧ s'.pc = exe.addrOf 2 ∧ Open.OurCode img s'.pc ∧
      (∃ l, Open.Step img (.run s' [] []) l .fault) ∧
      ∀ l t, Open.Step img (.run s' [] []) l t → t = .fault := by
  obtain ⟨s', hs, hr, hpc⟩ := sub_step 0x11000
  have h8 : s'.data.regs.rsp.toNat = 0x10000 := by rw [hr]; rfl
  rcases frontier 1 (by decide) _ (by decide) (by decide) _ _ _ _ hs with h | ⟨-, -, ho, he, ha⟩
  · simp only [img, base, h8] at h; omega
  · exact ⟨s', hs, h8, hpc, ho, he, ha⟩

end VerifiedCC.Proof.Emit.StackFrontierProofTests
