/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsCallSpec
import VerifiedCC.Proof.CStep.Snap

/-!
# Tests of specifications that observe the entry, memory and trace (#239)

`C.CallInTotal`'s `post` receives the entry (the trace before the call,
the arguments, the operations of the `callIn` and the memory before
them), the returned value, the memory after the return and the
invocation's trace.
`flag_observed` checks all of these but the arguments: `h`
(`return 7;`) meets a specification of the trace before the call, the
call's operations (a write of 1 to the shared byte at 128), that byte
(`Mem.sharedView`) before
them (0) and after the return (1), and the invocation's trace (only the
matching `retOut`). (The entry and trace that `ends` and `trap` receive
are checked by `SemTestsCallSpecCb.pq_nested`.)

It uses `SemTestsCallSpec`'s proof of `h` (`h_total`), which no
mutation of these inputs breaks (docs/design/MUTATIONS.md, *Milestone
14: function specifications*).
-/

namespace VerifiedCC.C.SemTestsCallSpecObs

open LeanCFrontend LeanCFrontend.Ast VerifiedCC.Sem
open VerifiedCC.C.SemTests VerifiedCC.C.SemTestsR2 VerifiedCC.C.SemTestsCallSpec

/-! ### A specification of the entry, memory and trace

`h` (`return 7;`), called after an earlier call of it returned (a
non-empty trace before the call), with an operation that writes 1 to
block 1's byte at 128 bundled with the call in. Its specification sees
the trace before the call, the operations, the shared byte at 128
(`Mem.sharedView`, by address) before them (0, in
the entry's memory) and after the return (1), and the invocation's trace
(only the return of 7). -/

noncomputable def logF : List Event := [hCall, .retOut (some seven) (Proof.CStep.snapOf (hMem2 flagBlk))]

/-- The earlier return's snapshot is one of the entry's memory. -/
theorem logF_snap : (hMem2 flagBlk).SnapOK (Proof.CStep.snapOf (hMem2 flagBlk)) :=
  Proof.CStep.snapOK_snapOf flagMem_minv

def opsF : List EnvOp := [.write 128 1]

def flagObs : CallSpec where
  pre _ := True
  post e r m tr := e.log = logF ∧ e.ops = opsF ∧
    e.mem.byte 128 0 ∧ m.byte 128 1 ∧
    (∃ sn, tr = [.retOut r sn]) ∧ r = some seven
  ends _ _ := True
  trap _ _ := True

/-- The write's only outcome. -/
theorem flag_write_eq {m₁} (h : (hMem2 flagBlk).EnvOps EnvSpec.any.imageArea opsF m₁) : m₁ = flagSet := by
  cases h with
  | write hsa _ hrest =>
    cases hrest
    obtain ⟨hb, -, -, -, ha, hle, hlt⟩ := hsa
    rcases hMem2_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases ha; simp [hBlk, blk0] at hlt
    · cases ha; rfl

/-- **A specification of the entry, memory and trace holds of `h`**
(`CallInTotal.ret`: the entry's trace, operations and memory before
them, the memory after the return, and the invocation's trace ending
with the matching `retOut`). -/
theorem flag_observed : CallInTotal LH EnvSpec.any flagObs [] (hMem2 flagBlk) logF 64 [] opsF 0 0 := by
  have hT := h_total (log := logF) (stk := []) (m := hMem2 flagBlk) (fa := 64) (args := []) (ops := opsF) (lo := 0) (top := 0) trivial flagMem_minv
    (fun _ h => (flag_write_eq h) ▸ flagSet_closed)
  refine { safe := hT.safe, noStuck := hT.noStuck, total := hT.total,
           halt := fun t c h hin hc => (hT.halt t c h hin hc).elim,
           trap := fun t c h hin hc => (hT.trap t c h hin hc).elim, ret := ?_ }
  intro t r sn c stk' m' h hd hc
  rcases h_cases (stk := []) trivial (fun _ h => (flag_write_eq h) ▸ flagSet_closed) h with ⟨ht, -⟩ | ⟨m₁, hops, ⟨ht, -⟩ | ⟨sn', t', m₃, c₂, ht, hx, hc₂, hrest⟩⟩
  · simp at ht
  · simp at ht
  · obtain rfl := flag_write_eq hops
    cases t with
    | nil =>
      simp at ht
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ht
      rw [expose_eq flagSet_closed hx] at hc₂
      rcases wait_silent hrest rfl hc₂ with h' | h'
      · rw [hc] at h'; cases h'
        exact ⟨rfl, rfl, ⟨1, flagBlk, 128, ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩, rfl⟩,
          ⟨1, Mem.setBytes flagBlk 0 [.int 1], 128,
            ⟨by simp [flagSet, Mem.update], rfl, rfl, rfl, rfl, by decide, by decide⟩, by simp [Mem.setBytes, Mem.intByte]⟩,
          ⟨_, rfl⟩, rfl⟩
      · rw [hc] at h'; cases h'
    | cons x t => obtain ⟨rfl, -⟩ := List.cons.inj ht; simp [invDepth] at hd

end VerifiedCC.C.SemTestsCallSpecObs
