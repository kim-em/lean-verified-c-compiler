/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsCallSpec
import VerifiedCC.Proof.CStep.Snap
import VerifiedCC.C.RevealSharedFacts

/-!
# Tests of specifications that observe the entry, memory and trace (#239)

`C.CallInTotal`'s `post` receives the entry (the trace before the call,
the arguments, the operations of the `callIn` and the memory before
them), the returned value, the memory after the return and the
invocation's trace.
`flag_observed` checks all of these but the arguments: `h`
(`return 7;`) meets a specification of the trace before the call (as
the contracts see it, `Mem.histView`: the entry's memory `flagMemR`
records the earlier return's mask, which keeps that return's snapshot,
`flagMemR_histView`), the call's operations (a write of 1 to the shared byte at 128), that byte
(`Mem.sharedView`) before
them (0) and after the return (1), the view at the last handoff before
the call (`CallEntry.last`: the earlier return's, where the byte is 0,
not the view after the return, where it is 1), and the invocation's
trace (only the matching `retOut`). `priv_post_after_return` checks that
`post` receives the memory after the return, not after the operations:
`h`'s return shares a private block, whose byte is then in the view
`post` sees, and a specification that asks for it to be out is
refused. (The entry and trace that `ends` and `trap` receive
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

/-- The entry's memory: `hMem2 flagBlk`, with the earlier return's mask
recorded (`Mem.recordRet`), as that return leaves it. -/
def flagMemR : Mem := (hMem2 flagBlk).recordRet

/-- The memory after the environment writes 1 at 128. -/
def flagSetR : Mem := flagMemR.update 1 (Mem.setBytes flagBlk 0 [.int 1])

/-- **The entry's trace, as the specification sees it, is the trace**
(`Mem.histView`): the earlier return's snapshot holds only the bytes
that return shared, which its mask keeps. -/
theorem flagMemR_histView : flagMemR.histView logF = logF := by
  simp [Mem.histView, flagMemR, Mem.recordRet, hMem2, logF, histViewOf, hCall, Proof.CStep.snapOf_restrict]

def opsF : List EnvOp := [.write 128 1]

def flagObs : CallSpec where
  pre _ := True
  post e r m tr := e.log = logF ∧ e.ops = opsF ∧
    e.mem.byte 128 0 ∧ e.last.byte 128 0 ∧ m.byte 128 1 ∧
    (∃ sn, tr = [.retOut r sn]) ∧ r = some seven
  ends _ _ := True
  trap _ _ := True

/-- The write's only outcome. -/
theorem flag_write_eq {A : Nat → Prop} {m₁} (h : flagMemR.EnvOps A opsF m₁) : m₁ = flagSetR := by
  cases h with
  | write hsa _ hrest =>
    cases hrest
    obtain ⟨hb, -, -, -, ha, hle, hlt⟩ := hsa
    rcases hMem2_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · cases ha; simp [hBlk, blk0] at hlt
    · cases ha; rfl

/-- Every block of `flagSetR` is alive, so its shared bytes need no
resolution at the return (`Mem.SharedResolved`). -/
theorem flagSetR_resolved : flagSetR.SharedResolved := by
  intro _ _ b _ _ blk _ hb hal
  by_cases h1 : b = 1
  · subst h1; simp [flagSetR, Mem.update] at hb; subst hb; simp [Mem.setBytes, flagBlk, blk0] at hal
  · have hb' : (hMem2 flagBlk).blocks b = some blk := by
      simpa [flagSetR, flagMemR, Mem.update, Mem.recordRet, h1] using hb
    rcases hMem2_block hb' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · simp [hBlk, blk0] at hal
    · simp [flagBlk, blk0] at hal

/-- **A specification of the entry, memory and trace holds of `h`**
(`CallInTotal.ret`: the entry's trace, operations and memory before
them, the memory after the return, and the invocation's trace ending
with the matching `retOut`). -/
theorem flag_observed : CallInTotal LH EnvSpec.any flagObs [] flagMemR logF 64 [] opsF 0 0 := by
  have hclosed : Mem.EnvClosed flagSetR := flagSet_closed
  have hT := h_total (log := logF) (stk := []) (m := flagMemR) (fa := 64) (args := []) (ops := opsF) (lo := 0) (top := 0) trivial
    flagMem_minv.recordRet (fun _ h => (flag_write_eq h) ▸ hclosed)
  refine { safe := hT.safe, noStuck := hT.noStuck, total := hT.total,
           halt := fun t c₀ l c h hst hin hc => (hT.halt t c₀ l c h hst hin hc).elim,
           trap := fun t c₀ l c h hst hin hc => (hT.trap t c₀ l c h hst hin hc).elim, ret := ?_ }
  intro t r sn c stk' m' h hd hc
  rcases h_cases (stk := []) trivial (fun _ h => (flag_write_eq h) ▸ hclosed) h with ⟨ht, -⟩ | ⟨m₁, hops, ⟨ht, -⟩ | ⟨sn', t', m₃, m₄, c₂, ht, hx, hrs, hc₂, hrest⟩⟩
  · simp at ht
  · simp at ht
  · obtain rfl := flag_write_eq hops
    cases t with
    | nil =>
      simp at ht
      obtain ⟨⟨rfl, rfl⟩, rfl⟩ := ht
      obtain rfl := expose_eq hclosed hx
      obtain rfl := hrs.eq_of_resolved flagSetR_resolved
      rcases wait_silent hrest rfl hc₂ with h' | h'
      · rw [hc] at h'; cases h'
        exact ⟨flagMemR_histView, rfl, ⟨1, flagBlk, 128, ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩, rfl⟩,
          ⟨1, flagBlk, 128, ⟨rfl, rfl, rfl, rfl, rfl, by decide, by decide⟩, rfl⟩,
          ⟨1, Mem.setBytes flagBlk 0 [.int 1], 128,
            ⟨by simp [flagSetR, Mem.update], rfl, rfl, rfl, rfl, by decide, by decide⟩, by simp [Mem.setBytes, Mem.intByte]⟩,
          ⟨Snapshot.restrict sn flagSetR.sharedMask,
            by simp [invView, logF, histViewOf, hCall, flagSetR, flagMemR, Mem.update, Mem.recordRet, hMem2]⟩, rfl⟩
      · rw [hc] at h'; cases h'
    | cons x t => obtain ⟨rfl, -⟩ := List.cons.inj ht; simp [invDepth] at hd

/-! ### `post` sees the memory after the return

`h` called from `hMem2 privBlk` with no operations: block 1 (at 128) is
private before the call, so its byte is not in the view after the
operations, and `h`'s return shares it (`expose_priv`), so the byte is in
the view after the return. -/

/-- `post` asks for the byte at 128 to be out of the view. -/
def privObs : CallSpec where
  pre _ := True
  post _ _ V _ := ∀ v, ¬ V.byte 128 v
  ends _ _ := True
  trap _ _ := True

/-- Before the return, the byte at 128 is not in the view. -/
theorem priv_entry_unseen (v : BitVec 8) : ¬ (hMem2 privBlk).sharedView.byte 128 v := by
  rintro ⟨b, blk, base, ⟨hb, -, -, hsh, ha, -, h2⟩, -⟩
  rcases hMem2_block hb with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp only [hBlk, blk0, Option.some.injEq] at ha h2; omega
  · simp [privBlk, blk0] at hsh

/-- **`post` receives the view after the return**, in which the byte is
0: `privObs`, which the view after the operations meets
(`priv_entry_unseen`), is refused. -/
theorem priv_post_after_return : ¬ CallInTotal LH EnvSpec.any privObs [] (hMem2 privBlk) [] 64 [] [] 0 0 := by
  intro hT
  have := hT.ret [] (some seven) _ _ [] _ (h_runs_from [] (hMem2_target _) .nil privMem_minv expose_priv (hMem2_update_placed rfl)) rfl rfl
  exact this 0 ⟨1, { privBlk with exposed := true, shared := true }, 128,
    ⟨by simp [Mem.recordRet, Mem.update], rfl, rfl, rfl, rfl, by decide, by decide⟩, by simp [Mem.intByte, privBlk, blk0]⟩

end VerifiedCC.C.SemTestsCallSpecObs
