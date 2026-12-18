/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.C.SemTestsCallSpec

/-!
# Tests of specifications that observe the entry, memory and trace (#239)

`C.CallInTotal`'s `post`, `ends` and `trap` receive the entry (the trace
before the call, the arguments, the operations of the `callIn` and the
memory before them) and the invocation's trace, and `post` the memory
after the return too. The tests here use each of them:

* `flag_observed`: `h` (`return 7;`) meets a specification of the trace
  before the call, the call's operations (a write of 1 to block 1's
  byte), the byte before them (0) and after the return (1), and the
  invocation's trace (only the matching `retOut`);
* `x_ends_rejected`, `x_trap_rejected`: specifications whose `ends` and
  `trap` rule out one trace each reject `x`'s process end and trap
  after its block.

They use `SemTestsCallSpec`'s proof of `h` (`h_total`), which no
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
the trace before the call, the operations, the byte before them (0, in
the entry's memory) and after the return (1), and the invocation's trace
(only the return of 7). -/

def logF : List Event := [hCall, .retOut (some seven)]

def opsF : List EnvOp := [.write 128 1]

def flagObs : CallSpec where
  pre _ := True
  post e r m tr := e.log = logF ∧ e.ops = opsF ∧
    (∃ b₀ b₁, e.mem.blocks 1 = some b₀ ∧ m.blocks 1 = some b₁ ∧ b₀.contents 0 = .int 0 ∧ b₁.contents 0 = .int 1) ∧
    tr = [.retOut r] ∧ r = some seven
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
theorem flag_observed : CallInTotal LH EnvSpec.any flagObs [] (hMem2 flagBlk) logF 64 [] opsF := by
  have hT := h_total (log := logF) (stk := []) (m := hMem2 flagBlk) (fa := 64) (args := []) (ops := opsF) trivial
    (fun _ h => (flag_write_eq h) ▸ flagSet_closed)
  refine { safe := hT.safe, noStuck := hT.noStuck, total := hT.total,
           halt := fun t c h hin hc => (hT.halt t c h hin hc).elim,
           trap := fun t c h hin hc => (hT.trap t c h hin hc).elim, ret := ?_ }
  intro t r c stk' m' h hd hc
  rcases h_cases (stk := []) trivial h with ⟨ht, -⟩ | ⟨m₁, hops, ⟨ht, -⟩ | ⟨t', m₃, c₂, ht, hx, hc₂, hrest⟩⟩
  · simp at ht
  · simp at ht
  · obtain rfl := flag_write_eq hops
    cases t with
    | nil =>
      simp at ht
      obtain ⟨rfl, rfl⟩ := ht
      rw [expose_eq flagSet_closed hx] at hc₂
      rcases wait_silent hrest rfl hc₂ with h' | h'
      · rw [hc] at h'; cases h'
        exact ⟨rfl, rfl, ⟨_, Mem.setBytes flagBlk 0 [.int 1], rfl, by simp [flagSet, Mem.update, Mem.envView], rfl,
          by simp [Mem.setBytes]⟩, rfl, rfl⟩
      · rw [hc] at h'; cases h'
    | cons x t => obtain ⟨rfl, -⟩ := List.cons.inj ht; simp [invDepth] at hd

/-! ### Process ends and traps that inspect the trace

`x` (`asm ("");`, then falling off its end): the specifications rule out
one trace each, and allow every other outcome. -/

/-- No process end right after the block. -/
def xEndsSpec : CallSpec where
  pre _ := True
  post _ _ _ _ := True
  ends _ tr := tr ≠ [.asm xInfo [], .exit 0 []]
  trap _ _ := True

/-- **A process end is checked with its trace** (`CallInTotal.halt`). -/
theorem x_ends_rejected : ¬ CallInTotal SemTestsCallSpec.LX EnvSpec.any xEndsSpec [] (fnMem "x") [] 64 [] [] := fun hT =>
  hT.halt [.asm xInfo [], .exit 0 []] _ x_runs (by simp [InCall, invDepth]) rfl rfl

/-- No trap during the block. -/
def xTrapSpec : CallSpec where
  pre _ := True
  post _ _ _ _ := True
  ends _ _ := True
  trap _ tr := tr ≠ [.asm xInfo []]

theorem x_traps :
    Star (openLTS SemTestsCallSpec.LX EnvSpec.any) (.wait [] (fnMem "x"), []) [hCall, .asm xInfo []]
      (.trapped, [hCall, .asm xInfo []]) := by
  have h1 : (openLTS SemTestsCallSpec.LX EnvSpec.any).step (.wait [] (fnMem "x"), []) (some hCall)
      (.stmt xBody.body (.endBlock [] .stop) (Act.start 0 xF xBody) [] (fnMem "x"), [hCall]) :=
    ⟨Step.callIn (bs := []) trivial ⟨0, _, "x", rfl, rfl, rfl, by first | rfl | trivial, rfl, rfl, rfl⟩
      (by decide) .nil .nil rfl .nil, rfl⟩
  have h2 : (openLTS SemTestsCallSpec.LX EnvSpec.any).step
      (.stmt xBody.body (.endBlock [] .stop) (Act.start 0 xF xBody) [] (fnMem "x"), [hCall]) (some (.asm xInfo []))
      (.wait [.asm xInfo [] [] [] [] (.endBlock [] .stop) (Act.start 0 xF xBody)] (fnMem "x"),
        [hCall, .asm xInfo []]) := by
    refine ⟨Step.asmS0 rfl .refl (fun b blk hb _ => ?_) ?_ trivial, rfl⟩
    · obtain ⟨rfl, rfl⟩ := fnMem_block hb; rfl
    · have : asmMemory xInfo = false := by decide
      exact this ▸ .none
  have h3 : (openLTS SemTestsCallSpec.LX EnvSpec.any).step
      (.wait [.asm xInfo [] [] [] [] (.endBlock [] .stop) (Act.start 0 xF xBody)] (fnMem "x"), [hCall, .asm xInfo []])
      none (.trapped, [hCall, .asm xInfo []]) :=
    ⟨Step.asmTrap trivial, by simp⟩
  simpa using Star.step h1 (Star.step h2 (Star.step h3 (.refl _)))

/-- **A trap is checked with its trace** (`CallInTotal.trap`). -/
theorem x_trap_rejected : ¬ CallInTotal SemTestsCallSpec.LX EnvSpec.any xTrapSpec [] (fnMem "x") [] 64 [] [] := fun hT =>
  hT.trap [.asm xInfo []] _ x_traps (by simp [InCall, invDepth]) rfl rfl

end VerifiedCC.C.SemTestsCallSpecObs
