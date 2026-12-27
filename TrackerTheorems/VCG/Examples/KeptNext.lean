/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Reach
import TrackerTheorems.Top.Program

/-!
# Invariants kept by `Kept`, which records that `next` only grows

`Kept K m m'` gives `m.next ≤ m'.next` (`Kept.next_le`), so a strict
bound by the memory's `next` on a fixed set of block ids, such as the
protected ones, is kept by every change of memory that keeps `K`
(`IKeep`):

* `ikeep_below`: every protected block is below `next`. This is the third
  conjunct of the nauty proofs' `IFits`.
* `ikeep_stdoutAt`: in a world with `fputs` or `stdout` modelled, in each
  state that carries memory, every startup block at `stdout`'s address is
  still a block, at that address and of its startup size (`StdoutAt`),
  when every such block is protected. It holds at startup
  (`stdoutAt_start`).
* `ikeep_skOf`: `P c.2 ∧ SkOf W syms ms c.1 ∧ StdoutAt W syms ms c.1` is
  kept, when every startup block at `stdout`'s address is protected and
  has at least the eight bytes `StdoutSame` compares, and, in a world
  with `fputs` or `stdout` modelled, there is one.

`SkOf` alone is not kept, even when the startup blocks at `stdout`'s
address are protected. Let startup block `0` be at `stdout`'s address,
the old memory have no blocks and `next = 1`, and `K` be `{0}`: the old
memory has `StdoutSame`. Adding an unprotected block `1` at `stdout`'s
address is `Kept`, but block `1` is not a startup block, so the new
memory does not have `StdoutSame`. `StdoutAt`, with a startup block
at `stdout`'s address, rules this out: the new block would not be apart
from that protected block, which is still at the address.
-/

namespace VerifiedCC.Logic.VCG.Examples.KeptNext

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic TrackerTheorems.Top TrackerTheorems.Common

/-- The VCG's `memOf` is the statements' `stateMem`. -/
theorem memOf_eq_stateMem : ∀ s : State, memOf s = stateMem s
  | .stmt .. | .expr .. | .ret .. | .wait .. | .wrong | .envWrong | .halted | .trapped | .refused => rfl
  | .emit _ s => by simp only [memOf, stateMem]; exact memOf_eq_stateMem s

/-- **Every protected block is below `next`** (the third conjunct of
`IFits`): kept by every change of memory that keeps `K`. -/
theorem ikeep_below (K : BlockId → Prop) :
    IKeep (fun c => ∀ m, memOf c.1 = some m → ∀ b, K b → b < m.next) K := by
  intro s s' log m m' hs hs' hk hI m₁ hm₁ b hb
  rw [hs'] at hm₁; cases hm₁
  exact Nat.lt_of_lt_of_le (hI m hs b hb) hk.next_le

/-- **Every startup block at `stdout`'s address is still a block, at that
address, of its startup size**, in a world with `fputs` or `stdout` modelled (the premise of
`SkOf`), whenever the state carries a memory (`stateMem`); a state with
none has it vacuously. -/
def StdoutAt (W : World) (syms : String → Nat) (ms : Mem) (s : State) : Prop :=
  (LibFn.fputs ∈ W.libc ∨ W.stdoutModelled = true) → ∀ m, stateMem s = some m →
    ∀ b blk₀, ms.blocks b = some blk₀ → blk₀.addr = some (syms "stdout") →
      ∃ blk, m.blocks b = some blk ∧ blk.addr = some (syms "stdout") ∧ blk.size = blk₀.size

/-- The startup blocks at `stdout`'s address. -/
def StdoutBlk (syms : String → Nat) (ms : Mem) (b : BlockId) : Prop :=
  ∃ blk₀, ms.blocks b = some blk₀ ∧ blk₀.addr = some (syms "stdout")

/-- **`StdoutAt` holds at startup**: the state waiting with the startup
memory `ms`, as `reach_init` starts. -/
theorem stdoutAt_start (W : World) (syms : String → Nat) (ms : Mem) : StdoutAt W syms ms (.wait [] ms) := by
  intro _ m hm b blk₀ hb ha
  simp only [stateMem, Option.some.injEq] at hm
  subst hm
  exact ⟨blk₀, hb, ha, rfl⟩

/-- **`StdoutAt` is kept** by every change of memory that keeps the
startup blocks at `stdout`'s address. -/
theorem ikeep_stdoutAt {W : World} {syms : String → Nat} {ms : Mem} {K : BlockId → Prop}
    (hK : ∀ b, StdoutBlk syms ms b → K b) :
    IKeep (fun c => StdoutAt W syms ms c.1) K := by
  intro s s' log m m' hs hs' hk hI hw m₁ hm₁ b blk₀ hb₀ ha₀
  rw [← memOf_eq_stateMem, hs'] at hm₁; cases hm₁
  obtain ⟨blk, hb, ha, hs⟩ := hI hw m (by rw [← memOf_eq_stateMem]; exact hs) b blk₀ hb₀ ha₀
  obtain ⟨blk', hb'⟩ := hk.old b blk hb
  obtain ⟨blk₁, hb₁, ha₁, hs₁, -⟩ := hk.protected_old (hK b ⟨blk₀, hb₀, ha₀⟩) hb'
  rw [hb] at hb₁; cases hb₁
  exact ⟨blk', hb', ha₁.trans ha, hs₁.trans hs⟩

/-- **`stdout`'s bytes as at startup, with the startup blocks at its
address present, are kept** by every change of memory that keeps those
blocks: `SkOf` and `StdoutAt` hold of the new state when they held of
the old, and `P` is carried as it is, the two states sharing the log
(`IKeep`). `hex`, that in a world with `fputs` or `stdout` modelled the
startup memory `ms` has a block at `stdout`'s address, is a fact about
`ms` alone, discharged once at startup (from `SymsAt`), not an invariant;
without it a new block at `stdout`'s address, in a memory with none, would
break `StdoutSame`. `hsz`, that each startup block at `stdout`'s address
has at least the eight bytes `StdoutSame` compares, is a fact about `ms`
alone too: `Kept` keeps a protected block's bytes in range only. -/
theorem ikeep_skOf {W : World} {syms : String → Nat} {ms : Mem} {K : BlockId → Prop} (P : List Event → Prop)
    (hex : (LibFn.fputs ∈ W.libc ∨ W.stdoutModelled = true) → ∃ b, StdoutBlk syms ms b)
    (hK : ∀ b, StdoutBlk syms ms b → K b)
    (hsz : ∀ b blk₀, ms.blocks b = some blk₀ → blk₀.addr = some (syms "stdout") → 8 ≤ blk₀.size) :
    IKeep (fun c => P c.2 ∧ SkOf W syms ms c.1 ∧ StdoutAt W syms ms c.1) K := by
  intro s s' log m m' hs hs' hk ⟨hP, hS, hA⟩
  refine ⟨hP, fun hw m₁ hm₁ => ?_, ikeep_stdoutAt hK s s' log m m' hs hs' hk hA⟩
  rw [← memOf_eq_stateMem, hs'] at hm₁; cases hm₁
  have hsm : stateMem s = some m := by rw [← memOf_eq_stateMem]; exact hs
  have hSm := hS hw m hsm
  have hAm := hA hw m hsm
  refine stdoutSame_of_stdout hSm hk.next_le fun b blk' hb' hor => ?_
  have hsb : StdoutBlk syms ms b := by
    rcases hor with ha' | hs₀
    · rcases hk.new_or_old b blk' hb' with ⟨hnk, hap, -⟩ | ⟨blk, hb, hae, -⟩
      · -- A block at `stdout`'s address that is not protected: apart from
        -- the protected startup block there, which is still a block.
        exfalso
        obtain ⟨b₀, blk₀, hb₀, ha₀⟩ := hex hw
        obtain ⟨blk₂, hb₂, ha₂, -⟩ := hAm b₀ blk₀ hb₀ ha₀
        obtain ⟨blk₃, hb₃⟩ := hk.old b₀ blk₂ hb₂
        obtain ⟨blk₄, hb₄, ha₄, -⟩ := hk.protected_old (hK b₀ ⟨blk₀, hb₀, ha₀⟩) hb₃
        rw [hb₂] at hb₄; cases hb₄
        exact hap _ ha' b₀ blk₃ (hK b₀ ⟨blk₀, hb₀, ha₀⟩) hb₃ (ha₄.trans ha₂)
      · exact hSm.1 b blk hb (hae ▸ ha')
    · exact hs₀
  obtain ⟨blk, hb, hae, -, hc⟩ := hk.protected_old (hK b hsb) hb'
  obtain ⟨blk₀, hb₀, ha₀⟩ := hsb
  obtain ⟨blk₂, hb₂, -, hs₂⟩ := hAm b blk₀ hb₀ ha₀
  rw [hb] at hb₂; cases hb₂
  exact ⟨blk, hb, hae, fun i hi => hc i (by rw [hs₂]; exact Nat.lt_of_lt_of_le hi (hsz b blk₀ hb₀ ha₀))⟩

end VerifiedCC.Logic.VCG.Examples.KeptNext
