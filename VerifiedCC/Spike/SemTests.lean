/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Spike.Lang

/-!
# Regression tests of the source semantics, independent of the proofs

These tests import only the definitions (`Spike.Mem`, `Spike.Lang`), so
that a change to a definition is checked by them even when it also breaks
a proof downstream (the bridge proofs reject most changes first, and a
test behind them would never be reached). `scripts/mutation-check.sh`
checks that each rejects its mutation (docs/design/MUTATIONS.md):

* `one_byte_no_alias` (alignment): one past the end of a one-byte object
  is never the start of another;
* `huge_unplaceable` (no wrap): an object of `2 ^ 64 - 8` bytes has no
  placement;
* `no_block_at_zero` (nonzero): no block is revealed at address 0;
* `dead_block_constrains` (lifetimes): a block cannot be revealed at the
  address of a block that was alive with it, even once that one is dead;
* `observed_eq_constrains` (`observe`, `Consistent`): after `p == q`
  returned `true`, every consistent placement makes them equal;
* `huge_scope_only_ub` (`Step.scope`): the only step of a scope whose
  object cannot be placed is to UB;
* `env_read_sees_byte` (`ReadOK`): an environment read of a shared
  integer byte sees that byte.
-/

namespace VerifiedCC.Spike.SemTests

open VerifiedCC.Sem

/-- Two unrevealed one-byte objects. -/
def twoBytes : Mem := ((Mem.empty.alloc 1).1.alloc 1).1

/-- One past the end of a one-byte object is 1 modulo 8, the start of
another 0 modulo 8: no placement makes them equal. -/
theorem one_byte_no_alias : ¬ Mem.MayAlias twoBytes (.blk 0 1) (.blk 1 0) := by
  rintro ⟨pl, ⟨hblk, -, -⟩, he⟩
  have h0 := (hblk 0 _ rfl).1
  have h1 := (hblk 1 _ rfl).1
  have he' : pl 0 + 1 = pl 1 + 0 := of_decide_eq_true he
  simp only [blockAlign] at h0 h1
  omega

/-- An object of `2 ^ 64 - 8` bytes: aligned and nonzero, it is at 8 or
above, so its end does not fit in 64 bits. -/
theorem huge_unplaceable : ¬ ∃ pl, Mem.Consistent (Mem.empty.alloc (2 ^ 64 - 8)).1 pl := by
  rintro ⟨pl, hblk, -, -⟩
  obtain ⟨h8, hpos, hlt, -⟩ := hblk 0 _ rfl
  simp only [blockAlign] at h8 hlt
  omega

/-- A fresh block is never revealed at address 0 (the null pointer). -/
theorem no_block_at_zero (m' : Mem) : ¬ Mem.Reveal (Mem.empty.alloc 8).1 0 m' 0 := by
  intro h
  cases h with
  | known hb _ ha => simp [Mem.alloc, Mem.update, Mem.empty] at hb; subst hb; cases ha
  | fresh _ _ _ hv => exact absurd hv.2.1 (by decide)

/-- An unrevealed live 8-byte block, born at time 0. -/
def liveBlk : Block :=
  { size := 8, contents := fun _ => .undef, alive := true, addr := none, exposed := false, born := 0,
    died := none }

/-- A dead 8-byte block, born at time 1, died at 2, revealed at 16. -/
def deadBlk : Block :=
  { size := 8, contents := fun _ => .undef, alive := false, addr := some 16, exposed := true, born := 1,
    died := some 2 }

/-- Block 0 is `liveBlk`, block 1 `deadBlk`: their lifetimes overlapped. -/
def deadNeighbour : Mem :=
  { blocks := fun b => if b = 0 then some liveBlk else if b = 1 then some deadBlk else none,
    next := 2, clock := 3 }

/-- Block 0 cannot be revealed where block 1 was: they were alive at the
same time, so they are disjoint in every placement. -/
theorem dead_block_constrains (m' : Mem) : ¬ Mem.Reveal deadNeighbour 0 m' 16 := by
  intro h
  cases h with
  | known hb _ ha => simp [deadNeighbour] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [deadNeighbour] at hb; subst hb
    have := hv.2.2.2.1 1 deadBlk 16 (by decide) (by simp [deadNeighbour]) rfl
      (by simp [Mem.lifetimesOverlap, deadBlk, liveBlk])
    simp [liveBlk, deadBlk] at this

/-- Two unrevealed 8-byte objects, after `&A[8] == &B[0]` returned `true`. -/
def twoWordsEq : Mem := (((Mem.empty.alloc 8).1.alloc 8).1).observe (.blk 0 8) (.blk 1 0) true

/-- Every consistent placement of `twoWordsEq` puts `B` right after `A`. -/
theorem observed_eq_constrains (pl : BlockId → Nat) (hc : Mem.Consistent twoWordsEq pl) : pl 0 + 8 = pl 1 := by
  have := hc.2.2 ⟨.blk 0 8, .blk 1 0, true⟩ (by simp [twoWordsEq, Mem.observe])
  simpa [Mem.locOf] using of_decide_eq_true this

/-- A scope whose object cannot be placed has only the UB step. -/
theorem huge_scope_only_ub (fm : FloatModel) (P : Prog) (genv : String → Option BlockId) (x : Var)
    (body : Stmt) (k : Cont) (env : Locals) (stk : List Frame) (e : Option Event) (s : State) :
    Step fm P genv (.run (.scope x (2 ^ 64 - 8) body) k env stk Mem.empty) e s → s = .wrong := by
  intro h
  cases h with
  | memUB => rfl
  | condUB hs => rcases hs with hs | hs <;> cases hs
  | scope _ hpl => exact absurd hpl huge_unplaceable

/-- The shared byte of `oneByte`: address 8, holding 5. -/
def oneByteBlk : Block :=
  { size := 1, contents := fun _ => .int 5, alive := true, addr := some 8, exposed := true, born := 0,
    died := none, shared := true }

/-- One shared live byte at address 8, holding 5. -/
def oneByte : Mem := { blocks := fun b => if b = 0 then some oneByteBlk else none, next := 1, clock := 1 }

/-- The environment cannot read 6 from the shared byte holding 5. -/
theorem env_read_sees_byte (m' : Mem) : ¬ Mem.ReadOK oneByte 8 6 m' := by
  rintro ⟨b, blk, base, m₁, ⟨hb, -, -, ha, -, -⟩, hef, hv, -⟩
  by_cases h0 : b = 0
  · subst h0
    simp [oneByte] at hb; subst hb
    simp only [oneByteBlk, Option.some.injEq] at ha; subst ha
    cases hef with
    | other _ hn =>
      cases hn
      simp [Mem.intByte, oneByteBlk] at hv
  · simp [oneByte, h0] at hb

end VerifiedCC.Spike.SemTests
