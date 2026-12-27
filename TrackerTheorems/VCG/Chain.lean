/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Frame
import TrackerTheorems.Logic.Keeps
import TrackerTheorems.Logic.KeepsH
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.Logic.PushedE
import TrackerTheorems.Logic.Observed
import TrackerTheorems.Logic.Stack

/-!
# The scopes of a call

`ChainB heap m sc M` (`Chain`, its links `Keeps`, when `heap = false`): the
memory `M` of a call made from the caller's memory
`m`, its open scopes `sc` (outermost first: the parameters, the body's
block, the blocks inside it), each the start block and the number of
blocks it pushed. Before the first scope, between two scopes and after
the last, the memory may have dead blocks of scopes already closed (`Keeps`); the blocks of
an open scope exist, are private and have not died (`Pushed`), and are
alive (a separate premise of `Chain.push`).

* A write into a block of an open scope keeps the chain
  (`Chain.setMem`); so does a write into a block of the caller, made on
  both sides (`Chain.setMem_lt`), for a proof that writes through a
  pointer to the caller's objects (no statement rule does).
* A scope opened (`Chain.push'`) and closed (`Chain.pop`: its blocks
  freed) keep it; with no scope open the chain is `Keeps m M`, the frame
  of a call that has returned (`Chain.keeps`).

This is the frame argument of `Gcdkr`'s `GS` (`∃ E, Pushed m E 2 ∧ Keeps
E P`), with any number of scopes.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC.C VerifiedCC.Logic

/-- **The scopes of a call** (module documentation), its links `KeepsB hp`:
`Keeps` with no heap or external call (`heap = false`), `KeepsH` with them. -/
inductive ChainB (heap : Bool) : Mem → List (BlockId × Nat) → Mem → Prop
  | top {m M : Mem} : KeepsB heap m M → ChainB heap m [] M
  | push {m P E M : Mem} {k : Nat} {sc : List (BlockId × Nat)} : KeepsB heap m P → Pushed P E k →
      (∀ b, P.next ≤ b → b < P.next + k → E.isAlive b) → ChainB heap E sc M → ChainB heap m ((P.next, k) :: sc) M

/-- **The scopes of a call with no heap or external call**: its links
`Keeps`. -/
abbrev Chain : Mem → List (BlockId × Nat) → Mem → Prop := ChainB false

namespace ChainB

variable {heap : Bool} {m M : Mem} {sc : List (BlockId × Nat)}

theorem next_le (h : ChainB heap m sc M) : m.next ≤ M.next := by
  induction h with
  | top hk => exact hk.next_le
  | push hk hp _ _ ih => have := hk.next_le; have := hp.next; bomega

theorem fresh (h : ChainB heap m sc M) : Mem.Fresh M := by
  induction h with
  | top hk => exact hk.fresh
  | push _ _ _ _ ih => exact ih

/-- The caller's blocks are as they were. -/
theorem blocks_lt (h : ChainB heap m sc M) {b : BlockId} (hb : b < m.next) : M.blocks b = m.blocks b := by
  induction h with
  | top hk => exact hk.old b hb
  | push hk hp _ _ ih =>
    rw [ih (by have := hk.next_le; have := hp.next; bomega), hp.old b (by have := hk.next_le; bomega),
      hk.old b hb]

/-- The scopes lie between the caller's blocks and the next block. -/
theorem bounds (h : ChainB heap m sc M) : ∀ c k, (c, k) ∈ sc → m.next ≤ c ∧ c + k ≤ M.next := by
  induction h with
  | top => intro c k h; cases h
  | push hk hp _ hc ih =>
    intro c k hm
    rcases List.mem_cons.mp hm with he | hm
    · cases he; have := hc.next_le; have := hp.next; exact ⟨hk.next_le, by bomega⟩
    · obtain ⟨h1, h2⟩ := ih c k hm; have := hp.next; have := hk.next_le; exact ⟨by bomega, h2⟩

/-- A block of an open scope: alive and private. -/
theorem live (h : ChainB heap m sc M) {c k : Nat} (hm : (c, k) ∈ sc) {b : BlockId} (h1 : c ≤ b) (h2 : b < c + k) :
    M.isAlive b ∧ ∀ blk, M.blocks b = some blk → blk.shared = false := by
  induction h with
  | top => cases hm
  | @push m P E M k' sc hk hp ha hc ih =>
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      have hlt : b < E.next := by rw [hp.next]; exact h2
      unfold Mem.isAlive
      rw [hc.blocks_lt hlt]
      refine ⟨ha b h1 h2, fun blk hb => ?_⟩
      obtain ⟨blk', hb', hs, -⟩ := hp.new b h1 h2
      rw [hb] at hb'; cases hb'; exact hs
    · exact ih hm

/-- **A write into a block of the caller, made on both sides.** -/
theorem setMem_lt (h : ChainB heap m sc M) {b : BlockId} (hb : b < m.next) (off : Nat) (bs : List AByte) :
    ChainB heap (setMem m b off bs) sc (setMem M b off bs) := by
  induction h with
  | top hk => exact .top (KeepsB.setMem_lt hk hb off bs)
  | @push m P E M k sc hk hp ha hc ih =>
    have hP : b < P.next := Nat.lt_of_lt_of_le hb hk.next_le
    have e : (setMem P b off bs).next = P.next := setMem_next
    have := ChainB.push (KeepsB.setMem_lt hk hb off bs) (hp.setMem hP off bs)
      (fun b' h1 h2 => isAlive_setMem (ha b' (e ▸ h1) (e ▸ h2)))
      (ih (by rw [hp.next]; exact Nat.lt_of_lt_of_le hP (Nat.le_add_right _ _)))
    rwa [e] at this

/-- **A write into a block of an open scope.** -/
theorem setMem (h : ChainB heap m sc M) {c k : Nat} (hm : (c, k) ∈ sc) {b : BlockId} (h1 : c ≤ b) (h2 : b < c + k)
    (off : Nat) (bs : List AByte) : ChainB heap m sc (setMem M b off bs) := by
  induction h with
  | top => cases hm
  | @push m P E M k' sc hk hp ha hc ih =>
    rcases List.mem_cons.mp hm with he | hm
    · cases he
      exact .push hk (hp.setNew h1 off bs) (fun b' h1' h2' => isAlive_setMem (ha b' h1' h2'))
        (hc.setMem_lt (by rw [hp.next]; exact h2) off bs)
    · exact .push hk hp ha (ih hm)

/-- **A scope opened**: `k` blocks pushed at the next block. -/
theorem push' (h : ChainB heap m sc M) {M' : Mem} {k : Nat} (hp : Pushed M M' k)
    (ha : ∀ b, M.next ≤ b → b < M.next + k → M'.isAlive b) (hf : Mem.Fresh M') :
    ChainB heap m (sc ++ [(M.next, k)]) M' := by
  induction h generalizing M' with
  | top hk => exact .push hk hp ha (.top (KeepsB.refl hf))
  | push hk hp' ha' _ ih => exact .push hk hp' ha' (ih hp ha hf)

/-- **The innermost scope closed**: its blocks freed. -/
theorem pop {c k : Nat} : ∀ {m M : Mem} {sc : List (BlockId × Nat)}, ChainB heap m (sc ++ [(c, k)]) M →
    ChainB heap m sc (M.freeAll (List.range' c k))
  | m, M, [], h => by
    cases h with
    | push hk hp _ hc =>
      cases hc with
      | top hk' => exact .top (KeepsB.trans hk (KeepsB.callN hk.fresh hp hk'))
  | m, M, _ :: sc, h => by
    cases h with
    | push hk hp ha hc => exact .push hk hp ha (pop hc)

/-- **No scope open**: the frame of a call. -/
theorem keeps (h : ChainB heap m [] M) : KeepsB heap m M := by cases h with | top hk => exact hk

/-- **A run that kept the memory** (`KeepsB hp`): the chain goes on in
its memory. -/
theorem keepsEndB (h : ChainB heap m sc M) {M' : Mem} (hk : KeepsB heap M M') : ChainB heap m sc M' := by
  induction h with
  | top hk' => exact .top (KeepsB.trans hk' hk)
  | push hk' hp ha _ ih => exact .push hk' hp ha (ih hk)

/-- **A call that kept the memory** (`Keeps`: the blocks as they were,
the callee's dead): the chain goes on in its memory. -/
theorem keepsEnd (h : ChainB heap m sc M) {M' : Mem} (hk : Keeps M M') : ChainB heap m sc M' :=
  h.keepsEndB (KeepsB.of_keeps hk)

/-- **Scopes in order**: every scope ends at or before the next one
starts. -/
theorem ordered {c k : Nat} : ∀ {m M : Mem} {sc : List (BlockId × Nat)}, ChainB heap m (sc ++ [(c, k)]) M →
    ∀ c' k', (c', k') ∈ sc → c' + k' ≤ c
  | _, _, [], _ => fun _ _ h => by cases h
  | _, _, _ :: sc, h => by
    cases h with
    | push hk hp ha hc =>
      intro c' k' hm
      rcases List.mem_cons.mp hm with he | hm
      · cases he
        have := (hc.bounds c k (by simp)).1
        rw [hp.next] at this; exact this
      · exact ordered hc c' k' hm

end ChainB

/-- A link keeps or grows the ambiguity counter, in either mode. -/
theorem keepsB_ambNext_le : ∀ {heap : Bool} {m M : Mem}, KeepsB heap m M → m.ambNext ≤ M.ambNext
  | false, _, _, h => by have e := congrArg Mem.ambNext h.rest; simp only at e; omega
  | true, _, _, h => h.ambNext_le

/-- **A chain keeps or grows the ambiguity counter.** -/
theorem ChainB.ambNext_le' {heap : Bool} {m M : Mem} {sc : List (BlockId × Nat)} (h : ChainB heap m sc M) :
    m.ambNext ≤ M.ambNext := by
  induction h with
  | top hk => exact keepsB_ambNext_le hk
  | push hk hp _ _ ih =>
    have e := congrArg Mem.ambNext hp.rest; simp only at e
    have := keepsB_ambNext_le hk; omega

end VerifiedCC.Logic.VCG
