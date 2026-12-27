/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.KeepsH

/-!
# What a call does to its caller's memory

`KeepsOn M M' bs cs`: the memory `M'` a call returns differs from the
call's memory `M` only in the bytes of the blocks `bs`, and those blocks
stay the same objects (`BlkShape`). A written heap block may also be
freed. Every block the call allocated is the environment's heap
(`EnvHeap`: `malloc`'s, live or freed) or is dead and private (the
callee's scopes). The constraints grow by `cs`, the choices made stay
made, ambiguity classes only merge and a class's choice stays made
through merges (v17 item 10), the record of external calls may change, and every other part of
the memory is as it was. The text is v17's `CallFrame` of the nauty
specification, field for field.

`overlay m M' bs cs` is `m` with the blocks `bs` below `m.next` taken
from `M'`, the choices and ambiguity classes of `M'` and the constraints `cs` added. A frame's
ghost memories are overlaid so that the frame holds again after the call
(`VCG.FrB.overwrite`). `KeepsH.overwrite`, `Pushed.overwrite` and
`KeepsH.overwriteTop` are its links.
-/

namespace VerifiedCC.Logic

open VerifiedCC.C

/-- **A written block stays the same object**: every attribute but its
bytes kept, and alive as it was, or a heap block freed. A block absent
stays absent. -/
def BlkShape : Option Block → Option Block → Prop
  | none, n => n = none
  | some o, n => ∃ blk, n = some blk ∧ blk.size = o.size ∧ blk.align = o.align ∧
      blk.shared = o.shared ∧ blk.exposed = o.exposed ∧ blk.addr = o.addr ∧ blk.kind = o.kind ∧
      blk.owner = o.owner ∧ blk.born = o.born ∧ blk.ty = o.ty ∧
      ((blk.alive = o.alive ∧ blk.died = o.died) ∨ (EnvHeap o ∧ blk.alive = false))

/-- `M` with the parts a call may change taken from `m`. -/
def callRest (m M : Mem) : Mem :=
  { M with blocks := m.blocks, next := m.next, clock := m.clock, extCalls := m.extCalls,
           ambNext := m.ambNext, ambChoice := m.ambChoice, ambRep := m.ambRep, constraints := m.constraints }

/-- **What a call does to its caller's memory** (module documentation). -/
structure KeepsOn (m M : Mem) (bs : List BlockId) (cs : List PlaceCon) : Prop where
  next_le : m.next ≤ M.next
  old : ∀ b, b < m.next → b ∉ bs → M.blocks b = m.blocks b
  shape : ∀ b ∈ bs, b < m.next → BlkShape (m.blocks b) (M.blocks b)
  dead : ∀ b blk, m.next ≤ b → M.blocks b = some blk →
    EnvHeap blk ∨ (blk.alive = false ∧ ∃ d, blk.died = some d ∧ d < M.clock)
  priv : ∀ b blk, m.next ≤ b → M.blocks b = some blk →
    EnvHeap blk ∨ (blk.shared = false ∧ blk.exposed = false)
  fresh : Mem.Fresh M
  clock_le : m.clock ≤ M.clock
  ambNext_le : m.ambNext ≤ M.ambNext
  choice : ∀ i v, m.ambChoice i = some v → M.ambChoice i = some v
  /-- v17 item 10: ambiguity classes only merge (`Mem.link`, `SameObj.ambLink`). -/
  rep : ∀ i j, m.ambRep i = m.ambRep j → M.ambRep i = M.ambRep j
  /-- v17 item 10: a choice made for an identifier's class stays made, through merges. -/
  choiceKept : ∀ i c, m.choiceOf i = some c → M.choiceOf i = some c
  cons : M.constraints = cs ++ m.constraints
  rest : callRest m M = m

/-- **A frame's memory after a call** (module documentation). -/
def overlay (m M' : Mem) (bs : List BlockId) (cs : List PlaceCon) : Mem :=
  { m with blocks := fun b => if b ∈ bs ∧ b < m.next then M'.blocks b else m.blocks b,
           ambChoice := M'.ambChoice, ambRep := M'.ambRep, constraints := cs ++ m.constraints }

section overlay

variable {m M' : Mem} {bs : List BlockId} {cs : List PlaceCon}

@[simp] theorem overlay_next : (overlay m M' bs cs).next = m.next := rfl
@[simp] theorem overlay_clock : (overlay m M' bs cs).clock = m.clock := rfl
@[simp] theorem overlay_extCalls : (overlay m M' bs cs).extCalls = m.extCalls := rfl
@[simp] theorem overlay_ambNext : (overlay m M' bs cs).ambNext = m.ambNext := rfl

theorem overlay_blocks_of_mem {b : BlockId} (hb : b ∈ bs) (hlt : b < m.next) :
    (overlay m M' bs cs).blocks b = M'.blocks b := by
  simp [overlay, hb, hlt]

theorem overlay_blocks_of_not {b : BlockId} (h : ¬ (b ∈ bs ∧ b < m.next)) :
    (overlay m M' bs cs).blocks b = m.blocks b := by
  simp only [overlay]; split
  · exact absurd ‹_› h
  · rfl

end overlay

namespace BlkShape

/-- A shape kept from a block not the environment's heap keeps it alive as
it was and dead as it was. -/
theorem life {o blk : Block} {n : Option Block} (h : BlkShape (some o) n) (hn : n = some blk) :
    blk.size = o.size ∧ blk.align = o.align ∧ blk.shared = o.shared ∧ blk.exposed = o.exposed ∧
      blk.addr = o.addr ∧ blk.kind = o.kind ∧ blk.owner = o.owner ∧ blk.born = o.born ∧ blk.ty = o.ty ∧
      ((blk.alive = o.alive ∧ blk.died = o.died) ∨ (EnvHeap o ∧ blk.alive = false)) := by
  obtain ⟨blk', e, h⟩ := h
  rw [hn] at e; cases e; exact h

theorem envHeap_iff {o blk : Block} (hs : blk.shared = o.shared) (he : blk.exposed = o.exposed)
    (ho : blk.owner = o.owner) : EnvHeap blk ↔ EnvHeap o := by
  simp only [EnvHeap, hs, he, ho]

/-- The dead-or-heap and private-or-heap conditions of a block carry to its
shape. -/
theorem keep {o blk : Block} {n : Option Block} (h : BlkShape (some o) n) (hn : n = some blk) {c c' : Nat}
    (hc : c ≤ c') :
    ((EnvHeap o ∨ (o.alive = false ∧ ∃ d, o.died = some d ∧ d < c)) →
      (EnvHeap blk ∨ (blk.alive = false ∧ ∃ d, blk.died = some d ∧ d < c'))) ∧
    ((EnvHeap o ∨ (o.shared = false ∧ o.exposed = false)) →
      (EnvHeap blk ∨ (blk.shared = false ∧ blk.exposed = false))) := by
  obtain ⟨-, -, hs, he, -, -, ho, -, -, hl⟩ := h.life hn
  have hE := envHeap_iff hs he ho
  refine ⟨fun hd => ?_, fun hp => ?_⟩
  · rcases hd with hd | ⟨ha, d, hd, hlt⟩
    · exact .inl (hE.mpr hd)
    · rcases hl with ⟨ha', hd'⟩ | ⟨hh, -⟩
      · exact .inr ⟨ha' ▸ ha, d, hd' ▸ hd, by bomega⟩
      · exact .inl (hE.mpr hh)
  · rcases hp with hp | ⟨h1, h2⟩
    · exact .inl (hE.mpr hp)
    · exact .inr ⟨hs ▸ h1, he ▸ h2⟩

end BlkShape

/-- **A chain's link after a call**: both of its memories overlaid. -/
theorem KeepsH.overwrite {m P M M' : Mem} {bs : List BlockId} {cs : List PlaceCon} (h : KeepsH m P)
    (hC : KeepsOn M M' bs cs) (hle : P.next ≤ M.next) (hPM : ∀ b, b < P.next → M.blocks b = P.blocks b) :
    KeepsH (overlay m M' bs cs) (overlay P M' bs cs) where
  next_le := h.next_le
  old b hb := by
    simp only [overlay_next] at hb
    by_cases hm : b ∈ bs
    · rw [overlay_blocks_of_mem hm (Nat.lt_of_lt_of_le hb h.next_le), overlay_blocks_of_mem hm hb]
    · rw [overlay_blocks_of_not (by simp [hm]), overlay_blocks_of_not (by simp [hm]), h.old b hb]
  dead b blk hb hg := by
    simp only [overlay_next] at hb
    by_cases hm : b ∈ bs ∧ b < P.next
    · rw [overlay_blocks_of_mem hm.1 hm.2] at hg
      have hs := hC.shape b hm.1 (Nat.lt_of_lt_of_le hm.2 hle)
      rw [hPM b hm.2] at hs
      cases ho : P.blocks b with
      | none => rw [ho] at hs; simp only [BlkShape] at hs; rw [hs] at hg; cases hg
      | some o => rw [ho] at hs; exact (hs.keep hg (Nat.le_refl _)).1 (h.dead b o hb ho)
    · rw [overlay_blocks_of_not hm] at hg; exact h.dead b blk hb hg
  priv b blk hb hg := by
    simp only [overlay_next] at hb
    by_cases hm : b ∈ bs ∧ b < P.next
    · rw [overlay_blocks_of_mem hm.1 hm.2] at hg
      have hs := hC.shape b hm.1 (Nat.lt_of_lt_of_le hm.2 hle)
      rw [hPM b hm.2] at hs
      cases ho : P.blocks b with
      | none => rw [ho] at hs; simp only [BlkShape] at hs; rw [hs] at hg; cases hg
      | some o => rw [ho] at hs; exact (hs.keep hg (Nat.le_refl P.clock)).2 (h.priv b o hb ho)
    · rw [overlay_blocks_of_not hm] at hg; exact h.priv b blk hb hg
  fresh b hb := by
    simp only [overlay_next] at hb
    rw [overlay_blocks_of_not (fun h' => absurd h'.2 (by bomega))]; exact h.fresh b hb
  clock_le := h.clock_le
  ambNext_le := h.ambNext_le
  rest := by
    have e := h.rest
    conv => rhs; rw [← e]
    rfl

/-- **A scope's push after a call**: both of its memories overlaid. -/
theorem Pushed.overwrite {P E M M' : Mem} {k : Nat} {bs : List BlockId} {cs : List PlaceCon} (h : Pushed P E k)
    (hC : KeepsOn M M' bs cs) (hle : E.next ≤ M.next) (hEM : ∀ b, b < E.next → M.blocks b = E.blocks b) :
    Pushed (overlay P M' bs cs) (overlay E M' bs cs) k ∧
      ∀ b, P.next ≤ b → b < P.next + k → E.isAlive b → (overlay E M' bs cs).isAlive b := by
  have hnew : ∀ b, P.next ≤ b → b < P.next + k → b ∈ bs → ∃ blk o, E.blocks b = some o ∧
      M'.blocks b = some blk ∧ blk.shared = false ∧ blk.exposed = false ∧ blk.died = none ∧ blk.alive = o.alive := by
    intro b h1 h2 hm
    obtain ⟨o, ho, hs, hx, hd⟩ := h.new b h1 h2
    have hb : b < E.next := by rw [h.next]; exact h2
    have hsh := hC.shape b hm (by bomega)
    rw [hEM b hb, ho] at hsh
    obtain ⟨blk, hg, -, -, hs', hx', -, -, -, -, -, hl⟩ := hsh
    refine ⟨blk, o, ho, hg, hs' ▸ hs, hx' ▸ hx, ?_, ?_⟩
    · rcases hl with ⟨-, hd'⟩ | ⟨⟨-, hh, -⟩, -⟩
      · rw [hd', hd]
      · rw [hs] at hh; cases hh
    · rcases hl with ⟨ha, -⟩ | ⟨⟨-, hh, -⟩, -⟩
      · exact ha
      · rw [hs] at hh; cases hh
  refine ⟨{ next := h.next, clock := h.clock, old := ?_, new := ?_, rest := ?_, ext := h.ext }, ?_⟩
  · intro b hb
    simp only [overlay_next] at hb
    have hbE : b < E.next := by rw [h.next]; bomega
    by_cases hm : b ∈ bs
    · rw [overlay_blocks_of_mem hm hbE, overlay_blocks_of_mem hm hb]
    · rw [overlay_blocks_of_not (by simp [hm]), overlay_blocks_of_not (by simp [hm]), h.old b hb]
  · intro b h1 h2
    simp only [overlay_next] at h1 h2
    have hbE : b < E.next := by rw [h.next]; exact h2
    by_cases hm : b ∈ bs
    · obtain ⟨blk, o, -, hg, hs, hx, hd, -⟩ := hnew b h1 h2 hm
      exact ⟨blk, by rw [overlay_blocks_of_mem hm hbE]; exact hg, hs, hx, hd⟩
    · rw [overlay_blocks_of_not (by simp [hm])]; exact h.new b h1 h2
  · have e := h.rest
    conv => rhs; rw [← e]
    rfl
  · intro b h1 h2 ⟨o, ho, ha⟩
    have hbE : b < E.next := by rw [h.next]; exact h2
    by_cases hm : b ∈ bs
    · obtain ⟨blk, o', ho', hg, -, -, -, hl⟩ := hnew b h1 h2 hm
      rw [ho] at ho'; cases ho'
      exact ⟨blk, by rw [overlay_blocks_of_mem hm hbE]; exact hg, by rw [hl]; exact ha⟩
    · exact ⟨o, by rw [overlay_blocks_of_not (by simp [hm])]; exact ho, ha⟩

/-- **A chain's last link after a call**: its first memory overlaid, its
last the call's return memory. -/
theorem KeepsH.overwriteTop {m M M' : Mem} {bs : List BlockId} {cs : List PlaceCon} (h : KeepsH m M)
    (hC : KeepsOn M M' bs cs) : KeepsH (overlay m M' bs cs) M' where
  next_le := Nat.le_trans h.next_le hC.next_le
  old b hb := by
    simp only [overlay_next] at hb
    have hbM : b < M.next := Nat.lt_of_lt_of_le hb h.next_le
    by_cases hm : b ∈ bs
    · rw [overlay_blocks_of_mem hm hb]
    · rw [overlay_blocks_of_not (by simp [hm]), hC.old b hbM hm, h.old b hb]
  dead b blk hb hg := by
    simp only [overlay_next] at hb
    by_cases hbM : b < M.next
    · by_cases hm : b ∈ bs
      · have hs := hC.shape b hm hbM
        cases ho : M.blocks b with
        | none => rw [ho] at hs; simp only [BlkShape] at hs; rw [hs] at hg; cases hg
        | some o => rw [ho] at hs; exact (hs.keep hg hC.clock_le).1 (h.dead b o hb ho)
      · rw [hC.old b hbM hm] at hg
        rcases h.dead b blk hb hg with hh | ⟨ha, d, hd, hlt⟩
        · exact .inl hh
        · exact .inr ⟨ha, d, hd, Nat.lt_of_lt_of_le hlt hC.clock_le⟩
    · exact hC.dead b blk (by bomega) hg
  priv b blk hb hg := by
    simp only [overlay_next] at hb
    by_cases hbM : b < M.next
    · by_cases hm : b ∈ bs
      · have hs := hC.shape b hm hbM
        cases ho : M.blocks b with
        | none => rw [ho] at hs; simp only [BlkShape] at hs; rw [hs] at hg; cases hg
        | some o => rw [ho] at hs; exact (hs.keep hg (Nat.le_refl M.clock)).2 (h.priv b o hb ho)
      · rw [hC.old b hbM hm] at hg; exact h.priv b blk hb hg
    · exact hC.priv b blk (by bomega) hg
  fresh := hC.fresh
  clock_le := Nat.le_trans h.clock_le hC.clock_le
  ambNext_le := Nat.le_trans h.ambNext_le hC.ambNext_le
  rest := by
    have e := h.rest
    have e' := hC.rest
    have hc := hC.cons
    cases m; cases M; cases M'
    simp only [keepRest, callRest, overlay, Mem.mk.injEq] at e e' hc ⊢
    simp_all

end VerifiedCC.Logic
