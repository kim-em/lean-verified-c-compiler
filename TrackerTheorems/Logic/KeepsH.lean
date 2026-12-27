/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Statics

/-!
# What a call keeps, with the environment's heap

`KeepsH m m₂` is `Keeps m m₂` for a run that may call the environment's
heap and output functions (`malloc`, `free`, `putchar`, `getchar`):
* a block at or past `m.next` that the environment allocated
  (`EnvHeap`: owner `.envHeap`, shared and exposed, as `EnvOps.alloc`
  makes it, alive or freed by the environment) need be neither dead nor
  private;
* the record of the external calls (`extCalls`) may change, and the
  ambiguity counter (`ambNext`, which `Mem.bumpAmb` moves when a
  returned address is converted) may grow.
Every other part is as `Keeps` has it: the blocks below `m.next` as they
were, every other block the run allocated dead and private, the choices
and their representatives (`ambChoice`, `ambRep`) as they were.

`KeepsB hp` is `Keeps` (`hp = false`) or `KeepsH` (`hp = true`): the link
of a frame with no heap or external call, and of one that may have them
(`VCG.FrB`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C

/-- **A block of the environment's heap**: as `EnvOps.alloc` makes it
(owner `.envHeap`, shared, exposed), alive or freed. Only `EnvOps.alloc`
makes an `.envHeap` block; the units' allocations are `.unit`. -/
def EnvHeap (blk : Block) : Prop := blk.owner = .envHeap ∧ blk.shared = true ∧ blk.exposed = true

/-- `m₂` with the parts `KeepsH` lets a run change taken from `m`. -/
def keepRest (m m₂ : Mem) : Mem :=
  { m₂ with blocks := m.blocks, next := m.next, clock := m.clock, extCalls := m.extCalls, ambNext := m.ambNext }

/-- **The frame of a run that may call the environment's heap**
(module documentation). -/
structure KeepsH (m m₂ : Mem) : Prop where
  next_le : m.next ≤ m₂.next
  old : ∀ b, b < m.next → m₂.blocks b = m.blocks b
  dead : ∀ b blk, m.next ≤ b → m₂.blocks b = some blk →
    EnvHeap blk ∨ (blk.alive = false ∧ ∃ d, blk.died = some d ∧ d < m₂.clock)
  priv : ∀ b blk, m.next ≤ b → m₂.blocks b = some blk →
    EnvHeap blk ∨ (blk.shared = false ∧ blk.exposed = false)
  fresh : Mem.Fresh m₂
  clock_le : m.clock ≤ m₂.clock
  ambNext_le : m.ambNext ≤ m₂.ambNext
  rest : keepRest m m₂ = m

namespace KeepsH

theorem of_keeps {m m₂ : Mem} (h : Keeps m m₂) : KeepsH m m₂ where
  next_le := h.next_le
  old := h.old
  dead b blk hb h' := .inr (h.dead b blk hb h')
  priv b blk hb h' := .inr (h.priv b blk hb h')
  fresh := h.fresh
  clock_le := h.clock_le
  ambNext_le := by
    have e := congrArg Mem.ambNext h.rest; simp only at e; exact Nat.le_of_eq e.symm
  rest := by
    have e := h.rest
    calc keepRest m m₂
        = { { m₂ with blocks := m.blocks, next := m.next, clock := m.clock, extCalls := m.extCalls } with
          ambNext := m.ambNext } := rfl
      _ = { m with ambNext := m.ambNext } := by rw [e]
      _ = m := rfl

theorem refl {m : Mem} (h : Mem.Fresh m) : KeepsH m m := of_keeps (Keeps.refl h)

theorem constraints {m m₂ : Mem} (h : KeepsH m m₂) : m₂.constraints = m.constraints := by
  have e := congrArg Mem.constraints h.rest; simpa [keepRest] using e

theorem trans {m₁ m₂ m₃ : Mem} (h₁ : KeepsH m₁ m₂) (h₂ : KeepsH m₂ m₃) : KeepsH m₁ m₃ where
  next_le := Nat.le_trans h₁.next_le h₂.next_le
  old b hb := by rw [h₂.old b (Nat.lt_of_lt_of_le hb h₁.next_le), h₁.old b hb]
  dead b blk hb h := by
    by_cases hb₂ : b < m₂.next
    · rw [h₂.old b hb₂] at h
      rcases h₁.dead b blk hb h with he | ⟨ha, d, hd, hlt⟩
      · exact .inl he
      · exact .inr ⟨ha, d, hd, Nat.lt_of_lt_of_le hlt h₂.clock_le⟩
    · exact h₂.dead b blk (Nat.le_of_not_lt hb₂) h
  priv b blk hb h := by
    by_cases hb₂ : b < m₂.next
    · rw [h₂.old b hb₂] at h; exact h₁.priv b blk hb h
    · exact h₂.priv b blk (Nat.le_of_not_lt hb₂) h
  fresh := h₂.fresh
  clock_le := Nat.le_trans h₁.clock_le h₂.clock_le
  ambNext_le := Nat.le_trans h₁.ambNext_le h₂.ambNext_le
  rest := by
    have e₁ := h₁.rest; have e₂ := h₂.rest
    calc keepRest m₁ m₃ = keepRest m₁ (keepRest m₂ m₃) := rfl
      _ = m₁ := by rw [e₂]; exact e₁

/-- **A write made on both sides**, into any block. -/
theorem setMem {m₁ m₂ : Mem} (h : KeepsH m₁ m₂) (b : BlockId) (off : Nat) (bs : List AByte) :
    KeepsH (VerifiedCC.Logic.setMem m₁ b off bs) (VerifiedCC.Logic.setMem m₂ b off bs) where
  next_le := by rw [setMem_next, setMem_next]; exact h.next_le
  old b' hb' := by
    rw [setMem_next] at hb'
    rw [setMem_blocks, setMem_blocks, h.old b' hb']
    by_cases e : b' = b
    · subst e; rw [h.old b' hb']
    · simp [e]
  dead b' blk hb' h' := by
    rw [setMem_next] at hb'
    rw [setMem_clock]
    rw [setMem_blocks] at h'
    split at h'
    · next e =>
      subst e
      cases hb : m₂.blocks b' with
      | none => rw [hb] at h'; cases h'
      | some blk₀ =>
        rw [hb] at h'; simp only [Option.map_some, Option.some.injEq] at h'; subst h'
        rcases h.dead b' blk₀ hb' hb with he | ⟨ha, d, hd, hlt⟩
        · exact .inl (by simpa [EnvHeap, Mem.setBytes] using he)
        · exact .inr ⟨by simpa [Mem.setBytes] using ha, d, by simpa [Mem.setBytes] using hd, hlt⟩
    · exact h.dead b' blk hb' h'
  priv b' blk hb' h' := by
    rw [setMem_next] at hb'
    rw [setMem_blocks] at h'
    split at h'
    · next e =>
      subst e
      cases hb : m₂.blocks b' with
      | none => rw [hb] at h'; cases h'
      | some blk₀ =>
        rw [hb] at h'; simp only [Option.map_some, Option.some.injEq] at h'; subst h'
        rcases h.priv b' blk₀ hb' hb with he | ⟨hs, he⟩
        · exact .inl (by simpa [EnvHeap, Mem.setBytes] using he)
        · exact .inr ⟨by simpa [Mem.setBytes] using hs, by simpa [Mem.setBytes] using he⟩
    · exact h.priv b' blk hb' h'
  fresh := fresh_setMem h.fresh b off bs
  clock_le := by rw [setMem_clock, setMem_clock]; exact h.clock_le
  ambNext_le := by rw [setMem_eq (m := m₁), setMem_eq (m := m₂)]; exact h.ambNext_le
  rest := by
    have e := h.rest
    rw [setMem_eq (m := m₂), setMem_eq (m := m₁)]
    show keepRest _ { m₂ with blocks := _ } = { m₁ with blocks := _ }
    calc keepRest _ { m₂ with blocks := (VerifiedCC.Logic.setMem m₂ b off bs).blocks }
        = { keepRest m₁ m₂ with blocks := (VerifiedCC.Logic.setMem m₁ b off bs).blocks } := rfl
      _ = _ := by rw [e]

/-- **A whole call of `k` parameters** (`Keeps.callN`): the callee's
parameter blocks, pushed onto `m`, whatever the body does in between
that keeps them, die at the return, in order. -/
theorem callN {m m' m₂ : Mem} {k : Nat} (hp : Pushed m m' k) (h : KeepsH m' m₂) :
    KeepsH m (m₂.freeAll (List.range' m.next k)) := by
  have hnx : m.next + k ≤ m₂.next := by have := h.next_le; rw [hp.next] at this; exact this
  have halive : ∀ b, m.next ≤ b → b < m.next + k → ∃ blk, m₂.blocks b = some blk := by
    intro b h1 h2
    obtain ⟨blk, hb, -⟩ := hp.new b h1 h2
    exact ⟨blk, by rw [h.old b (by rw [hp.next]; exact h2), hb]⟩
  obtain ⟨hn, hc, hb, hd, hr⟩ := freeAll_range halive hnx k (Nat.le_refl _)
  have hcl := h.clock_le; rw [hp.clock] at hcl
  have hrest₁ := hp.rest
  refine ⟨?_, fun b hlt => ?_, fun b blk hb' h' => ?_, fun b blk hb' h' => ?_, fun b hb' => ?_, ?_, ?_, ?_⟩
  · rw [hn]; bomega
  · rw [hb b (.inl hlt), h.old b (by rw [hp.next]; bomega), hp.old b hlt]
  · by_cases hin : b < m.next + k
    · obtain ⟨blk₁, blk₁', -, h₁', ha, -, -, d, hdd, hlt⟩ := hd b hb' hin
      rw [h₁'] at h'; cases h'
      exact .inr ⟨ha, d, hdd, by rw [hc]; exact hlt⟩
    · rw [hb b (.inr (by bomega))] at h'
      rcases h.dead b blk (by rw [hp.next]; bomega) h' with he | ⟨ha, d, hdd, hlt⟩
      · exact .inl he
      · exact .inr ⟨ha, d, hdd, by rw [hc]; bomega⟩
  · by_cases hin : b < m.next + k
    · obtain ⟨blk₁, blk₁', h₁, h₁', -, hs, he, -⟩ := hd b hb' hin
      rw [h₁'] at h'; cases h'
      obtain ⟨blk₀, hb₀, hs₀, he₀, -⟩ := hp.new b hb' hin
      rw [h.old b (by rw [hp.next]; exact hin), hb₀] at h₁; cases h₁
      exact .inr ⟨hs.trans hs₀, he.trans he₀⟩
    · rw [hb b (.inr (by bomega))] at h'
      exact h.priv b blk (by rw [hp.next]; bomega) h'
  · rw [hn] at hb'
    rw [hb b (.inr (by bomega))]
    exact h.fresh b hb'
  · rw [hc]; have := h.clock_le; rw [hp.clock] at this; bomega
  · have e₁ : m'.ambNext = m.ambNext := by have := congrArg Mem.ambNext hrest₁; simpa using this
    have e₂ : (m₂.freeAll (List.range' m.next k)).ambNext = m₂.ambNext := by
      have := congrArg Mem.ambNext hr; simpa using this
    rw [e₂, ← e₁]; exact h.ambNext_le
  · have e₂ := h.rest
    revert hr
    generalize m₂.freeAll (List.range' m.next k) = F
    intro hr
    calc keepRest m F = keepRest m { F with blocks := m₂.blocks, clock := m₂.clock } := rfl
      _ = keepRest m (keepRest m' m₂) := by rw [hr]; rfl
      _ = keepRest m m' := by rw [e₂]
      _ = { { m' with blocks := m.blocks, next := m.next, clock := m.clock, extCalls := m.extCalls } with
            ambNext := m.ambNext } := rfl
      _ = { m with ambNext := m.ambNext } := by rw [hrest₁]
      _ = m := rfl

/-- **The same constraints at both ends** (`Keeps.addCons`). -/
theorem addConsWith {m M : Mem} (h : KeepsH m M) (cs : List PlaceCon) :
    KeepsH { m with constraints := cs ++ m.constraints } { M with constraints := cs ++ M.constraints } where
  next_le := h.next_le
  old := h.old
  dead := h.dead
  priv := h.priv
  fresh := h.fresh
  clock_le := h.clock_le
  ambNext_le := h.ambNext_le
  rest := by
    have e := h.rest
    calc keepRest { m with constraints := cs ++ m.constraints } { M with constraints := cs ++ M.constraints }
        = { keepRest m M with constraints := cs ++ M.constraints } := rfl
      _ = { m with constraints := cs ++ M.constraints } := by rw [e]
      _ = _ := by rw [h.constraints]

/-- **The same choices at both ends** (`Keeps.setChoice`). -/
theorem setChoice {m M : Mem} (h : KeepsH m M) (f : Nat → Option Bool) :
    KeepsH { m with ambChoice := f } { M with ambChoice := f } where
  next_le := h.next_le
  old := h.old
  dead := h.dead
  priv := h.priv
  fresh := h.fresh
  clock_le := h.clock_le
  ambNext_le := h.ambNext_le
  rest := by
    have e := h.rest
    calc keepRest { m with ambChoice := f } { M with ambChoice := f }
        = { keepRest m M with ambChoice := f } := rfl
      _ = _ := by rw [e]

/-- The choices and their classes are kept. -/
theorem choice {m M : Mem} (h : KeepsH m M) : M.ambChoice = m.ambChoice ∧ M.ambRep = m.ambRep :=
  ⟨by have e := congrArg Mem.ambChoice h.rest; simpa [keepRest] using e,
   by have e := congrArg Mem.ambRep h.rest; simpa [keepRest] using e⟩

/-- **A load that drew an ambiguity id** (`Mem.bumpAmb`, the end of
`Decode.ptrInts`): only `ambNext` moves, which `KeepsH` allows. -/
theorem bumpAmb {m M : Mem} (h : KeepsH m M) : KeepsH m M.bumpAmb where
  next_le := h.next_le
  old := h.old
  dead := h.dead
  priv := h.priv
  fresh := h.fresh
  clock_le := h.clock_le
  ambNext_le := Nat.le_trans h.ambNext_le (Nat.le_succ _)
  rest := h.rest

end KeepsH


/-! ### Writes into any block -/

/-- **A write made on both sides, into any block** (`Keeps.setMem`, for
a block below `m₁.next`): a block past it keeps its flags. -/
theorem Keeps.setMemAny {m₁ m₂ : Mem} (h : Keeps m₁ m₂) (b : BlockId) (off : Nat) (bs : List AByte) :
    Keeps (VerifiedCC.Logic.setMem m₁ b off bs) (VerifiedCC.Logic.setMem m₂ b off bs) where
  next_le := by rw [setMem_next, setMem_next]; exact h.next_le
  old b' hb' := by
    rw [setMem_next] at hb'
    rw [setMem_blocks, setMem_blocks, h.old b' hb']
    by_cases e : b' = b
    · subst e; rw [h.old b' hb']
    · simp [e]
  dead b' blk hb' h' := by
    rw [setMem_next] at hb'
    rw [setMem_clock]
    rw [setMem_blocks] at h'
    split at h'
    · next e =>
      subst e
      cases hb : m₂.blocks b' with
      | none => rw [hb] at h'; cases h'
      | some blk₀ =>
        rw [hb] at h'; simp only [Option.map_some, Option.some.injEq] at h'; subst h'
        obtain ⟨ha, d, hd, hlt⟩ := h.dead b' blk₀ hb' hb
        exact ⟨by simpa [Mem.setBytes] using ha, d, by simpa [Mem.setBytes] using hd, hlt⟩
    · exact h.dead b' blk hb' h'
  priv b' blk hb' h' := by
    rw [setMem_next] at hb'
    rw [setMem_blocks] at h'
    split at h'
    · next e =>
      subst e
      cases hb : m₂.blocks b' with
      | none => rw [hb] at h'; cases h'
      | some blk₀ =>
        rw [hb] at h'; simp only [Option.map_some, Option.some.injEq] at h'; subst h'
        obtain ⟨hs, he⟩ := h.priv b' blk₀ hb' hb
        exact ⟨by simpa [Mem.setBytes] using hs, by simpa [Mem.setBytes] using he⟩
    · exact h.priv b' blk hb' h'
  fresh := fresh_setMem h.fresh b off bs
  clock_le := by rw [setMem_clock, setMem_clock]; exact h.clock_le
  rest := by
    have e := h.rest
    rw [setMem_eq (m := m₂), setMem_eq (m := m₁)]
    cases m₁; cases m₂
    simp only [Mem.mk.injEq] at e ⊢
    obtain ⟨-, -, -, h1, h2, h3, h4, -, h6, h7⟩ := e
    exact ⟨trivial, trivial, trivial, h1, h2, h3, h4, trivial, h6, h7⟩
  ext := by rw [setMem_extCalls, setMem_extCalls]; exact h.ext

/-- **A write made on both sides of a push, into any block**
(`Pushed.setMem`): a pushed block keeps its flags. -/
theorem Pushed.setMemAny {m E : Mem} {k : Nat} (h : Pushed m E k) (b : BlockId) (off : Nat) (bs : List AByte) :
    Pushed (VerifiedCC.Logic.setMem m b off bs) (VerifiedCC.Logic.setMem E b off bs) k where
  next := by rw [setMem_next, setMem_next, h.next]
  clock := by rw [setMem_clock, setMem_clock, h.clock]
  old b' hb' := by
    rw [setMem_next] at hb'
    rw [setMem_blocks, setMem_blocks, h.old b' hb']
    by_cases e : b' = b
    · subst e; rw [h.old b' hb']
    · simp [e]
  new b' h1 h2 := by
    rw [setMem_next] at h1 h2
    obtain ⟨blk, hb, hs, he, hd⟩ := h.new b' h1 h2
    rw [setMem_blocks]
    by_cases e : b' = b
    · subst e; simp only [↓reduceIte, hb, Option.map_some]; exact ⟨_, rfl, hs, he, hd⟩
    · simp only [e, ↓reduceIte]; exact ⟨blk, hb, hs, he, hd⟩
  rest := by
    have e := h.rest
    rw [setMem_eq (m := E), setMem_eq (m := m)]
    cases m; cases E
    simp only [Mem.mk.injEq] at e ⊢
    obtain ⟨-, -, -, h1, h2, h3, h4, -, h6, h7⟩ := e
    exact ⟨trivial, trivial, trivial, h1, h2, h3, h4, trivial, h6, h7⟩
  ext := by rw [setMem_extCalls, setMem_extCalls, h.ext]

/-- **The link of a frame** (module documentation): `Keeps` with no heap
or external call, `KeepsH` with them. -/
def KeepsB : Bool → Mem → Mem → Prop
  | false => Keeps
  | true => KeepsH

namespace KeepsB

@[simp] theorem false_iff {m m₂ : Mem} : KeepsB false m m₂ ↔ Keeps m m₂ := Iff.rfl
@[simp] theorem true_iff {m m₂ : Mem} : KeepsB true m m₂ ↔ KeepsH m m₂ := Iff.rfl

theorem keepsH : ∀ {hp : Bool} {m m₂ : Mem}, KeepsB hp m m₂ → KeepsH m m₂
  | false, _, _, h => KeepsH.of_keeps h
  | true, _, _, h => h

theorem of_keeps : ∀ {hp : Bool} {m m₂ : Mem}, Keeps m m₂ → KeepsB hp m m₂
  | false, _, _, h => h
  | true, _, _, h => KeepsH.of_keeps h

theorem refl {hp : Bool} {m : Mem} (h : Mem.Fresh m) : KeepsB hp m m := of_keeps (Keeps.refl h)

theorem trans : ∀ {hp : Bool} {m₁ m₂ m₃ : Mem}, KeepsB hp m₁ m₂ → KeepsB hp m₂ m₃ → KeepsB hp m₁ m₃
  | false, _, _, _, h₁, h₂ => Keeps.trans h₁ h₂
  | true, _, _, _, h₁, h₂ => KeepsH.trans h₁ h₂

theorem next_le {hp : Bool} {m m₂ : Mem} (h : KeepsB hp m m₂) : m.next ≤ m₂.next := h.keepsH.next_le
theorem old {hp : Bool} {m m₂ : Mem} (h : KeepsB hp m m₂) : ∀ b, b < m.next → m₂.blocks b = m.blocks b :=
  h.keepsH.old
theorem fresh {hp : Bool} {m m₂ : Mem} (h : KeepsB hp m m₂) : Mem.Fresh m₂ := h.keepsH.fresh
theorem clock_le {hp : Bool} {m m₂ : Mem} (h : KeepsB hp m m₂) : m.clock ≤ m₂.clock := h.keepsH.clock_le

theorem setMem_lt : ∀ {hp : Bool} {m₁ m₂ : Mem}, KeepsB hp m₁ m₂ → ∀ {b : BlockId}, b < m₁.next →
    ∀ (off : Nat) (bs : List AByte),
    KeepsB hp (VerifiedCC.Logic.setMem m₁ b off bs) (VerifiedCC.Logic.setMem m₂ b off bs)
  | false, _, _, h, _, hb, off, bs => Keeps.setMem h hb off bs
  | true, _, _, h, b, _, off, bs => KeepsH.setMem h b off bs

/-- A write made on both sides, into any block. -/
theorem setMem : ∀ {hp : Bool} {m₁ m₂ : Mem}, KeepsB hp m₁ m₂ → ∀ (b : BlockId) (off : Nat) (bs : List AByte),
    KeepsB hp (VerifiedCC.Logic.setMem m₁ b off bs) (VerifiedCC.Logic.setMem m₂ b off bs)
  | false, _, _, h, b, off, bs => Keeps.setMemAny h b off bs
  | true, _, _, h, b, off, bs => KeepsH.setMem h b off bs

theorem callN : ∀ {hp : Bool} {m m' m₂ : Mem} {k : Nat}, Mem.Fresh m → Pushed m m' k → KeepsB hp m' m₂ →
    KeepsB hp m (m₂.freeAll (List.range' m.next k))
  | false, _, _, _, _, hf, hpu, h => Keeps.callN hf hpu h
  | true, _, _, _, _, _, hpu, h => KeepsH.callN hpu h

end KeepsB

end VerifiedCC.Logic
