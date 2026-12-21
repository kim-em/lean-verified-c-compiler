/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Keeps
import TrackerTheorems.Logic.Stack

/-!
# Stores into the caller's memory, and calls of several parameters

A frame survives a store made on both sides into a block of the
caller (`Keeps.storeMem`: from `Keeps m m₂`, `Keeps (storeMem m b n v)
(storeMem m₂ b n v)`), so a call that stores into blocks of its caller
(a unit's statics) and otherwise keeps its memory keeps the caller's
memory with those stores made. Stores into one cell overwrite each other
(`storeMem_storeMem`) and stores into different blocks commute
(`storeMem_comm`), also with an allocation (`storeMem_alloc`).

`Pushed m m' k`: `m'` is `m` with the block counter and clock advanced
by `k`, its blocks below `m.next` unchanged, and blocks `b` with
`m.next ≤ b < m.next + k` that are private and have not died (their contents and
`alive` flags unconstrained; blocks from `m'.next` on unconstrained), as the
binding of `k` parameters makes it (`Pushed.push`, which allocates and
initialises each). A call whose body keeps `m'`
(`Keeps m' m₂`) keeps `m` once its `k` blocks die (`Keeps.callN`;
`Keeps.call` is the case of one).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.C.Mem

/-! ### Stores -/

/-- The bytes `storeMem` writes. -/
abbrev storeBlk (blk : Block) (n : Nat) (v : Int) : Block :=
  Mem.setBytes blk 0 ((bytesOfInt n v).map VerifiedCC.Spike.AByte.int)

theorem storeMem_blocks (m : Mem) (b : BlockId) (n : Nat) (v : Int) (b' : BlockId) :
    (storeMem m b n v).blocks b' = if b' = b then (m.blocks b).map (storeBlk · n v) else m.blocks b' := by
  unfold storeMem
  split
  · rename_i blk hb
    simp only [Mem.update]
    split
    · subst b'; simp [hb]
    · rfl
  · rename_i hb
    split
    · subst b'; simp [hb]
    · rfl

/-- `storeMem`, as a change of the blocks only. -/
theorem storeMem_def (m : Mem) (b : BlockId) (n : Nat) (v : Int) :
    storeMem m b n v = { m with blocks := fun b' => if b' = b then (m.blocks b).map (storeBlk · n v) else m.blocks b' } := by
  unfold storeMem
  split
  · rename_i blk hb
    simp only [Mem.update, hb, Option.map_some]
  · rename_i hb
    cases m
    simp only [Mem.mk.injEq, and_true]
    funext b'
    split
    · subst b'; simp_all
    · rfl

/-- `storeMem` changes only the blocks. -/
theorem storeMem_eq (m : Mem) (b : BlockId) (n : Nat) (v : Int) :
    storeMem m b n v = { m with blocks := (storeMem m b n v).blocks } := by
  unfold storeMem; split <;> rfl

theorem storeMem_clock {m : Mem} {b : BlockId} {n : Nat} {v : Int} : (storeMem m b n v).clock = m.clock := by
  unfold storeMem; split <;> rfl

theorem storeMem_extDefs' {m : Mem} {b : BlockId} {n : Nat} {v : Int} : (storeMem m b n v).extDefs = m.extDefs := by
  unfold storeMem; split <;> rfl

theorem storeBlk_storeBlk (blk : Block) (n : Nat) (v w : Int) : storeBlk (storeBlk blk n v) n w = storeBlk blk n w := by
  simp only [storeBlk, Mem.setBytes, List.length_map]
  congr 1
  funext j
  have : (bytesOfInt n v).length = (bytesOfInt n w).length := by simp [bytesOfInt]
  by_cases hj : j < (bytesOfInt n w).length <;> simp_all

/-- **A store overwrites the one before it** into the same cell. -/
theorem storeMem_storeMem (m : Mem) (b : BlockId) (n : Nat) (v w : Int) :
    storeMem (storeMem m b n v) b n w = storeMem m b n w := by
  rw [storeMem_def (storeMem m b n v), storeMem_def m b n w, storeMem_def m b n v]
  simp only
  congr 1
  funext b'
  by_cases h : b' = b
  · subst h; simp only [↓reduceIte]
    cases m.blocks b' <;> simp [storeBlk_storeBlk]
  · simp [h]

/-- **Stores into different blocks commute.** -/
theorem storeMem_comm (m : Mem) {b b' : BlockId} (hne : b ≠ b') (n n' : Nat) (v v' : Int) :
    storeMem (storeMem m b n v) b' n' v' = storeMem (storeMem m b' n' v') b n v := by
  rw [storeMem_def (storeMem m b n v), storeMem_def (storeMem m b' n' v'), storeMem_def m b n v,
    storeMem_def m b' n' v']
  simp only
  congr 1
  funext c
  by_cases h1 : c = b <;> by_cases h2 : c = b'
  · exact absurd (h1.symm.trans h2) hne
  · subst h1; simp [h2]
  · subst h2; simp [h1]
  · simp [h1, h2]

/-- **A store into an old block commutes with an allocation.** -/
theorem storeMem_alloc (m : Mem) {b : BlockId} (hb : b < m.next) (n : Nat) (v : Int) (size align : Nat)
    (ty : DeclTy) (vr : List (Nat × Nat)) (kd : BlockKind) (o : Owner) (rl : Bool) :
    ((storeMem m b n v).alloc size align ty vr kd o rl).1 = storeMem (m.alloc size align ty vr kd o rl).1 b n v := by
  have hne : b ≠ m.next := by bomega
  rw [storeMem_def, storeMem_def]
  cases m
  simp only [Mem.alloc, Mem.update, Mem.mk.injEq, and_true]
  funext c
  by_cases h1 : c = b
  · subst h1; simp [hne]
  · simp [h1]

theorem storeMem_alloc_next (m : Mem) (b : BlockId) (n : Nat) (v : Int) (size align : Nat)
    (ty : DeclTy) (vr : List (Nat × Nat)) (kd : BlockKind) (o : Owner) (rl : Bool) :
    ((storeMem m b n v).alloc size align ty vr kd o rl).2 = (m.alloc size align ty vr kd o rl).2 := by
  simp [Mem.alloc, storeMem_next]

/-- **A frame survives a write made on both sides** into a block of the
caller. -/
theorem Keeps.setMem {m₁ m₂ : Mem} (h : Keeps m₁ m₂) {b : BlockId} (hb : b < m₁.next) (off : Nat)
    (bs : List AByte) : Keeps (VerifiedCC.Logic.setMem m₁ b off bs) (VerifiedCC.Logic.setMem m₂ b off bs) where
  next_le := by rw [setMem_next, setMem_next]; exact h.next_le
  old b' hb' := by
    rw [setMem_next] at hb'
    rw [setMem_blocks, setMem_blocks, h.old b hb, h.old b' hb']
  dead b' blk hb' h' := by
    rw [setMem_next] at hb'
    have hne : b' ≠ b := by bomega
    rw [setMem_blocks_ne hne] at h'
    rw [setMem_clock]; exact h.dead b' blk hb' h'
  priv b' blk hb' h' := by
    rw [setMem_next] at hb'
    have hne : b' ≠ b := by bomega
    rw [setMem_blocks_ne hne] at h'
    exact h.priv b' blk hb' h'
  fresh := fresh_setMem h.fresh b off bs
  clock_le := by rw [setMem_clock, setMem_clock]; exact h.clock_le
  rest := by
    have e := h.rest
    rw [setMem_eq (m := m₂), setMem_eq (m := m₁)]
    cases m₁; cases m₂
    simp only [Mem.mk.injEq] at e ⊢
    obtain ⟨-, -, -, h1, h2, h3, h4, -, h6, h7⟩ := e
    exact ⟨trivial, trivial, trivial, h1, h2, h3, h4, trivial, h6, h7⟩
  ext := by rw [setMem_extDefs, setMem_extDefs]; exact h.ext

/-- **A frame survives a store made on both sides** into a block of the
caller. -/
theorem Keeps.storeMem {m₁ m₂ : Mem} (h : Keeps m₁ m₂) {b : BlockId} (hb : b < m₁.next) (n : Nat) (v : Int) :
    Keeps (VerifiedCC.Logic.storeMem m₁ b n v) (VerifiedCC.Logic.storeMem m₂ b n v) := h.setMem hb _ _

/-! ### Calls of several parameters -/

/-- **`m'` is `m` with `k` more blocks** (module documentation). -/
structure Pushed (m m' : Mem) (k : Nat) : Prop where
  next : m'.next = m.next + k
  clock : m'.clock = m.clock + k
  old : ∀ b, b < m.next → m'.blocks b = m.blocks b
  new : ∀ b, m.next ≤ b → b < m.next + k → ∃ blk, m'.blocks b = some blk ∧ blk.shared = false ∧ blk.exposed = false ∧
    blk.died = none
  rest : { m' with blocks := m.blocks, next := m.next, clock := m.clock, extDefs := m.extDefs } = m
  ext : m'.extDefs = m.extDefs

namespace Pushed

theorem refl (m : Mem) : Pushed m m 0 where
  next := rfl
  clock := rfl
  old _ _ := rfl
  new b h1 h2 := by bomega
  rest := rfl
  ext := rfl

/-- One more block: allocated at the next block, then any bytes set in
it (`setMem`, at any offset; the parameter-binding lemmas give which
bytes a parameter's cell holds). -/
theorem pushBytes {m m' : Mem} {k : Nat} (h : Pushed m m' k) (size align : Nat) (ty : DeclTy)
    (vr : List (Nat × Nat)) (kd : BlockKind) (off : Nat) (bs : List AByte) :
    Pushed m (VerifiedCC.Logic.setMem (m'.alloc size align ty vr kd .unit false).1 m'.next off bs) (k + 1) where
  next := by rw [setMem_next, alloc_next, h.next]; bomega
  clock := by rw [setMem_clock]; simp only [Mem.alloc, Mem.update, h.clock]; bomega
  old b hb := by
    have hne : b ≠ m'.next := by rw [h.next]; bomega
    rw [setMem_blocks_ne hne]; simp [Mem.alloc, Mem.update, hne, h.old b hb]
  new b h1 h2 := by
    by_cases e : b = m'.next
    · subst e
      simp [VerifiedCC.Logic.setMem, Mem.alloc, Mem.update, Mem.setBytes]
    · rw [setMem_blocks_ne e]
      simp only [Mem.alloc, Mem.update, e, ↓reduceIte]
      exact h.new b h1 (by rw [h.next] at e; bomega)
  rest := by
    have e := h.rest
    rw [setMem_eq]
    cases m; cases m'
    simp only [Mem.alloc, Mem.update, Mem.mk.injEq] at e ⊢
    obtain ⟨-, -, -, h1, h2, h3, h4, -, h6, h7⟩ := e
    exact ⟨trivial, trivial, trivial, h1, h2, h3, h4, trivial, h6, h7⟩
  ext := by rw [setMem_extDefs]; simp [Mem.alloc, Mem.update, h.ext]

/-- One more parameter: a block allocated at the next block and
initialised. -/
theorem push {m m' : Mem} {k : Nat} (h : Pushed m m' k) (size align : Nat) (ty : DeclTy) (vr : List (Nat × Nat))
    (kd : BlockKind) (n : Nat) (x : Int) :
    Pushed m (VerifiedCC.Logic.storeMem (m'.alloc size align ty vr kd .unit false).1 m'.next n x) (k + 1) :=
  h.pushBytes size align ty vr kd 0 _

end Pushed

theorem freeAll_append (m : Mem) (l₁ l₂ : List BlockId) : m.freeAll (l₁ ++ l₂) = (m.freeAll l₁).freeAll l₂ := by
  induction l₁ generalizing m with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, Mem.freeAll]
    split <;> exact ih _

/-- The blocks `s`, …, `s + j - 1` freed in turn. -/
theorem freeAll_range {m₂ : Mem} {s k : Nat} (halive : ∀ b, s ≤ b → b < s + k → ∃ blk, m₂.blocks b = some blk)
    (hnx : s + k ≤ m₂.next) :
    ∀ j, j ≤ k →
      (m₂.freeAll (List.range' s j)).next = m₂.next ∧ (m₂.freeAll (List.range' s j)).clock = m₂.clock + j ∧
      (∀ b, (b < s ∨ s + j ≤ b) → (m₂.freeAll (List.range' s j)).blocks b = m₂.blocks b) ∧
      (∀ b, s ≤ b → b < s + j → ∃ blk blk', m₂.blocks b = some blk ∧
        (m₂.freeAll (List.range' s j)).blocks b = some blk' ∧ blk'.alive = false ∧ blk'.shared = blk.shared ∧
        blk'.exposed = blk.exposed ∧ ∃ d, blk'.died = some d ∧ d < m₂.clock + j) ∧
      { m₂.freeAll (List.range' s j) with blocks := m₂.blocks, clock := m₂.clock } = m₂
  | 0, _ => ⟨rfl, rfl, fun _ _ => rfl, fun b h1 h2 => by omega, rfl⟩
  | j + 1, hj => by
    obtain ⟨hn, hc, hb, hd, hr⟩ := freeAll_range halive hnx j (by omega)
    have el : List.range' s (j + 1) = List.range' s j ++ [s + j] := by simp [List.range'_concat]
    rw [el, freeAll_append]
    obtain ⟨blk, hblk⟩ := halive (s + j) (by omega) (by omega)
    have hF : (m₂.freeAll (List.range' s j)).blocks (s + j) = some blk := by rw [hb _ (.inr (by omega)), hblk]
    simp only [Mem.freeAll, hF]
    refine ⟨by simp [Mem.free, Mem.update, hn], by simp [Mem.free, Mem.update, hc]; omega, fun b hb' => ?_,
      fun b h1 h2 => ?_, ?_⟩
    · have hne : b ≠ s + j := by omega
      simp only [Mem.free, Mem.update, hne, ↓reduceIte]
      exact hb b (by omega)
    · by_cases e : b = s + j
      · subst e
        refine ⟨blk, { blk with alive := false, died := some (m₂.freeAll (List.range' s j)).clock }, hblk,
          by simp [Mem.free, Mem.update], rfl, rfl, rfl, _, rfl, by rw [hc]; omega⟩
      · simp only [Mem.free, Mem.update, e, ↓reduceIte]
        obtain ⟨blk₁, blk₁', h₁, h₁', ha, hs, he, d, hdd, hlt⟩ := hd b h1 (by omega)
        exact ⟨blk₁, blk₁', h₁, h₁', ha, hs, he, d, hdd, by omega⟩
    · have e := hr
      revert e
      generalize m₂.freeAll (List.range' s j) = F
      intro e
      cases F; cases m₂
      simp only [Mem.free, Mem.update, Mem.mk.injEq] at e ⊢
      obtain ⟨-, h0, -, h1, h2, h3, h4, h5, h6, h7⟩ := e
      exact ⟨trivial, h0, trivial, h1, h2, h3, h4, h5, h6, h7⟩

/-- **A whole call of `k` parameters**: the callee's parameter blocks,
pushed onto `m` (`Pushed`), whatever the body does in between that keeps
them (`Keeps m' m₂`), die at the return, in order. -/
theorem Keeps.callN {m m' m₂ : Mem} {k : Nat} (hf : Mem.Fresh m) (hp : Pushed m m' k) (h : Keeps m' m₂) :
    Keeps m (m₂.freeAll (List.range' m.next k)) := by
  have hnx : m.next + k ≤ m₂.next := by have := h.next_le; rw [hp.next] at this; exact this
  have halive : ∀ b, m.next ≤ b → b < m.next + k → ∃ blk, m₂.blocks b = some blk := by
    intro b h1 h2
    obtain ⟨blk, hb, -⟩ := hp.new b h1 h2
    exact ⟨blk, by rw [h.old b (by rw [hp.next]; exact h2), hb]⟩
  obtain ⟨hn, hc, hb, hd, hr⟩ := freeAll_range halive hnx k (Nat.le_refl _)
  have hcl := h.clock_le; rw [hp.clock] at hcl
  refine ⟨?_, fun b hlt => ?_, fun b blk hb' h' => ?_, fun b blk hb' h' => ?_, fun b hb' => ?_, ?_, ?_, ?_⟩
  · rw [hn]; bomega
  · rw [hb b (.inl hlt), h.old b (by rw [hp.next]; bomega), hp.old b hlt]
  · by_cases hin : b < m.next + k
    · obtain ⟨blk₁, blk₁', -, h₁', ha, -, -, d, hdd, hlt⟩ := hd b hb' hin
      rw [h₁'] at h'; cases h'
      exact ⟨ha, d, hdd, by rw [hc]; exact hlt⟩
    · rw [hb b (.inr (by bomega))] at h'
      obtain ⟨ha, d, hdd, hlt⟩ := h.dead b blk (by rw [hp.next]; bomega) h'
      exact ⟨ha, d, hdd, by rw [hc]; bomega⟩
  · by_cases hin : b < m.next + k
    · obtain ⟨blk₁, blk₁', h₁, h₁', -, hs, he, -⟩ := hd b hb' hin
      rw [h₁'] at h'; cases h'
      obtain ⟨blk₀, hb₀, hs₀, he₀, -⟩ := hp.new b hb' hin
      rw [h.old b (by rw [hp.next]; exact hin), hb₀] at h₁; cases h₁
      exact ⟨hs.trans hs₀, he.trans he₀⟩
    · rw [hb b (.inr (by bomega))] at h'
      exact h.priv b blk (by rw [hp.next]; bomega) h'
  · rw [hn] at hb'
    rw [hb b (.inr (by bomega))]
    exact h.fresh b hb'
  · rw [hc]; have := h.clock_le; rw [hp.clock] at this; bomega
  · have e₁ := hp.rest; have e₂ := h.rest
    revert hr
    generalize m₂.freeAll (List.range' m.next k) = F
    intro hr
    cases m; cases m'; cases m₂; cases F
    simp only [Mem.mk.injEq] at e₁ e₂ hr ⊢
    obtain ⟨-, -, -, h1, h2, h3, h4, -, h6, h7, h8, h9⟩ := e₁
    obtain ⟨-, -, -, g1, g2, g3, g4, -, g6, g7, g8, g9⟩ := e₂
    obtain ⟨-, f0, -, f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := hr
    exact ⟨trivial, trivial, trivial, f1.trans (g1.trans h1), f2.trans (g2.trans h2), f3.trans (g3.trans h3),
      f4.trans (g4.trans h4), trivial, f6.trans (g6.trans h6), f7.trans (g7.trans h7), f8.trans (g8.trans h8),
      f9.trans (g9.trans h9)⟩
  · rw [← hp.ext, ← h.ext]
    have := congrArg Mem.extDefs hr
    exact this

/-- **The parameter blocks die at the return**, keeping a consistent
placement (`Keeps.call_consistent` for one). -/
theorem Keeps.callN_consistent {m m' m₂ : Mem} {k : Nat} {pl : BlockId → Nat} (hp : Pushed m m' k)
    (h : Keeps m' m₂) (hc : Consistent m₂ pl) : Consistent (m₂.freeAll (List.range' m.next k)) pl := by
  have hnx : m.next + k ≤ m₂.next := by have := h.next_le; rw [hp.next] at this; exact this
  suffices ∀ j, j ≤ k → Consistent (m₂.freeAll (List.range' m.next j)) pl from this k (Nat.le_refl _)
  intro j
  induction j with
  | zero => intro _; exact hc
  | succ j ih =>
    intro hj
    have hj' := ih (by omega)
    have el : List.range' m.next (j + 1) = List.range' m.next j ++ [m.next + j] := by simp [List.range'_concat]
    rw [el, freeAll_append]
    have halive : ∀ b, m.next ≤ b → b < m.next + k → ∃ blk, m₂.blocks b = some blk := by
      intro b h1 h2
      obtain ⟨blk, hb, -⟩ := hp.new b h1 h2
      exact ⟨blk, by rw [h.old b (by rw [hp.next]; exact h2), hb]⟩
    obtain ⟨-, -, hb, -⟩ := freeAll_range halive hnx j (by omega)
    obtain ⟨blk, hblk, -, -, hdn⟩ := hp.new (m.next + j) (by bomega) (by bomega)
    have hF : (m₂.freeAll (List.range' m.next j)).blocks (m.next + j) = some blk := by
      rw [hb _ (.inr (by bomega)), h.old _ (by rw [hp.next]; bomega), hblk]
    simp only [Mem.freeAll, hF]
    exact consistent_free hj' hF hdn

/-! ### Stores into given blocks -/

/-- **`m'` is `m` with stores into the blocks `S`**, any number, in any
order. -/
inductive Stores (S : List BlockId) (m : Mem) : Mem → Prop
  | refl : Stores S m m
  | store {m' b n v} : Stores S m m' → b ∈ S → Stores S m (VerifiedCC.Logic.storeMem m' b n v)

namespace Stores

variable {S : List BlockId}

theorem trans {m₁ m₂ m₃ : Mem} (h₁ : Stores S m₁ m₂) (h₂ : Stores S m₂ m₃) : Stores S m₁ m₃ := by
  induction h₂ with
  | refl => exact h₁
  | store _ hb ih => exact .store ih hb

theorem next {m m' : Mem} (h : Stores S m m') : m'.next = m.next := by
  induction h with
  | refl => rfl
  | store _ _ ih => rw [storeMem_next, ih]

/-- **A frame, then stores**: stores after a frame are stores before it,
made on both sides. -/
theorem keeps {m₂ M m₃ : Mem} (hk : Keeps m₂ M) (hs : Stores S M m₃) (hS : ∀ b ∈ S, b < m₂.next) :
    ∃ m'', Stores S m₂ m'' ∧ Keeps m'' m₃ := by
  induction hs with
  | refl => exact ⟨m₂, .refl, hk⟩
  | @store m' b n v _ hb ih =>
    obtain ⟨m'', hs'', hk''⟩ := ih
    refine ⟨_, .store hs'' hb, hk''.storeMem ?_ n v⟩
    rw [hs''.next]; exact hS b hb

theorem blocks_notMem {m m' : Mem} (h : Stores S m m') {b : BlockId} (hb : b ∉ S) : m'.blocks b = m.blocks b := by
  induction h with
  | refl => rfl
  | @store m' b' n v _ hb' ih =>
    rw [storeMem_blocks_ne (fun e => hb (by rw [e]; exact hb')), ih]

theorem cellVal_notMem {m m' : Mem} (h : Stores S m m') {b : BlockId} (hb : b ∉ S) (n : Nat) (s : Bool) (al : Nat) :
    cellVal m' b n s al = cellVal m b n s al := by
  simp only [cellVal, h.blocks_notMem hb]

theorem fresh {m m' : Mem} (h : Stores S m m') (hf : Mem.Fresh m) : Mem.Fresh m' := by
  induction h with
  | refl => exact hf
  | store _ _ ih => exact fresh_storeMem ih _ _ _

theorem clocked {m m' : Mem} (h : Stores S m m') (hc : Clocked m) : Clocked m' := by
  induction h with
  | refl => exact hc
  | store _ _ ih => exact clocked_storeMem ih _ _ _

theorem consBelow {m m' : Mem} {N : Nat} (h : Stores S m m') (hc : ConsBelow m N) : ConsBelow m' N := by
  induction h with
  | refl => exact hc
  | store _ _ ih => exact consBelow_storeMem ih _ _ _

theorem consistent {m m' : Mem} {pl : BlockId → Nat} (h : Stores S m m') (hc : Consistent m pl) : Consistent m' pl := by
  induction h with
  | refl => exact hc
  | store _ _ ih => exact consistent_storeMem ih _ _ _

theorem placedBelow {m m' : Mem} {pl : BlockId → Nat} {X : Nat} (h : Stores S m m') (hb : Below m pl X) : Below m' pl X := by
  induction h with
  | refl => exact hb
  | store _ _ ih => exact below_storeMem ih _ _ _

end Stores

/-- A write into a block below the pushed ones, made on both sides. -/
theorem Pushed.setMem {m E : Mem} {k : Nat} (h : Pushed m E k) {b : BlockId} (hb : b < m.next) (off : Nat)
    (bs : List AByte) : Pushed (VerifiedCC.Logic.setMem m b off bs) (VerifiedCC.Logic.setMem E b off bs) k where
  next := by rw [setMem_next, setMem_next, h.next]
  clock := by rw [setMem_clock, setMem_clock, h.clock]
  old b' hb' := by
    rw [setMem_next] at hb'
    rw [setMem_blocks, setMem_blocks, h.old b hb, h.old b' hb']
  new b' h1 h2 := by
    rw [setMem_next] at h1 h2
    have hne : b' ≠ b := by bomega
    rw [setMem_blocks_ne hne]; exact h.new b' h1 h2
  rest := by
    have e := h.rest
    rw [setMem_eq (m := E), setMem_eq (m := m)]
    cases m; cases E
    simp only [Mem.mk.injEq] at e ⊢
    obtain ⟨-, -, -, h1, h2, h3, h4, -, h6, h7⟩ := e
    exact ⟨trivial, trivial, trivial, h1, h2, h3, h4, trivial, h6, h7⟩
  ext := by rw [setMem_extDefs, setMem_extDefs, h.ext]

theorem Pushed.storeMem {m E : Mem} {k : Nat} (h : Pushed m E k) {b : BlockId} (hb : b < m.next) (n : Nat) (v : Int) :
    Pushed (VerifiedCC.Logic.storeMem m b n v) (VerifiedCC.Logic.storeMem E b n v) k := h.setMem hb _ _

/-- **Stores after a push into blocks below the pushed ones** can be
made before the push. -/
theorem Stores.pushed {S : List BlockId} {m E m' : Mem} {k : Nat} (hp : Pushed m E k) (hs : Stores S E m')
    (hS : ∀ b ∈ S, b < m.next) : ∃ m₀, Stores S m m₀ ∧ Pushed m₀ m' k := by
  induction hs with
  | refl => exact ⟨m, .refl, hp⟩
  | @store m' b n v _ hb ih =>
    obtain ⟨m₀, hs₀, hp₀⟩ := ih
    refine ⟨_, .store hs₀ hb, hp₀.storeMem ?_ n v⟩
    rw [hs₀.next]; exact hS b hb

theorem freeAll_blocks_notMem : ∀ (m : Mem) (bs : List BlockId) {b : BlockId}, b ∉ bs →
    (m.freeAll bs).blocks b = m.blocks b
  | _, [], _, _ => rfl
  | m, b' :: bs, b, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [Mem.freeAll]
    split
    · rw [freeAll_blocks_notMem _ bs h.2]; simp [Mem.free, Mem.update, h.1]
    · exact freeAll_blocks_notMem m bs h.2

theorem cellVal_freeAll {m : Mem} {bs : List BlockId} {b : BlockId} (h : b ∉ bs) (n : Nat) (s : Bool) (al : Nat) :
    cellVal (m.freeAll bs) b n s al = cellVal m b n s al := by
  simp only [cellVal, freeAll_blocks_notMem m bs h]

end VerifiedCC.Logic
