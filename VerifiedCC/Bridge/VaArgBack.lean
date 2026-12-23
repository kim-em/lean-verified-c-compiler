/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.VaArg

/-!
# The memory bridge: `va_arg`'s reads, back from a placement

A read at `fixA ta S m` that reveals only blocks of `S` is a read at `m`
that reveals them at their target addresses (`Mem.Reveal`, `Mem.Expose`,
`Mem.PtrToInt`, `Mem.RevealDead`, `Mem.RevealPtr`, `Mem.ExposeFrags`,
`Mem.RevealFrags`): to a memory `m'` with `fixA ta S m' = ` the read's,
keeping `MemInv`. Each `_back` lemma states this for one relation.
-/

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {f : FMem}

/-! ### Determinism of the reveals at a given address -/

theorem reveal_det {m m₁ m₂ : Mem} {b : BlockId} {a : Nat} (h₁ : Mem.Reveal m b m₁ a) (h₂ : Mem.Reveal m b m₂ a) :
    m₁ = m₂ := by
  cases h₁ with
  | known hb _ ha =>
    cases h₂ with
    | known => rfl
    | fresh hb' _ hn => rw [hb] at hb'; cases hb'; rw [ha] at hn; cases hn
  | fresh hb _ hn =>
    cases h₂ with
    | known hb' _ ha => rw [hb] at hb'; cases hb'; rw [ha] at hn; cases hn
    | fresh hb' => rw [hb] at hb'; cases hb'; rfl

theorem expose_det {m m₁ m₂ : Mem} {b : BlockId} {a : Nat} (h₁ : Mem.Expose m b m₁ a) (h₂ : Mem.Expose m b m₂ a) :
    m₁ = m₂ := by
  cases h₁ with
  | mk hr hb =>
    cases h₂ with
    | mk hr' hb' =>
      cases reveal_det hr hr'
      rw [hb] at hb'; cases hb'; rfl

/-! ### `fixA` after a reveal at the target address -/

/-- Revealing a block of `S` at its target address changes nothing
`fixA` shows. -/
theorem fixA_reveal {S : List BlockId} {m : Mem} {b : BlockId} {blk : Block} {a : Nat} (hS : b ∈ S)
    (hb : m.blocks b = some blk) (hn : blk.addr = none) (ha : ta b = some a) :
    fixA ta S (m.update b { blk with addr := some a }) = fixA ta S m := by
  simp only [fixA, Mem.update]
  congr 1; funext b'
  by_cases e : b' = b
  · subst e
    simp only [hb, ↓reduceIte, Option.map_some, Option.some.injEq]
    rw [fixBlk_of_addr (by simp)]
    unfold fixBlk; simp [hS, hn, ha]
  · simp [e]

/-- `fixA` at a block of `S`: placed at its target. -/
theorem fixA_blocks_mem {S : List BlockId} {m : Mem} (hI : MemInv ta m f) {b : BlockId} (hS : b ∈ S)
    {blk : Block} (hb : m.blocks b = some blk) :
    ∃ a, ta b = some a ∧ (fixA ta S m).blocks b = some { blk with addr := some a } := by
  obtain ⟨a, ha, -⟩ := hI.placed b blk hb
  refine ⟨a, ha, ?_⟩
  simp only [fixA_blocks, hb, Option.map_some, Option.some.injEq]
  cases hn : blk.addr with
  | none => unfold fixBlk; simp [hS, hn, ha]
  | some a' =>
    rw [fixBlk_of_addr (by simp [hn])]
    have := hI.revealed b blk a' hb hn; rw [ha] at this; cases this
    cases blk; simp_all

theorem fixA_blocks_some {S : List BlockId} {m : Mem} {b : BlockId} {blkM : Block}
    (h : (fixA ta S m).blocks b = some blkM) : ∃ blk, m.blocks b = some blk ∧ blkM = fixBlk ta S b blk := by
  simp only [fixA_blocks] at h
  cases hb : m.blocks b with
  | none => simp [hb] at h
  | some blk => simp [hb] at h; exact ⟨blk, rfl, h.symm⟩

theorem fixBlk_alive (S : List BlockId) (b : BlockId) (blk : Block) : (fixBlk ta S b blk).alive = blk.alive := by
  obtain ⟨a, e⟩ := fixBlk_eq (ta := ta) S b blk; rw [e]

theorem fixBlk_size (S : List BlockId) (b : BlockId) (blk : Block) : (fixBlk ta S b blk).size = blk.size := by
  obtain ⟨a, e⟩ := fixBlk_eq (ta := ta) S b blk; rw [e]

theorem fixA_livePtr (S : List BlockId) (m : Mem) (p : Ptr) : Mem.LivePtr (fixA ta S m) p ↔ Mem.LivePtr m p := by
  have h : ∀ b, Mem.isAlive (fixA ta S m) b ↔ Mem.isAlive m b := by
    intro b
    simp only [Mem.isAlive, fixA_blocks]
    constructor
    · rintro ⟨blk, hb, hal⟩
      cases e : m.blocks b with
      | none => simp [e] at hb
      | some blk' => simp [e] at hb; subst hb; exact ⟨blk', rfl, by rwa [fixBlk_alive] at hal⟩
    · rintro ⟨blk, hb, hal⟩; exact ⟨fixBlk ta S b blk, by simp [hb], by rwa [fixBlk_alive]⟩
  cases p with
  | blk b => exact h b
  | addr => exact Iff.rfl
  | amb b₁ b₂ => exact h b₂

theorem norm_norm (m : Mem) (p : Ptr) : m.norm (m.norm p) = m.norm p := by
  cases p with
  | amb b₁ b₂ i s =>
    cases h : m.choiceOf i with
    | some c => cases c <;> simp [Mem.norm, h]
    | none =>
      cases h₂ : m.aliveB b₂ <;> cases h₁ : m.aliveB b₁ <;> simp [Mem.norm, h, h₁, h₂]
  | _ => rfl

/-- Block `b` of `m`, if any, has an address. -/
def Addressed (m : Mem) (b : BlockId) : Prop := ∀ blk, m.blocks b = some blk → blk.addr.isSome

theorem Grow.addressed {m m' : Mem} (hg : Grow m m') {b : BlockId} (h : Addressed m b) : Addressed m' b := by
  intro blk' hb'
  cases hb : m.blocks b with
  | none => exact absurd ((hg.none_iff b).2 hb) (by simp [hb'])
  | some blk =>
    obtain ⟨addr, e, s, h', -, ha, -⟩ := hg.same b blk hb
    rw [hb'] at h'; cases h'
    obtain ⟨a, ha'⟩ := Option.isSome_iff_exists.1 (h blk hb)
    simp [Block.flags, ha a ha']

theorem reveal_addressed {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Reveal m b m' a) : Addressed m' b := by
  intro blk hb
  cases h with
  | known hb' _ ha => rw [hb] at hb'; cases hb'; simp [ha]
  | fresh => simp [Mem.update] at hb; subst hb; simp

theorem expose_addressed {m m' : Mem} {b : BlockId} {a : Nat} (h : Mem.Expose m b m' a) : Addressed m' b := by
  intro blk hb
  cases h with
  | mk hr hb₁ =>
    simp [Mem.update] at hb; subst hb
    simpa using reveal_addressed hr _ hb₁

/-- The blocks a read of a fragment of `p` as an integer byte reveals,
at `m` (`Mem.ExposeFrags`, `Mem.RevealFrags`): `p`'s block, or the
upper block of an ambiguous `p` if it is alive (a dead one's fragment
reveals nothing, `Mem.RevealDead.other`). -/
def blkList (m : Mem) (p : Ptr) : List BlockId :=
  match m.norm p with
  | .blk b _ _ => [b]
  | .amb _ b₂ _ _ => if m.aliveB b₂ then [b₂] else []
  | .addr _ => []

/-- The blocks of the fragments of `bs` (`blkList`). -/
def fragBlocks (m : Mem) (bs : List AByte) : List BlockId :=
  bs.flatMap fun x => match x with
    | .frag p _ => blkList m p
    | _ => []

theorem mem_fragBlocks {m : Mem} {bs : List AByte} {p : Ptr} {i : Nat} (h : (.frag p i : AByte) ∈ bs) {b : BlockId}
    (hb : b ∈ blkList m p) : b ∈ fragBlocks m bs :=
  List.mem_flatMap.2 ⟨_, h, hb⟩

theorem blkList_grow {m m' : Mem} (hg : Grow m m') (p : Ptr) : blkList m' p = blkList m p := by
  unfold blkList; rw [hg.norm]
  split <;> simp [hg.aliveB]

theorem fixA_blkList (S : List BlockId) (m : Mem) (p : Ptr) : blkList (fixA ta S m) p = blkList m p := by
  unfold blkList; rw [fixA_norm]
  split <;> simp [fixA_aliveB]

namespace MemInv

variable {m : Mem}

/-! ### Back from `fixA` -/

/-- **A reveal of a block of `S`** at `fixA ta S m` is one at `m` at the
target address. -/
theorem reveal_back (hI : MemInv ta m f) {S : List BlockId} {b : BlockId} (hS : b ∈ S) {M' : Mem} {a : Nat}
    (h : Mem.Reveal (fixA ta S m) b M' a) :
    ∃ m', Mem.Reveal m b m' a ∧ MemInv ta m' f ∧ Grow m m' ∧ fixA ta S m' = M' ∧
      ∃ blk', m'.blocks b = some blk' ∧ blk'.addr = some a := by
  cases h with
  | @known blkM _ hbM hal ha =>
    obtain ⟨blk, hb, -⟩ := fixA_blocks_some hbM
    obtain ⟨a₀, hta₀, hbM'⟩ := fixA_blocks_mem hI hS hb
    rw [hbM'] at hbM; have e := Option.some.inj hbM; subst e
    obtain ⟨a', m', hta, hR, hI', hg, blk', hb', ha', -⟩ := hI.reveal_exists hb hal
    rw [hta] at hta₀; cases hta₀
    simp at ha; subst ha
    refine ⟨m', hR, hI', hg, ?_, blk', hb', ha'⟩
    cases hR with
    | known => rfl
    | fresh hb₁ _ hn _ => rw [hb] at hb₁; cases hb₁; exact fixA_reveal hS hb hn hta
  | @fresh blkM _ hbM _ hn =>
    obtain ⟨blk, hb, -⟩ := fixA_blocks_some hbM
    obtain ⟨a₀, -, hbM'⟩ := fixA_blocks_mem hI hS hb
    rw [hbM'] at hbM; have e := Option.some.inj hbM; subst e; simp at hn

/-- **An exposure of a block of `S`** at `fixA ta S m` is one at `m`. -/
theorem expose_back (hI : MemInv ta m f) {S : List BlockId} {b : BlockId} (hS : b ∈ S) {M' : Mem} {a : Nat}
    (h : Mem.Expose (fixA ta S m) b M' a) :
    ∃ m', Mem.Expose m b m' a ∧ MemInv ta m' f ∧ Grow m m' ∧ fixA ta S m' = M' := by
  cases h with
  | @mk M₁ blkM₁ _ hr hbM₁ =>
    obtain ⟨m₁, hR, hI₁, hg₁, e₁, blk₁, hb₁, ha₁⟩ := hI.reveal_back hS hr
    subst e₁
    rw [fixA_blocks, hb₁, Option.map_some, Option.some.injEq, fixBlk_of_addr (by simp [ha₁])] at hbM₁
    subst hbM₁
    have hal₁ : blk₁.alive = true := by
      cases hR with
      | known hb hal ha => rw [hb] at hb₁; cases hb₁; exact hal
      | fresh hb hal _ _ => simp [Mem.update] at hb₁; subst hb₁; exact hal
    have hE : Mem.Expose m b (m₁.update b { blk₁ with exposed := true }) a := .mk hR hb₁
    obtain ⟨a', m', hta, hE', hI', hg', -⟩ := hI.expose_exists (blk := _) (Classical.choose_spec
      (show ∃ blk, m.blocks b = some blk ∧ blk.alive = true from by
        cases hR with
        | known hb hal _ => exact ⟨_, hb, hal⟩
        | fresh hb hal _ _ => exact ⟨_, hb, hal⟩)).1
      (Classical.choose_spec (show ∃ blk, m.blocks b = some blk ∧ blk.alive = true from by
        cases hR with
        | known hb hal _ => exact ⟨_, hb, hal⟩
        | fresh hb hal _ _ => exact ⟨_, hb, hal⟩)).2
    have : a' = a := by
      have := hI₁.revealed b blk₁ a hb₁ ha₁; rw [hta] at this; exact (Option.some.inj this)
    subst this
    cases expose_det hE hE'
    refine ⟨_, hE, hI', hg', ?_⟩
    rw [fixA_update, fixBlk_of_addr (by simp [ha₁])]

/-- **A pointer-to-integer conversion** at `fixA ta S m` whose block is in
`S` is one at `m`. -/
theorem ptrToInt_back (hI : MemInv ta m f) {S : List BlockId} {q : Ptr}
    (hS : ∀ b ∈ blkList m q, b ∈ S) (hq : m.norm q = q) {M' : Mem} {v : BitVec 64}
    (h : Mem.PtrToInt (fixA ta S m) q M' v) :
    ∃ m', Mem.PtrToInt m q m' v ∧ MemInv ta m' f ∧ Grow m m' ∧ fixA ta S m' = M' ∧
      ∀ b ∈ blkList m q, Addressed m' b := by
  cases h with
  | @blk b off s _ _ blkM hbM hoff he =>
    have hb' : b ∈ blkList m (.blk b off s) := by simp [blkList, hq]
    obtain ⟨blk, hb, rfl⟩ := fixA_blocks_some hbM
    obtain ⟨m', hE, hI', hg, e⟩ := hI.expose_back (hS b hb') he
    refine ⟨m', .blk hb (by rwa [fixBlk_size] at hoff) hE, hI', hg, e, fun b₀ hb₀ => ?_⟩
    simp [blkList, hq] at hb₀; subst hb₀; exact expose_addressed hE
  | addr => exact ⟨m, .addr, hI, Grow.refl m, rfl, fun b hb => by simp [blkList, hq] at hb⟩
  | @amb b₁ b₂ i s _ _ he =>
    have hal : m.aliveB b₂ = true := by
      cases he with
      | mk hr _ =>
        cases hr with
        | known hb hal _ | fresh hb hal _ _ =>
          rw [← fixA_aliveB (ta := ta) S]; simp only [Mem.aliveB]; rw [hb]; exact hal
    have hb' : b₂ ∈ blkList m (.amb b₁ b₂ i s) := by simp [blkList, hq, hal]
    obtain ⟨m', hE, hI', hg, e⟩ := hI.expose_back (hS b₂ hb') he
    refine ⟨m', .amb hE, hI', hg, e, fun b₀ hb₀ => ?_⟩
    simp [blkList, hq, hal] at hb₀; subst hb₀; exact expose_addressed hE

/-- **A reveal of a pointer's block** at `fixA ta S m` whose block is in
`S` is one at `m`. -/
theorem revealPtr_back (hI : MemInv ta m f) {S : List BlockId} {q : Ptr}
    (hS : ∀ b ∈ blkList m q, b ∈ S) (hq : m.norm q = q) {M' : Mem}
    (h : Mem.RevealPtr (fixA ta S m) q M') :
    ∃ m', Mem.RevealPtr m q m' ∧ MemInv ta m' f ∧ Grow m m' ∧ fixA ta S m' = M' ∧
      ∀ b ∈ blkList m q, Addressed m' b := by
  cases h with
  | @blk b off s _ _ hr =>
    have hb' : b ∈ blkList m (.blk b off s) := by simp [blkList, hq]
    obtain ⟨m', hR, hI', hg, e, -⟩ := hI.reveal_back (hS b hb') hr
    refine ⟨m', .blk hR, hI', hg, e, fun b₀ hb₀ => ?_⟩
    simp [blkList, hq] at hb₀; subst hb₀; exact reveal_addressed hR
  | addr => exact ⟨m, .addr, hI, Grow.refl m, rfl, fun b hb => by simp [blkList, hq] at hb⟩
  | @amb b₁ b₂ i s _ _ hr =>
    have hal : m.aliveB b₂ = true := by
      cases hr with
      | known hb hal _ | fresh hb hal _ _ =>
        rw [← fixA_aliveB (ta := ta) S]; simp only [Mem.aliveB]; rw [hb]; exact hal
    have hb' : b₂ ∈ blkList m (.amb b₁ b₂ i s) := by simp [blkList, hq, hal]
    obtain ⟨m', hR, hI', hg, e, -⟩ := hI.reveal_back (hS b₂ hb') hr
    refine ⟨m', .amb hR, hI', hg, e, fun b₀ hb₀ => ?_⟩
    simp [blkList, hq, hal] at hb₀; subst hb₀; exact reveal_addressed hR

/-- **A dead block's reveal** at `fixA ta S m` is one at `m`, at the
target address. -/
theorem revealDead_back (hI : MemInv ta m f) {S : List BlockId} {q : Ptr}
    (hS : ∀ b ∈ blkList m q, b ∈ S) (hq : m.norm q = q) (hl : ¬ Mem.LivePtr m q) {M' : Mem}
    (h : Mem.RevealDead (fixA ta S m) q M') :
    ∃ m', Mem.RevealDead m q m' ∧ MemInv ta m' f ∧ Grow m m' ∧ fixA ta S m' = M' ∧
      ∀ b ∈ blkList m q, Addressed m' b := by
  cases h with
  | @known b off s blkM _ hbM _ _ =>
    have hbS : b ∈ S := hS b (by simp [blkList, hq])
    obtain ⟨blk, hb, -⟩ := fixA_blocks_some hbM
    obtain ⟨m', hD, hI', hg⟩ := hI.revealDead_exists hl
    have hlist : ∀ b₀ ∈ blkList m (.blk b off s), b₀ = b := by intro b₀ h; simpa [blkList, hq] using h
    cases hD with
    | known hb₁ hal₁ ha =>
      rw [hb] at hb₁; cases hb₁
      refine ⟨m, .known hb hal₁ ha, hI, Grow.refl m, rfl, fun b₀ h₀ => ?_⟩
      cases hlist b₀ h₀
      intro blk' hb'; rw [hb] at hb'; cases hb'; simp [ha]
    | @fresh _ _ _ blk₁ a₂ hb₁ hal₁ hn₁ hda =>
      rw [hb] at hb₁; cases hb₁
      have hta : ta b = some a₂ := hI'.revealed b _ a₂ (Mem.update_self _ _ _) rfl
      refine ⟨_, .fresh hb hal₁ hn₁ hda, hI', hg, fixA_reveal hbS hb hn₁ hta, fun b₀ h₀ => ?_⟩
      cases hlist b₀ h₀
      intro blk' hb'; rw [Mem.update_self] at hb'; cases hb'; simp
    | none hb₁ => rw [hb] at hb₁; cases hb₁
    | other ho => exact absurd rfl (ho b off s)
  | @fresh b off s blkM _ hbM _ hn =>
    obtain ⟨blk, hb, -⟩ := fixA_blocks_some hbM
    obtain ⟨a₀, -, hbM'⟩ := fixA_blocks_mem hI (hS b (by simp [blkList, hq])) hb
    rw [hbM'] at hbM; have e := Option.some.inj hbM; subst e; simp at hn
  | @none b off s hbM =>
    have hb : m.blocks b = none := by simpa using hbM
    refine ⟨m, .none hb, hI, Grow.refl m, rfl, fun b₀ h₀ => ?_⟩
    simp [blkList, hq] at h₀; subst h₀; intro blk h; rw [hb] at h; cases h
  | other ho =>
    refine ⟨m, .other ho, hI, Grow.refl m, rfl, fun b₀ h₀ => ?_⟩
    cases q with
    | blk b off s => exact absurd rfl (ho b off s)
    | addr => simp [blkList, hq] at h₀
    | amb b₁ b₂ i s =>
      have hd : m.aliveB b₂ = false := by
        cases e : m.aliveB b₂
        · rfl
        · exfalso; apply hl
          simp only [Mem.aliveB] at e
          cases hb : m.blocks b₂ with
          | none => simp [hb] at e
          | some blk => simp [hb] at e; exact ⟨blk, hb, e⟩
      simp [blkList, hq, hd] at h₀

theorem blkList_norm (m : Mem) (p : Ptr) : blkList m (m.norm p) = blkList m p := by
  unfold blkList; rw [norm_norm]

theorem fragBlocks_cons_frag {m : Mem} {p : Ptr} {i : Nat} {bs : List AByte} :
    fragBlocks m (.frag p i :: bs) = blkList m p ++ fragBlocks m bs := rfl

theorem fragBlocks_cons_other {m : Mem} {x : AByte} {bs : List AByte} (hx : ∀ p i, x ≠ .frag p i) :
    fragBlocks m (x :: bs) = fragBlocks m bs := by
  cases x with
  | frag p i => exact absurd rfl (hx p i)
  | _ => rfl

theorem fragBlocks_grow {m m' : Mem} (hg : Grow m m') (bs : List AByte) : fragBlocks m' bs = fragBlocks m bs := by
  unfold fragBlocks; congr 1; funext x; cases x <;> simp [blkList_grow hg]

theorem fragBlocks_fixA (S : List BlockId) (m : Mem) (bs : List AByte) :
    fragBlocks (fixA ta S m) bs = fragBlocks m bs := by
  unfold fragBlocks; congr 1; funext x; cases x <;> simp [fixA_blkList]

/-- **Exposing fragments** at `fixA ta S m`, all of whose blocks are in
`S`, is exposing them at `m` at their target addresses; their blocks
are then placed. -/
theorem exposeFrags_back : ∀ (bs : List AByte) {m : Mem}, MemInv ta m f → ∀ {S : List BlockId},
    (∀ b ∈ fragBlocks m bs, b ∈ S) → ∀ {M' : Mem}, Mem.ExposeFrags (fixA ta S m) bs M' →
    ∃ m', Mem.ExposeFrags m bs m' ∧ MemInv ta m' f ∧ Grow m m' ∧ fixA ta S m' = M' ∧
      ∀ b ∈ fragBlocks m bs, Addressed m' b
  | [], m, hI, S, _, M', h => by
    generalize hM : fixA ta S m = M at h
    cases h
    exact ⟨m, .nil, hI, Grow.refl m, hM, by simp [fragBlocks]⟩
  | x :: bs, m, hI, S, hS, M', h => by
    generalize hM : fixA ta S m = M at h
    cases h with
    | @fragLive _ M₁ _ p i _ v hl hp hrest =>
      subst hM
      rw [fixA_norm] at hl hp
      rw [fixA_livePtr] at hl
      rw [fragBlocks_cons_frag] at hS ⊢
      obtain ⟨m₁, hp₁, hI₁, hg₁, e₁, ha₁⟩ := hI.ptrToInt_back (q := m.norm p)
        (fun b hb => hS b (List.mem_append_left _ (by rwa [blkList_norm] at hb))) (norm_norm m p) hp
      subst e₁
      obtain ⟨m', hE, hI', hg', e', ha'⟩ := exposeFrags_back bs hI₁ (S := S)
        (fun b hb => hS b (List.mem_append_right _ (by rwa [fragBlocks_grow hg₁] at hb))) hrest
      refine ⟨m', .fragLive hl hp₁ hE, hI', hg₁.trans hg', e', fun b hb => ?_⟩
      rcases List.mem_append.1 hb with hb | hb
      · exact hg'.addressed (ha₁ b (by rwa [blkList_norm]))
      · exact ha' b (by rwa [fragBlocks_grow hg₁])
    | @fragDead _ M₁ _ p i _ hl hd hrest =>
      subst hM
      rw [fixA_norm] at hl hd
      rw [fixA_livePtr] at hl
      rw [fragBlocks_cons_frag] at hS ⊢
      obtain ⟨m₁, hd₁, hI₁, hg₁, e₁, ha₁⟩ := hI.revealDead_back (q := m.norm p)
        (fun b hb => hS b (List.mem_append_left _ (by rwa [blkList_norm] at hb))) (norm_norm m p) hl hd
      subst e₁
      obtain ⟨m', hE, hI', hg', e', ha'⟩ := exposeFrags_back bs hI₁ (S := S)
        (fun b hb => hS b (List.mem_append_right _ (by rwa [fragBlocks_grow hg₁] at hb))) hrest
      refine ⟨m', .fragDead hl hd₁ hE, hI', hg₁.trans hg', e', fun b hb => ?_⟩
      rcases List.mem_append.1 hb with hb | hb
      · exact hg'.addressed (ha₁ b (by rwa [blkList_norm]))
      · exact ha' b (by rwa [fragBlocks_grow hg₁])
    | other hx hrest =>
      subst hM
      rw [fragBlocks_cons_other hx] at hS ⊢
      obtain ⟨m', hE, hI', hg', e', ha'⟩ := exposeFrags_back bs hI hS hrest
      exact ⟨m', .other hx hE, hI', hg', e', ha'⟩

/-- **Revealing fragments** at `fixA ta S m` (for a read as a pointer),
all of whose blocks are in `S`, is revealing them at `m`. -/
theorem revealFrags_back : ∀ (bs : List AByte) {m : Mem}, MemInv ta m f → ∀ {S : List BlockId},
    (∀ b ∈ fragBlocks m bs, b ∈ S) → ∀ {M' : Mem}, Mem.RevealFrags (fixA ta S m) bs M' →
    ∃ m', Mem.RevealFrags m bs m' ∧ MemInv ta m' f ∧ Grow m m' ∧ fixA ta S m' = M' ∧
      ∀ b ∈ fragBlocks m bs, Addressed m' b
  | [], m, hI, S, _, M', h => by
    generalize hM : fixA ta S m = M at h
    cases h
    exact ⟨m, .nil, hI, Grow.refl m, hM, by simp [fragBlocks]⟩
  | x :: bs, m, hI, S, hS, M', h => by
    generalize hM : fixA ta S m = M at h
    cases h with
    | @fragLive _ M₁ _ p i _ hl hp hrest =>
      subst hM
      rw [fixA_norm] at hl hp
      rw [fixA_livePtr] at hl
      rw [fragBlocks_cons_frag] at hS ⊢
      obtain ⟨m₁, hp₁, hI₁, hg₁, e₁, ha₁⟩ := hI.revealPtr_back (q := m.norm p)
        (fun b hb => hS b (List.mem_append_left _ (by rwa [blkList_norm] at hb))) (norm_norm m p) hp
      subst e₁
      obtain ⟨m', hE, hI', hg', e', ha'⟩ := revealFrags_back bs hI₁ (S := S)
        (fun b hb => hS b (List.mem_append_right _ (by rwa [fragBlocks_grow hg₁] at hb))) hrest
      refine ⟨m', .fragLive hl hp₁ hE, hI', hg₁.trans hg', e', fun b hb => ?_⟩
      rcases List.mem_append.1 hb with hb | hb
      · exact hg'.addressed (ha₁ b (by rwa [blkList_norm]))
      · exact ha' b (by rwa [fragBlocks_grow hg₁])
    | @fragDead _ M₁ _ p i _ hl hd hrest =>
      subst hM
      rw [fixA_norm] at hl hd
      rw [fixA_livePtr] at hl
      rw [fragBlocks_cons_frag] at hS ⊢
      obtain ⟨m₁, hd₁, hI₁, hg₁, e₁, ha₁⟩ := hI.revealDead_back (q := m.norm p)
        (fun b hb => hS b (List.mem_append_left _ (by rwa [blkList_norm] at hb))) (norm_norm m p) hl hd
      subst e₁
      obtain ⟨m', hE, hI', hg', e', ha'⟩ := revealFrags_back bs hI₁ (S := S)
        (fun b hb => hS b (List.mem_append_right _ (by rwa [fragBlocks_grow hg₁] at hb))) hrest
      refine ⟨m', .fragDead hl hd₁ hE, hI', hg₁.trans hg', e', fun b hb => ?_⟩
      rcases List.mem_append.1 hb with hb | hb
      · exact hg'.addressed (ha₁ b (by rwa [blkList_norm]))
      · exact ha' b (by rwa [fragBlocks_grow hg₁])
    | other hx hrest =>
      subst hM
      rw [fragBlocks_cons_other hx] at hS ⊢
      obtain ⟨m', hE, hI', hg', e', ha'⟩ := revealFrags_back bs hI hS hrest
      exact ⟨m', .other hx hE, hI', hg', e', ha'⟩

end MemInv

/-- An integer byte's value at `fixA ta S m` is its value at `m` once
the blocks of its fragment are placed. -/
theorem intByte_fixA {S : List BlockId} {m : Mem} {x : AByte}
    (h : ∀ p i, x = .frag p i → ∀ b ∈ blkList m p, Addressed m b) :
    (fixA ta S m).intByte x = m.intByte x := by
  cases x with
  | frag p i =>
    have h := h p i rfl
    simp only [Mem.intByte, fixA_norm]
    congr 1
    unfold blkList at h
    cases hn : m.norm p with
    | blk b off s =>
      rw [hn] at h
      simp only [Mem.fragAddr, fixA_blocks]
      cases hb : m.blocks b with
      | none => rfl
      | some blk => rw [Option.map_some, fixBlk_of_addr (h b (by simp) blk hb)]
    | addr a => rfl
    | amb b₁ b₂ i' s =>
      rw [hn] at h
      simp only [Mem.fragAddr, Mem.ptrAddr, fixA_blocks]
      cases hb : m.blocks b₂ with
      | none => rfl
      | some blk =>
        simp only [Option.map_some]
        by_cases hal : blk.alive = true
        · have : m.aliveB b₂ = true := by simp [Mem.aliveB, hb, hal]
          rw [fixBlk_of_addr (h b₂ (by simp [this]) blk hb)]
        · rw [fixBlk_alive]; simp [hal]
  | _ => rfl

theorem intBytes_fixA {S : List BlockId} {m : Mem} {bs : List AByte}
    (h : ∀ b ∈ fragBlocks m bs, Addressed m b) : (fixA ta S m).intBytes bs = m.intBytes bs := by
  induction bs with
  | nil => rfl
  | cons x bs ih =>
    have hx : (fixA ta S m).intByte x = m.intByte x := intByte_fixA fun p i e b hb => by
      subst e; exact h b (by rw [MemInv.fragBlocks_cons_frag]; exact List.mem_append_left _ hb)
    have hbs : ∀ b ∈ fragBlocks m bs, Addressed m b := fun b hb => h b (by
      cases x with
      | frag p i => rw [MemInv.fragBlocks_cons_frag]; exact List.mem_append_right _ hb
      | _ => exact hb)
    have := ih hbs
    simp only [Mem.intBytes, List.mapM_cons] at this ⊢
    rw [hx, this]

end VerifiedCC.Bridge

namespace VerifiedCC.Bridge

open C IR Flat

variable {ta : TA} {f : FMem}

/-! ### What a read keeps -/

/-- What the reads of `va_arg` keep of a memory (`Grow`, and
`Mem.bumpAmb`, which `Grow` does not allow). -/
structure RdExt (m m' : Mem) : Prop where
  norm : ∀ p, m'.norm p = m.norm p
  aliveB : ∀ b, m'.aliveB b = m.aliveB b
  none_iff : ∀ b, m'.blocks b = none ↔ m.blocks b = none
  addr : ∀ b, Addressed m b → Addressed m' b
  ext : ∀ ta : TA, MemExt ta ta m m'
  keeps : Keeps m m'

namespace RdExt

theorem refl (m : Mem) : RdExt m m :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun _ h => h, fun _ => MemExt.ofBlocks rfl, Keeps.refl m⟩

theorem trans {m m' m'' : Mem} (h₁ : RdExt m m') (h₂ : RdExt m' m'') : RdExt m m'' :=
  ⟨fun p => (h₂.norm p).trans (h₁.norm p), fun b => (h₂.aliveB b).trans (h₁.aliveB b),
    fun b => (h₂.none_iff b).trans (h₁.none_iff b), fun b h => h₂.addr b (h₁.addr b h),
    fun ta => (h₁.ext ta).trans (h₂.ext ta), h₁.keeps.trans h₂.keeps⟩

theorem ofGrow {m m' : Mem} (h : Grow m m') : RdExt m m' :=
  ⟨h.norm, h.aliveB, h.none_iff, fun _ hb => h.addressed hb, h.memExt, Keeps.ofGrow h⟩

theorem bumpAmb (m : Mem) : RdExt m m.bumpAmb :=
  ⟨fun _ => rfl, fun _ => rfl, fun _ => Iff.rfl, fun _ h => h, fun _ => MemExt.ofBlocks rfl, Keeps.ofBlocks rfl⟩

theorem blkList {m m' : Mem} (h : RdExt m m') (p : Ptr) : Bridge.blkList m' p = Bridge.blkList m p := by
  unfold Bridge.blkList; rw [h.norm]
  split <;> simp [h.aliveB]

theorem fragBlocks {m m' : Mem} (h : RdExt m m') (bs : List AByte) :
    Bridge.fragBlocks m' bs = Bridge.fragBlocks m bs := by
  unfold Bridge.fragBlocks; congr 1; funext x; cases x <;> simp [h.blkList]

end RdExt

/-! ### Candidates and integer-to-pointer conversion at `fixA` -/

theorem cand_fixA {S : List BlockId} {m : Mem} (hI : MemInv ta m f) {v : Nat} {b : BlockId} {blk : Block} {a : Nat} :
    Mem.Cand (fixA ta S m) v b blk a ↔ Mem.Cand m v b blk a := by
  constructor
  · rintro ⟨hb, hal, ho, he, ha, h1, h2⟩
    obtain ⟨blk₀, hb₀, rfl⟩ := fixA_blocks_some hb
    have hex : blk₀.exposed = true := by
      obtain ⟨a', e⟩ := fixBlk_eq (ta := ta) S b blk₀; rw [e] at he; exact he
    have hfx := fixBlk_of_addr (ta := ta) (S := S) (b := b) (hI.exposed b blk₀ hb₀ hex)
    rw [hfx] at hal ho ha h2
    rw [hfx]
    exact ⟨hb₀, hal, ho, hex, ha, h1, h2⟩
  · rintro ⟨hb, hal, ho, he, ha, h1, h2⟩
    refine ⟨?_, hal, ho, he, ha, h1, h2⟩
    simp [hb, fixBlk_of_addr (hI.exposed b blk hb he)]

theorem intToPtr_fixA {S : List BlockId} {m : Mem} (hI : MemInv ta m f) {v : BitVec 64} {p : Ptr} :
    Mem.IntToPtr (fixA ta S m) v p ↔ Mem.IntToPtr m v p := by
  constructor
  · intro h
    cases h with
    | none hn => exact .none fun b blk a hc => hn b blk a ((cand_fixA hI).2 hc)
    | one hc hu => exact .one ((cand_fixA hI).1 hc) fun b' blk' a' hc' => hu b' blk' a' ((cand_fixA hI).2 hc')
    | two hne h₁ h₂ e₁ e₂ => exact .two hne ((cand_fixA hI).1 h₁) ((cand_fixA hI).1 h₂) e₁ e₂
  · intro h
    cases h with
    | none hn => exact .none fun b blk a hc => hn b blk a ((cand_fixA hI).1 hc)
    | one hc hu => exact .one ((cand_fixA hI).2 hc) fun b' blk' a' hc' => hu b' blk' a' ((cand_fixA hI).1 hc')
    | two hne h₁ h₂ e₁ e₂ => exact .two (m := fixA ta S m) hne ((cand_fixA hI).2 h₁) ((cand_fixA hI).2 h₂) e₁ e₂

/-! ### Decoding, back from `fixA` -/

namespace MemInv

variable {m : Mem}

/-- **An integer read** at `fixA ta S m` whose fragments' blocks are in
`S` is one at `m`, of the same value. -/
theorem decodeInt_back (hI : MemInv ta m f) {S : List BlockId} {n : Nat} {s : Bool} {bs : List AByte}
    (hS : ∀ b ∈ fragBlocks m bs, b ∈ S) {M' : Mem} {x : Int}
    (h : Mem.Decode (fixA ta S m) (.int n s) bs M' (.int x)) :
    ∃ m', Mem.Decode m (.int n s) bs m' (.int x) ∧ MemInv ta m' f ∧ RdExt m m' ∧ fixA ta S m' = M' ∧
      ∀ b ∈ fragBlocks m bs, Addressed m' b := by
  generalize hv : (Val.int x) = v at h
  cases h with
  | int he hi =>
    obtain ⟨m', hE, hI', hg, rfl, ha⟩ := hI.exposeFrags_back bs hS he
    rw [intBytes_fixA (by rwa [← fragBlocks_grow hg] at ha)] at hi
    cases hv
    exact ⟨m', .int hE hi, hI', .ofGrow hg, rfl, ha⟩
  | indet _ _ _ _ => split at hv <;> cases hv


end MemInv

/-- Every fragment of `bs` designates a block a read of it as an integer
byte can place: an existing block, the live upper block of an ambiguous
pointer, or an address. -/
def Resolv (m : Mem) (bs : List AByte) : Prop :=
  ∀ p i, (.frag p i : AByte) ∈ bs → match m.norm p with
    | .blk b _ _ => (m.blocks b).isSome = true
    | .amb _ b₂ _ _ => m.aliveB b₂ = true
    | .addr _ => True

/-- A pointer member's bytes that read as a pointer through their
integer value (`Mem.Decode.ptrInts`) at every placement of their blocks. -/
def Eligible (m : Mem) (bs : List AByte) : Prop :=
  Mem.wholePtr bs = none ∧ AByte.undef ∉ bs ∧ Resolv m bs

theorem RdExt.resolv {m m' : Mem} (h : RdExt m m') {bs : List AByte} : Resolv m' bs ↔ Resolv m bs := by
  have hs : ∀ b, (m'.blocks b).isSome = (m.blocks b).isSome := by
    intro b
    cases h₁ : m.blocks b with
    | none => simp [(h.none_iff b).2 h₁]
    | some _ =>
      cases h₂ : m'.blocks b with
      | none => exact absurd ((h.none_iff b).1 h₂) (by simp [h₁])
      | some _ => rfl
  unfold Resolv
  simp only [h.norm, h.aliveB, hs]

theorem resolv_fixA {S : List BlockId} {m : Mem} {bs : List AByte} : Resolv (fixA ta S m) bs ↔ Resolv m bs := by
  unfold Resolv
  simp only [fixA_norm, fixA_aliveB, fixA_blocks, Option.isSome_map]

/-- Bytes read as integer bytes at a memory reached from `m` by reveals
hold no indeterminate byte, and their fragments are resolvable. -/
theorem resolv_of_ints {m m' : Mem} (h : RdExt m m') {bs : List AByte} {ints : List (BitVec 8)}
    (hi : m'.intBytes bs = some ints) : AByte.undef ∉ bs ∧ Resolv m bs := by
  obtain ⟨hl, hall⟩ := (mapM_eq_some_iff _ _ _).1 hi
  have hx : ∀ x ∈ bs, (m'.intByte x).isSome := by
    intro x hx
    obtain ⟨i, hi', rfl⟩ := List.getElem_of_mem hx
    simp [hall i hi']
  refine ⟨fun hu => by simpa [Mem.intByte] using hx _ hu, h.resolv.1 fun p i hp => ?_⟩
  have := hx _ hp
  simp only [Mem.intByte, Option.isSome_map] at this
  split
  · rename_i b off s hn
    simp only [hn, Mem.fragAddr] at this
    cases hb : m'.blocks b <;> simp_all
  · rename_i b₁ b₂ i' s hn
    simp only [hn, Mem.fragAddr, Mem.ptrAddr] at this
    simp only [Mem.aliveB]
    cases hb : m'.blocks b₂ with
    | none => simp [hb] at this
    | some blk => simp only [hb] at this ⊢; by_cases hal : blk.alive = true <;> simp_all
  · trivial

/-- Resolvable integer bytes whose blocks are placed have a value. -/
theorem intBytes_isSome {m : Mem} {bs : List AByte} (hu : AByte.undef ∉ bs) (hr : Resolv m bs)
    (ha : ∀ b ∈ fragBlocks m bs, Addressed m b) : (m.intBytes bs).isSome := by
  induction bs with
  | nil => rfl
  | cons x bs ih =>
    have hu' : AByte.undef ∉ bs := fun h => hu (List.mem_cons_of_mem _ h)
    have hr' : Resolv m bs := fun p i hp => hr p i (List.mem_cons_of_mem _ hp)
    have ha' : ∀ b ∈ fragBlocks m bs, Addressed m b := fun b hb => ha b (by
      cases x with
      | frag p i => rw [MemInv.fragBlocks_cons_frag]; exact List.mem_append_right _ hb
      | _ => exact hb)
    obtain ⟨ys, hys⟩ := Option.isSome_iff_exists.1 (ih hu' hr' ha')
    have hx : (m.intByte x).isSome := by
      cases x with
      | undef => exact absurd (List.mem_cons_self ..) hu
      | int => rfl
      | frag p i =>
        have hr₀ := hr p i (List.mem_cons_self ..)
        have ha₀ : ∀ b ∈ blkList m p, Addressed m b := fun b hb => ha b (by
          rw [MemInv.fragBlocks_cons_frag]; exact List.mem_append_left _ hb)
        unfold blkList at ha₀
        simp only [Mem.intByte, Option.isSome_map]
        split at hr₀
        · rename_i b off s hn
          rw [hn] at ha₀ ⊢
          simp only [Mem.fragAddr]
          obtain ⟨blk, hb⟩ := Option.isSome_iff_exists.1 hr₀
          obtain ⟨a, haa⟩ := Option.isSome_iff_exists.1 (ha₀ b (by simp) blk hb)
          simp [hb, haa]
        · rename_i b₁ b₂ i' s hn
          rw [hn] at ha₀ ⊢
          simp only [hr₀, ↓reduceIte] at ha₀
          simp only [Mem.fragAddr, Mem.ptrAddr]
          simp only [Mem.aliveB] at hr₀
          cases hb : m.blocks b₂ with
          | none => simp [hb] at hr₀
          | some blk =>
            simp only [hb] at hr₀
            obtain ⟨a, haa⟩ := Option.isSome_iff_exists.1 (ha₀ b₂ (by simp) blk hb)
            simp [hr₀, haa]
        · rename_i a hn; rw [hn]; simp [Mem.fragAddr, Mem.ptrAddr]
    obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hx
    simp [Mem.intBytes, List.mapM_cons, hy, show bs.mapM m.intByte = some ys from hys]

/-- At a memory where the blocks of `bs`'s fragments are placed,
revealing them changes nothing. -/
theorem revealFrags_refl {m : Mem} : ∀ {bs : List AByte}, (∀ b ∈ fragBlocks m bs, Addressed m b) →
    Mem.RevealFrags m bs m
  | [], _ => .nil
  | x :: bs, ha => by
    have ha' : ∀ b ∈ fragBlocks m bs, Addressed m b := fun b hb => ha b (by
      cases x with
      | frag p i => rw [MemInv.fragBlocks_cons_frag]; exact List.mem_append_right _ hb
      | _ => exact hb)
    cases x with
    | frag p i =>
      have ha₀ : ∀ b ∈ blkList m p, Addressed m b := fun b hb => ha b (by
        rw [MemInv.fragBlocks_cons_frag]; exact List.mem_append_left _ hb)
      unfold blkList at ha₀
      by_cases hl : Mem.LivePtr m (m.norm p)
      · refine .fragLive hl ?_ (revealFrags_refl ha')
        cases hn : m.norm p with
        | blk b off s =>
          rw [hn] at hl ha₀
          obtain ⟨blk, hb, hal⟩ := hl
          obtain ⟨a, haa⟩ := Option.isSome_iff_exists.1 (ha₀ b (by simp) blk hb)
          exact .blk (.known hb hal haa)
        | addr => exact .addr
        | amb b₁ b₂ i' s =>
          rw [hn] at hl ha₀
          obtain ⟨blk, hb, hal⟩ := hl
          have : m.aliveB b₂ = true := by simp [Mem.aliveB, hb, hal]
          simp only [this, ↓reduceIte] at ha₀
          obtain ⟨a, haa⟩ := Option.isSome_iff_exists.1 (ha₀ b₂ (by simp) blk hb)
          exact .amb (.known hb hal haa)
      · refine .fragDead hl ?_ (revealFrags_refl ha')
        cases hn : m.norm p with
        | blk b off s =>
          rw [hn] at hl ha₀
          cases hb : m.blocks b with
          | none => exact .none hb
          | some blk =>
            have hal : blk.alive = false := by
              cases h : blk.alive
              · rfl
              · exact absurd ⟨blk, hb, h⟩ hl
            obtain ⟨a, haa⟩ := Option.isSome_iff_exists.1 (ha₀ b (by simp) blk hb)
            exact .known hb hal haa
        | addr => exact .other (by intro _ _ _ h; cases h)
        | amb => exact .other (by intro _ _ _ h; cases h)
    | undef => exact .other (by intro _ _ h; cases h) (revealFrags_refl ha')
    | int => exact .other (by intro _ _ h; cases h) (revealFrags_refl ha')

/-- Eligible bytes whose blocks are all in `S` decode as a pointer at
`fixA ta S m`. -/
theorem decodePtr_exists_fixA {S : List BlockId} {m : Mem} (hI : MemInv ta m f) {bs : List AByte}
    (he : Eligible m bs) (hS : ∀ b ∈ fragBlocks m bs, b ∈ S) (hIM : MemInv ta (fixA ta S m) f) :
    ∃ M'' q, Mem.Decode (fixA ta S m) .ptr bs M'' (.ptr q) := by
  have ha : ∀ b ∈ fragBlocks (fixA ta S m) bs, Addressed (fixA ta S m) b := by
    intro b hb blk hblk
    rw [MemInv.fragBlocks_fixA] at hb
    obtain ⟨blk₀, hb₀, -⟩ := fixA_blocks_some hblk
    obtain ⟨a, -, h⟩ := fixA_blocks_mem hI (hS b hb) hb₀
    rw [h] at hblk; cases hblk; rfl
  obtain ⟨ints, hi⟩ := Option.isSome_iff_exists.1 (intBytes_isSome he.2.1 (resolv_fixA.2 he.2.2) ha)
  obtain ⟨q, hq⟩ := hIM.intToPtr_exists (BitVec.ofNat 64 (natOfBytes ints))
  exact ⟨_, _, .ptrInts he.1 (revealFrags_refl ha) hi hq⟩

namespace MemInv

variable {m : Mem}

/-- **A pointer member's read** at `fixA ta S m` is one at `m`; its
blocks, if the bytes are eligible, are in `S` and then placed. -/
theorem vaPtrField_back (hI : MemInv ta m f) {S : List BlockId} {bs : List AByte}
    (hS : Eligible m bs → ∀ b ∈ fragBlocks m bs, b ∈ S) (hIM : MemInv ta (fixA ta S m) f) {M' : Mem} {q : Ptr}
    (h : VaPtrField (fixA ta S m) bs M' q) :
    ∃ m', VaPtrField m bs m' q ∧ MemInv ta m' f ∧ RdExt m m' ∧ fixA ta S m' = M' ∧
      (Eligible m bs → ∀ b ∈ fragBlocks m bs, Addressed m' b) := by
  cases h with
  | dec hd =>
    generalize hv : (Val.ptr q) = v at hd
    cases hd with
    | ptrWhole hw =>
      cases hv
      exact ⟨m, .dec (.ptrWhole hw), hI, .refl m, rfl, fun he => by rw [he.1] at hw; cases hw⟩
    | @ptrInts _ M₀ ints p hw hr hi hp =>
      cases hv
      obtain ⟨hu, hres⟩ := resolv_of_ints (.ofGrow (revealFrags_grow hr)) hi
      have he : Eligible m bs := ⟨hw, hu, resolv_fixA.1 hres⟩
      obtain ⟨m₀, hR, hI₀, hg₀, rfl, ha₀⟩ := hI.revealFrags_back bs (hS he) hr
      rw [intBytes_fixA (by rwa [fragBlocks_grow hg₀])] at hi
      rw [intToPtr_fixA hI₀] at hp
      refine ⟨m₀.bumpAmb, .dec (.ptrInts hw hR hi hp), hI₀.bumpAmb, (RdExt.ofGrow hg₀).trans (.bumpAmb _),
        fixA_bumpAmb _ _, fun _ b hb blk hblk => ha₀ b hb blk hblk⟩
    | ptrIndet => cases hv
    | indet h₁ => exact absurd rfl h₁
  | none hn =>
    have hn' : ∀ m'' q', ¬ Mem.Decode m .ptr bs m'' (.ptr q') := by
      intro m'' q' hd
      generalize hv : (Val.ptr q') = v at hd
      cases hd with
      | ptrWhole hw => exact hn _ _ (.ptrWhole hw)
      | ptrInts hw hr hi _ =>
        obtain ⟨hu, hres⟩ := resolv_of_ints (.ofGrow (revealFrags_grow hr)) hi
        obtain ⟨M'', q'', hd'⟩ := decodePtr_exists_fixA hI ⟨hw, hu, hres⟩ (hS ⟨hw, hu, hres⟩) hIM
        exact hn _ _ hd'
      | ptrIndet => cases hv
      | indet h₁ => exact absurd rfl h₁
    refine ⟨m, .none hn', hI, .refl m, rfl, fun he => ?_⟩
    obtain ⟨M'', q'', hd'⟩ := decodePtr_exists_fixA hI he (hS he) hIM
    exact absurd hd' (hn _ _)

theorem resolve_same {m₁ m₂ : Mem} {p : Ptr} {n n' al al' : Nat} {b b' : BlockId} {off off' : Nat}
    (h : Mem.Resolve m₁ p n al b off) (h' : Mem.Resolve m₂ p n' al' b' off') : b = b' ∧ off = off' := by
  cases h <;> cases h' <;> exact ⟨rfl, rfl⟩

theorem getBytes_fixBlk (S : List BlockId) (b : BlockId) (blk : Block) (off n : Nat) :
    Mem.getBytes (fixBlk ta S b blk) off n = Mem.getBytes blk off n := by
  obtain ⟨a, e⟩ := fixBlk_eq (ta := ta) S b blk; rw [e]; rfl

theorem _root_.VerifiedCC.Bridge.RdExt.eligible {m m' : Mem} (h : RdExt m m') {bs : List AByte} : Eligible m' bs ↔ Eligible m bs := by
  unfold Eligible; rw [h.resolv]

/-- The blocks `va_arg`'s reading of a `va_list` (its three members at
`blk`'s offset `off`) reveals, at `m`: those of `gp_offset`'s fragments
(`fp_offset`'s, at `fo := 4`), and those of each pointer member's if it
reads through its integer value (`Eligible`). -/
noncomputable def vaBlocks (m : Mem) (blk : Block) (off fo : Nat) : List BlockId := by
  classical
  exact fragBlocks m (Mem.getBytes blk (off + fo) 4) ++
    (if Eligible m (Mem.getBytes blk (off + 8) 8) then fragBlocks m (Mem.getBytes blk (off + 8) 8) else []) ++
    (if Eligible m (Mem.getBytes blk (off + 16) 8) then fragBlocks m (Mem.getBytes blk (off + 16) 8) else [])

/-- **The reading of a `va_list`** (gp_offset at `fo = 0`, or fp_offset
at `fo = 4`) at `fixA ta S m`, for `S` the blocks it reveals, is one
at `m`, at the same block and offset, of the same values; those blocks
are then placed. -/
theorem vaRead_back (hI : MemInv ta m f) {S : List BlockId} {q : Ptr} {b : BlockId} {off fo : Nat} {blk : Block}
    (hb : m.blocks b = some blk) (hS : ∀ x ∈ vaBlocks (m.commit q true) blk off fo, x ∈ S)
    {blkM : Block} (hbM : (fixA ta S m).blocks b = some blkM) {M₃ : Mem} {g : Int} {ovf reg : Ptr} {M₁ M₂ : Mem}
    (hd₁ : Mem.Decode ((fixA ta S m).commit q true) (.int 4 false) (Mem.getBytes blkM (off + fo) 4) M₁ (.int g))
    (hd₂ : VaPtrField M₁ (Mem.getBytes blkM (off + 8) 8) M₂ ovf)
    (hd₃ : VaPtrField M₂ (Mem.getBytes blkM (off + 16) 8) M₃ reg) :
    ∃ m₁ m₂ m₃, Mem.Decode (m.commit q true) (.int 4 false) (Mem.getBytes blk (off + fo) 4) m₁ (.int g) ∧
      VaPtrField m₁ (Mem.getBytes blk (off + 8) 8) m₂ ovf ∧ VaPtrField m₂ (Mem.getBytes blk (off + 16) 8) m₃ reg ∧
      MemInv ta m₁ f ∧ MemInv ta m₂ f ∧ MemInv ta m₃ f ∧ RdExt (m.commit q true) m₁ ∧ RdExt m₁ m₂ ∧ RdExt m₂ m₃ ∧
      fixA ta S m₃ = M₃ ∧ ∀ x ∈ vaBlocks (m.commit q true) blk off fo, Addressed m₃ x := by
  classical
  obtain ⟨blk₀, hb₀, rfl⟩ := fixA_blocks_some hbM
  rw [hb] at hb₀; cases hb₀
  simp only [getBytes_fixBlk] at hd₁ hd₂ hd₃
  rw [← fixA_commit] at hd₁
  have hIc := hI.commit q true
  have hS₁ : ∀ x ∈ fragBlocks (m.commit q true) (Mem.getBytes blk (off + fo) 4), x ∈ S :=
    fun x hx => hS x (by unfold vaBlocks; simp [hx])
  obtain ⟨m₁, hd₁', hI₁, he₁, rfl, ha₁⟩ := hIc.decodeInt_back hS₁ hd₁
  have hS₂ : Eligible m₁ (Mem.getBytes blk (off + 8) 8) → ∀ x ∈ fragBlocks m₁ (Mem.getBytes blk (off + 8) 8), x ∈ S := by
    intro hel x hx
    rw [he₁.eligible] at hel; rw [he₁.fragBlocks] at hx
    exact hS x (by unfold vaBlocks; simp [hel, hx])
  obtain ⟨m₂, hd₂', hI₂, he₂, rfl, ha₂⟩ := hI₁.vaPtrField_back hS₂ (hI₁.revealMore_fixA S).2.1 hd₂
  have hS₃ : Eligible m₂ (Mem.getBytes blk (off + 16) 8) → ∀ x ∈ fragBlocks m₂ (Mem.getBytes blk (off + 16) 8), x ∈ S := by
    intro hel x hx
    rw [he₂.eligible, he₁.eligible] at hel; rw [he₂.fragBlocks, he₁.fragBlocks] at hx
    exact hS x (by unfold vaBlocks; simp [hel, hx])
  obtain ⟨m₃, hd₃', hI₃, he₃, rfl, ha₃⟩ := hI₂.vaPtrField_back hS₃ (hI₂.revealMore_fixA S).2.1 hd₃
  refine ⟨m₁, m₂, m₃, hd₁', hd₂', hd₃', hI₁, hI₂, hI₃, he₁, he₂, he₃, rfl, fun x hx => ?_⟩
  unfold vaBlocks at hx
  simp only [List.mem_append] at hx
  rcases hx with (hx | hx) | hx
  · exact he₃.addr x (he₂.addr x (ha₁ x hx))
  · split at hx
    · rename_i hel
      rw [← he₁.eligible] at hel
      exact he₃.addr x (ha₂ hel x (by rwa [he₁.fragBlocks]))
    · cases hx
  · split at hx
    · rename_i hel
      rw [← he₁.eligible, ← he₂.eligible] at hel
      exact ha₃ hel x (by rwa [he₂.fragBlocks, he₁.fragBlocks])
    · cases hx

end MemInv

end VerifiedCC.Bridge
