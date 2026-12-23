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
