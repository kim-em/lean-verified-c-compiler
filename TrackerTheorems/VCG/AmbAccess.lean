/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbRel

/-!
# Accesses in a real memory and in its view

An access of a positive width resolves to the same block and offset in
the real memory `M` and in its view `V` (`MRel`), through pointers related
by `LeafRel`: the same pointer, or a cell's pointer where the view has
its literal. Memory reads an ambiguity of a cell's class in the view as
its upper block (the view commits it), and in `M` as the ambiguity
itself, as the upper block, or (its upper block dead) as one past the
lower; an access of a positive width resolves the first two to the
upper block at 0, as the view does, and the third to no live object of
the view, whose upper block is dead.

The placements of `M` and `V` are taken as the same (`hpl`): the blocks
are placed alike, and the constraints are related (`AmbOps.lean`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

section
variable {E : List HCell} {K : List Nat} {M V : Mem}

@[simp] theorem wblk_alive (E : List HCell) (x : BlockId) (blk : Block) : (wblk E x blk).alive = blk.alive := rfl
@[simp] theorem wblk_size (E : List HCell) (x : BlockId) (blk : Block) : (wblk E x blk).size = blk.size := rfl
@[simp] theorem wblk_isObject (E : List HCell) (x : BlockId) (blk : Block) :
    (wblk E x blk).isObject = blk.isObject := rfl

theorem MRel.blocks_some (h : MRel E K M V) {x : BlockId} {blk : Block} (hb : M.blocks x = some blk) :
    V.blocks x = some (wblk E x blk) := by
  rw [h.blocks, hb]; rfl

theorem MRel.blocks_some' (h : MRel E K M V) {x : BlockId} {blkv : Block} (hb : V.blocks x = some blkv) :
    ∃ blk, M.blocks x = some blk ∧ blkv = wblk E x blk := by
  rw [h.blocks] at hb
  obtain ⟨blk, hb₁, he⟩ := Option.map_eq_some_iff.mp hb
  exact ⟨blk, hb₁, he.symm⟩

theorem MRel.aliveB (h : MRel E K M V) (x : BlockId) : V.aliveB x = M.aliveB x := by
  simp only [Mem.aliveB, h.blocks]; cases M.blocks x <;> rfl

theorem MRel.blockSize (h : MRel E K M V) (x : BlockId) : V.blockSize x = M.blockSize x := by
  simp only [Mem.blockSize, h.blocks]; cases M.blocks x <;> rfl

/-- Placements read a pointer's location, the same in both. -/
theorem aligned_iff (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {p : Ptr} {al : Nat} :
    Aligned M p al ↔ Aligned V p al :=
  ⟨fun h pl hp => h pl ((hpl pl).mpr hp), fun h pl hp => h pl ((hpl pl).mp hp)⟩

/-- A resolution of a block pointer, carried from `M` to `V`. -/
theorem MRel.resolve_blk (h : MRel E K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b off : Nat}
    {s : PtrSub} {n al b' off' : Nat} (hr : M.Resolve (.blk b off s) n al b' off') :
    V.Resolve (.blk b off s) n al b' off' := by
  cases hr with
  | blk hb ha ho hn hA => exact .blk (h.blocks_some hb) ha ho hn ((aligned_iff hpl).mp hA)

/-- A resolution of a block pointer, carried from `V` to `M`. -/
theorem MRel.resolve_blk' (h : MRel E K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b off : Nat}
    {s : PtrSub} {n al b' off' : Nat} (hr : V.Resolve (.blk b off s) n al b' off') :
    M.Resolve (.blk b off s) n al b' off' := by
  cases hr with
  | blk hb ha ho hn hA =>
    obtain ⟨blk, hb', rfl⟩ := h.blocks_some' hb
    exact .blk hb' ha ho hn ((aligned_iff hpl).mpr hA)

/-- An ambiguity resolved in `M` resolves as its upper block in `V`. -/
theorem MRel.resolve_amb_up (h : MRel E K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b₁ b₂ i : Nat}
    {s : PtrSub} {n al b' off' : Nat} (hr : M.Resolve (.amb b₁ b₂ i s) n al b' off') :
    V.Resolve (.blk b₂ 0 s) n al b' off' := by
  cases hr with
  | amb hb ha ho hn hA => exact .blk (h.blocks_some hb) ha ho (by simpa using hn) ((aligned_iff hpl).mp hA)

/-- Memory reads an ambiguity alike in `M` and `V` when its class has the
same choice in both. -/
theorem MRel.norm_amb_eq (h : MRel E K M V) {b₁ b₂ i : Nat} {s : PtrSub} (hc : V.choiceOf i = M.choiceOf i) :
    V.norm (.amb b₁ b₂ i s) = M.norm (.amb b₁ b₂ i s) := by
  simp only [Mem.norm, hc, h.aliveB, h.blockSize]

/-- **An access of a positive width through related pointers resolves
alike** in `M` and in its view (module documentation). -/
theorem MRel.resolve (h : MRel E K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {p pv : Ptr}
    (hp : LeafRel E p pv) {n al b' off' : Nat} (hn : 0 < n) (hr : M.Resolve (M.norm p) n al b' off') :
    V.Resolve (V.norm pv) n al b' off' := by
  rcases hp with rfl | ⟨c, hc, rfl, rfl⟩
  · cases p with
    | blk b off s => exact h.resolve_blk hpl hr
    | addr a => cases hr
    | amb b₁ b₂ i s =>
      by_cases hk : InK M K i
      · obtain ⟨hvt, hmf⟩ := h.choiceK i hk
        have hmc : M.choiceOf i = none ∨ M.choiceOf i = some true := by
          cases e : M.choiceOf i with
          | none => exact .inl rfl
          | some x => cases x <;> simp_all
        have hv : V.norm (.amb b₁ b₂ i s) = .blk b₂ 0 s := by simp [Mem.norm, hvt]
        rcases hmc with hmc | hmc
        · rw [hv]
          simp only [Mem.norm, hmc] at hr
          split at hr
          · split at hr
            · exact h.resolve_amb_up hpl hr
            · exact h.resolve_blk hpl hr
          · cases hr with
            | blk hb _ _ hn' _ => simp [Mem.blockSize, hb] at hn'; omega
        · rw [hv]
          simp only [Mem.norm, hmc] at hr
          exact h.resolve_blk hpl hr
      · have hci := h.choice i hk
        rw [h.norm_amb_eq hci]
        generalize hq : M.norm (.amb b₁ b₂ i s) = q at hr
        cases q with
        | blk => exact h.resolve_blk hpl hr
        | addr => cases hr
        | amb => cases hr with
          | amb hb ha ho hn' hA => exact .amb (h.blocks_some hb) ha ho hn' ((aligned_iff hpl).mp hA)
  · have hl : V.norm c.lit = c.lit := rfl
    rw [hl]
    rcases h.norm_cell hc with he | ⟨hoff, b₁, i, -, hq, -, -, hn'⟩
    · rw [he] at hr; exact h.resolve_blk hpl hr
    · rw [hn', hq] at hr
      have := h.resolve_amb_up hpl hr
      simpa [HCell.lit, hoff] using this

/-- An upper block resolved in `V` resolves through the ambiguity in `M`. -/
theorem MRel.resolve_up_amb (h : MRel E K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b₁ b₂ i : Nat}
    {s : PtrSub} {n al b' off' : Nat} (hr : V.Resolve (.blk b₂ 0 s) n al b' off') :
    M.Resolve (.amb b₁ b₂ i s) n al b' off' := by
  cases hr with
  | blk hb ha ho hn hA =>
    obtain ⟨blk, hb', rfl⟩ := h.blocks_some' hb
    exact .amb hb' ha ho (by simpa using hn) ((aligned_iff hpl).mpr hA)

/-- **An access through related pointers that resolves in the view
resolves alike in `M`** (the converse of `MRel.resolve`). -/
theorem MRel.resolve' (h : MRel E K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {p pv : Ptr}
    (hp : LeafRel E p pv) {n al b' off' : Nat} (hr : V.Resolve (V.norm pv) n al b' off') :
    M.Resolve (M.norm p) n al b' off' := by
  rcases hp with rfl | ⟨c, hc, rfl, rfl⟩
  · cases p with
    | blk b off s => exact h.resolve_blk' hpl hr
    | addr a => cases hr
    | amb b₁ b₂ i s =>
      by_cases hk : InK M K i
      · obtain ⟨hvt, hmf⟩ := h.choiceK i hk
        have hmc : M.choiceOf i = none ∨ M.choiceOf i = some true := by
          cases e : M.choiceOf i with
          | none => exact .inl rfl
          | some x => cases x <;> simp_all
        have hv : V.norm (.amb b₁ b₂ i s) = .blk b₂ 0 s := by simp [Mem.norm, hvt]
        rw [hv] at hr
        rcases hmc with hmc | hmc
        · have ha₂ : M.aliveB b₂ = true := by
            cases hr with
            | blk hb ha _ _ _ =>
              obtain ⟨blk, hb', rfl⟩ := h.blocks_some' hb
              simpa [Mem.aliveB, hb'] using ha
          simp only [Mem.norm, hmc, ha₂, ↓reduceIte]
          split
          · exact h.resolve_up_amb hpl hr
          · exact h.resolve_blk' hpl hr
        · simp only [Mem.norm, hmc]
          exact h.resolve_blk' hpl hr
      · have hci := h.choice i hk
        rw [h.norm_amb_eq hci] at hr
        generalize hq : M.norm (.amb b₁ b₂ i s) = q at hr
        cases q with
        | blk => exact h.resolve_blk' hpl hr
        | addr => cases hr
        | amb => cases hr with
          | amb hb ha ho hn' hA =>
            obtain ⟨blk, hb', rfl⟩ := h.blocks_some' hb
            exact .amb hb' ha ho hn' ((aligned_iff hpl).mpr hA)
  · have hl : V.norm c.lit = c.lit := rfl
    rw [hl] at hr
    rcases h.norm_cell hc with he | ⟨hoff, b₁, i, -, hq, -, -, hn'⟩
    · rw [he]; exact h.resolve_blk' hpl hr
    · rw [hn', hq]
      simp only [HCell.lit, hoff] at hr
      exact h.resolve_up_amb hpl hr

end

end VerifiedCC.Logic.VCG
