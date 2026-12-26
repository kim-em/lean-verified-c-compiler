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

/-- `blk'` is `blk` with its address revealed (if it had none), and
exposed or shared: what `Reveal`, `Expose` and `Share` change. -/
def MetaUp (blk blk' : Block) : Prop :=
  ∃ a e sh, blk' = { blk with addr := a, exposed := e, shared := sh } ∧ (blk.addr = none ∨ a = blk.addr)

theorem MetaUp.blkAligned {blk blk' : Block} (h : MetaUp blk blk') {al : Nat} (ha : BlkAligned blk al) :
    BlkAligned blk' al := by
  obtain ⟨a, e, sh, rfl, hn | rfl⟩ := h
  · rcases ha with ha | ⟨x, hx, _⟩
    · exact .inl ha
    · simp [hn] at hx
  · exact ha

theorem MetaUp.readOK' {blk blk' : Block} (h : MetaUp blk blk') {o n al : Nat} (hr : ReadOK blk o n al) :
    ReadOK blk' o n al := by
  obtain ⟨h0, ha, ho, hs, hb, hd, hal, hv⟩ := hr
  obtain ⟨a, e, sh, rfl, -⟩ := id h
  exact ⟨h0, ha, ho, hs, h.blkAligned hb, hd, hal, hv⟩

theorem MetaUp.ptrCellAt_upd {M : Mem} {x : BlockId} {blk blk' : Block} (hx : M.blocks x = some blk)
    (h : MetaUp blk blk') {y : BlockId} {o : Nat} {q : Ptr} (hc : ptrCellAt M y o 8 = some q) :
    ptrCellAt (M.update x blk') y o 8 = some q := by
  by_cases e : y = x
  · subst e
    simp only [Logic.ptrCellAt, hx] at hc
    split at hc
    · obtain ⟨a, e', sh, rfl, -⟩ := id h
      simp only [Logic.ptrCellAt, Mem.update, ↓reduceIte]
      rw [if_pos (h.readOK' ‹_›)]
      exact hc
    · cases hc
  · simpa [Logic.ptrCellAt, Mem.update, e] using hc

/-- **A change of a block's address, exposure or sharing**, made alike
in `M` and its view, keeps them related. -/
theorem MRel.update_meta (h : MRel E K M V) {x : BlockId} {blk blk' : Block} (hx : M.blocks x = some blk)
    (hm : MetaUp blk blk') : MRel E K (M.update x blk') (V.update x (wblk E x blk')) := by
  obtain ⟨a, e, sh, rfl, -⟩ := id hm
  refine ⟨fun c hc => ?_, fun c hc b₁ b₂ i s hq => ?_, fun y => ?_, fun j hj => ?_, fun j hj => ?_, ?_, ?_⟩
  · obtain ⟨h₁, h₂, h₃, h₄⟩ := h.cells c hc
    refine ⟨hm.ptrCellAt_upd hx h₁, h₂.update hx rfl rfl, ?_, ?_⟩
    · by_cases e' : c.b = x
      · subst e'; simpa [Mem.aliveB, Mem.update, hx] using h₃
      · simpa [Mem.aliveB, Mem.update, e'] using h₃
    · by_cases e' : c.b = x
      · subst e'; simpa [Mem.blockSize, Mem.update, hx] using h₄
      · simpa [Mem.blockSize, Mem.update, e'] using h₄
  · exact h.cellsK c hc b₁ b₂ i s hq
  · by_cases e' : y = x
    · subst e'; simp [Mem.update]
    · simp only [Mem.update, e', ↓reduceIte]; exact h.blocks y
  · exact h.choiceK j hj
  · exact h.choice j hj
  · exact h.cons
  · have e₁ := h.rest
    simp only [Mem.update]
    rw [← e₁]

theorem MRel.validAddr (h : MRel E K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b : BlockId}
    {blk : Block} {a : Nat} (hv : ValidAddr M b blk a) : ValidAddr V b (wblk E b blk) a := by
  obtain ⟨h₁, h₂, h₃, h₄, pl, hp, hpb⟩ := hv
  refine ⟨h₁, h₂, h₃, fun b' blk' a' hne hb' ha' hlt => ?_, pl, (hpl pl).mp hp, hpb⟩
  obtain ⟨blk₀, hb₀, rfl⟩ := h.blocks_some' hb'
  exact h₄ b' blk₀ a' hne hb₀ ha' hlt

/-- **A reveal in `M` is a reveal in its view**, the memories after it
related. -/
theorem MRel.reveal (h : MRel E K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b : BlockId}
    {M' : Mem} {a : Nat} (hr : Reveal M b M' a) : ∃ V', Reveal V b V' a ∧ MRel E K M' V' := by
  cases hr with
  | known hb ha hadr => exact ⟨V, .known (h.blocks_some hb) ha hadr, h⟩
  | @fresh blk _ hb ha hadr hv =>
    refine ⟨_, .fresh (h.blocks_some hb) ha hadr (h.validAddr hpl hv), ?_⟩
    exact h.update_meta hb ⟨some a, blk.exposed, blk.shared, rfl, .inl hadr⟩

/-- **An exposure in `M` is an exposure in its view**, the memories
after it related. -/
theorem MRel.expose (h : MRel E K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b : BlockId}
    {M' : Mem} {a : Nat} (hr : Expose M b M' a) : ∃ V', Expose V b V' a ∧ MRel E K M' V' := by
  cases hr with
  | @mk M₁ blk₁ _ hrv hb₁ =>
    obtain ⟨V₁, hrv', h₁⟩ := h.reveal hpl hrv
    refine ⟨_, .mk hrv' (h₁.blocks_some hb₁), ?_⟩
    exact h₁.update_meta hb₁ ⟨blk₁.addr, true, blk₁.shared, rfl, .inr rfl⟩

end

end VerifiedCC.Logic.VCG
