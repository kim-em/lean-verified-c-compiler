/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbRel

/-!
# Accesses in a real memory and in its view

An access of a positive width resolves to the same block and offset in
the real memory `M` and in its view `V` (`MRel`), through pointers related
by `PRel`: the same pointer, or an ambiguity of a class of `K` where the
view has its upper block's start. Memory reads an ambiguity of a class
of `K` in the view as its upper block (the view commits it), and in `M`
as the ambiguity itself, as the upper block, or (its upper block dead)
as one past the lower; an access of a positive width resolves the first
two to the upper block at 0, as the view does, and the third to no live
object of the view, whose upper block is dead.

The placements of `M` and `V` are taken as the same (`hpl`): the blocks
are placed alike, and the constraints are related (`AmbOps.lean`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

section
variable {K : KG} {M V : Mem}

theorem MRel.blocks_some (h : MRel K M V) {x : BlockId} {blk : Block} (hb : M.blocks x = some blk) :
    ∃ cs, V.blocks x = some { blk with contents := cs } ∧ (∀ j, ByteRelAt K M blk cs j) ∧
      ∀ off, ReadableW blk off → WholeRel K M (getBytes blk off 8) (getBytes { blk with contents := cs } off 8) := by
  rcases h.blocks x with ⟨h₁, -⟩ | ⟨blk', blkv, h₁, h₂, cs, rfl, hc⟩
  · simp [hb] at h₁
  · rw [hb] at h₁; cases h₁; exact ⟨cs, h₂, hc⟩

theorem MRel.blocks_some' (h : MRel K M V) {x : BlockId} {blkv : Block} (hb : V.blocks x = some blkv) :
    ∃ blk cs, M.blocks x = some blk ∧ blkv = { blk with contents := cs } ∧
      (∀ j, ByteRelAt K M blk cs j) ∧
      ∀ off, ReadableW blk off → WholeRel K M (getBytes blk off 8) (getBytes { blk with contents := cs } off 8) := by
  rcases h.blocks x with ⟨-, h₂⟩ | ⟨blk, blkv', h₁, h₂, cs, rfl, hc⟩
  · simp [hb] at h₂
  · rw [hb] at h₂; cases h₂; exact ⟨blk, cs, h₁, rfl, hc⟩

theorem MRel.blocks_none (h : MRel K M V) {x : BlockId} : V.blocks x = none ↔ M.blocks x = none := by
  rcases h.blocks x with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, -⟩ <;> simp [h₁, h₂]

theorem MRel.aliveB (h : MRel K M V) (x : BlockId) : V.aliveB x = M.aliveB x := by
  rcases h.blocks x with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, cs, rfl, -⟩ <;> simp [Mem.aliveB, h₁, h₂]

theorem MRel.blockSize (h : MRel K M V) (x : BlockId) : V.blockSize x = M.blockSize x := by
  rcases h.blocks x with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, cs, rfl, -⟩ <;> simp [Mem.blockSize, h₁, h₂]

/-- Placements read a pointer's location, the same in both. -/
theorem aligned_iff (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {p : Ptr} {al : Nat} :
    Aligned M p al ↔ Aligned V p al :=
  ⟨fun h pl hp => h pl ((hpl pl).mpr hp), fun h pl hp => h pl ((hpl pl).mp hp)⟩

/-- A resolution of a block pointer, carried from `M` to `V`. -/
theorem MRel.resolve_blk (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b off : Nat}
    {s : PtrSub} {n al b' off' : Nat} (hr : M.Resolve (.blk b off s) n al b' off') :
    V.Resolve (.blk b off s) n al b' off' := by
  cases hr with
  | blk hb ha ho hn hA =>
    obtain ⟨cs, hv, -⟩ := h.blocks_some hb
    exact .blk hv ha ho hn ((aligned_iff hpl).mp hA)

/-- A resolution of a block pointer, carried from `V` to `M`. -/
theorem MRel.resolve_blk' (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b off : Nat}
    {s : PtrSub} {n al b' off' : Nat} (hr : V.Resolve (.blk b off s) n al b' off') :
    M.Resolve (.blk b off s) n al b' off' := by
  cases hr with
  | blk hb ha ho hn hA =>
    obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
    exact .blk hb' ha ho hn ((aligned_iff hpl).mpr hA)

/-- An ambiguity resolved in `M` resolves as its upper block in `V`. -/
theorem MRel.resolve_amb_up (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b₁ b₂ i : Nat}
    {s : PtrSub} {n al b' off' : Nat} (hr : M.Resolve (.amb b₁ b₂ i s) n al b' off') :
    V.Resolve (.blk b₂ 0 s) n al b' off' := by
  cases hr with
  | amb hb ha ho hn hA =>
    obtain ⟨cs, hv, -⟩ := h.blocks_some hb
    exact .blk hv ha ho (by simpa using hn) ((aligned_iff hpl).mp hA)

/-- An upper block resolved in `V` resolves through the ambiguity in `M`. -/
theorem MRel.resolve_up_amb (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b₁ b₂ i : Nat}
    {s : PtrSub} {n al b' off' : Nat} (hr : V.Resolve (.blk b₂ 0 s) n al b' off') :
    M.Resolve (.amb b₁ b₂ i s) n al b' off' := by
  cases hr with
  | blk hb ha ho hn hA =>
    obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
    exact .amb hb' ha ho (by simpa using hn) ((aligned_iff hpl).mpr hA)

/-- Memory reads an ambiguity alike in `M` and `V` when its class has the
same choice in both. -/
theorem MRel.norm_amb_eq (h : MRel K M V) {b₁ b₂ i : Nat} {s : PtrSub} (hc : V.choiceOf i = M.choiceOf i) :
    V.norm (.amb b₁ b₂ i s) = M.norm (.amb b₁ b₂ i s) := by
  simp only [Mem.norm, hc, h.aliveB, h.blockSize]

/-- The view reads an ambiguity of a class of `K` as its upper block's start. -/
theorem MRel.norm_K (h : MRel K M V) {b₁ b₂ i : Nat} {s : PtrSub} (hk : InK M K i) :
    V.norm (.amb b₁ b₂ i s) = .blk b₂ 0 s := by
  simp [Mem.norm, (h.choiceK i hk).1]

/-- An access of a positive width through an ambiguity of a class of `K`
in `M` resolves at its upper block's start in `V`. -/
theorem MRel.resolve_K (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b₁ b₂ i : Nat}
    {s : PtrSub} (hk : InK M K i) {n al b' off' : Nat} (hn : 0 < n)
    (hr : M.Resolve (M.norm (.amb b₁ b₂ i s)) n al b' off') : V.Resolve (.blk b₂ 0 s) n al b' off' := by
  rcases h.choiceK' hk with ⟨-, hmc | hmc⟩
  · simp only [Mem.norm, hmc] at hr
    split at hr
    · split at hr
      · exact h.resolve_amb_up hpl hr
      · exact h.resolve_blk hpl hr
    · cases hr with
      | blk hb _ _ hn' _ => simp [Mem.blockSize, hb] at hn'; omega
  · simp only [Mem.norm, hmc] at hr
    exact h.resolve_blk hpl hr

/-- The converse of `MRel.resolve_K`. -/
theorem MRel.resolve_K' (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b₁ b₂ i : Nat}
    {s : PtrSub} (hk : InK M K i) {n al b' off' : Nat}
    (hr : V.Resolve (.blk b₂ 0 s) n al b' off') : M.Resolve (M.norm (.amb b₁ b₂ i s)) n al b' off' := by
  rcases h.choiceK' hk with ⟨-, hmc | hmc⟩
  · have ha₂ : M.aliveB b₂ = true := by
      cases hr with
      | blk hb ha _ _ _ =>
        obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
        simpa [Mem.aliveB, hb'] using ha
    simp only [Mem.norm, hmc, ha₂, ↓reduceIte]
    split
    · exact h.resolve_up_amb hpl hr
    · exact h.resolve_blk' hpl hr
  · simp only [Mem.norm, hmc]
    exact h.resolve_blk' hpl hr

/-- **An access of a positive width through related pointers resolves
alike** in `M` and in its view (module documentation). -/
theorem MRel.resolve (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {p pv : Ptr}
    (hp : PRel K M p pv) {n al b' off' : Nat} (hn : 0 < n) (hr : M.Resolve (M.norm p) n al b' off') :
    V.Resolve (V.norm pv) n al b' off' := by
  rcases hp with ⟨rfl, hnk, -⟩ | ⟨b₁, b₂, i, s, rfl, -, hk, -, hpv⟩
  · cases p with
    | blk b off s => exact h.resolve_blk hpl hr
    | addr a => cases hr
    | amb b₁ b₂ i s =>
      by_cases hk : InK M K i
      · exact absurd hk (hnk _ _ _ _ rfl)
      · rw [h.norm_amb_eq (h.choice i hk)]
        generalize hq : M.norm (.amb b₁ b₂ i s) = q at hr
        cases q with
        | blk => exact h.resolve_blk hpl hr
        | addr => cases hr
        | amb => cases hr with
          | amb hb ha ho hn' hA =>
            obtain ⟨cs, hv, -⟩ := h.blocks_some hb
            exact .amb hv ha ho hn' ((aligned_iff hpl).mp hA)
  · rw [h.normv_K hk hpv]; exact h.resolve_K hpl hk hn hr

/-- **An access through related pointers that resolves in the view
resolves alike in `M`** (the converse of `MRel.resolve`). -/
theorem MRel.resolve' (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {p pv : Ptr}
    (hp : PRel K M p pv) {n al b' off' : Nat} (hr : V.Resolve (V.norm pv) n al b' off') :
    M.Resolve (M.norm p) n al b' off' := by
  rcases hp with ⟨rfl, hnk, -⟩ | ⟨b₁, b₂, i, s, rfl, -, hk, -, hpv⟩
  · cases p with
    | blk b off s => exact h.resolve_blk' hpl hr
    | addr a => cases hr
    | amb b₁ b₂ i s =>
      by_cases hk : InK M K i
      · exact absurd hk (hnk _ _ _ _ rfl)
      · rw [h.norm_amb_eq (h.choice i hk)] at hr
        generalize hq : M.norm (.amb b₁ b₂ i s) = q at hr
        cases q with
        | blk => exact h.resolve_blk' hpl hr
        | addr => cases hr
        | amb => cases hr with
          | amb hb ha ho hn' hA =>
            obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
            exact .amb hb' ha ho hn' ((aligned_iff hpl).mpr hA)
  · rw [h.normv_K hk hpv] at hr; exact h.resolve_K' hpl hk hr

/-- **A change of a block's address, exposure or sharing**, made alike
in `M` and its view, keeps them related, the address kept once revealed
and the exposure kept. -/
theorem MRel.update_meta (h : MRel K M V) {x : BlockId} {blk : Block} {cs : Nat → AByte}
    (hx : M.blocks x = some blk) (hxv : V.blocks x = some { blk with contents := cs })
    (a : Option Nat) (e sh : Bool) (ha : blk.addr ≠ none → a = blk.addr) (he : blk.exposed = true → e = true) :
    MRel K (M.update x { blk with addr := a, exposed := e, shared := sh })
      (V.update x { blk with contents := cs, addr := a, exposed := e, shared := sh }) := by
  have hk : MemKeep M (M.update x { blk with addr := a, exposed := e, shared := sh }) :=
    MemKeep.update hx rfl ha he (fun a o => ⟨a, o⟩)
  obtain ⟨hh, hcb⟩ := h.offKeep hk rfl rfl (Nat.le_refl _)
  refine ⟨fun y => ?_, fun j hj => ?_, fun j hj => ?_, h.cons, fun j hj => ?_, ?_, h.bounded_update hx, h.repOff, h.classPair,
    h.repFresh, hh, hcb⟩
  · by_cases e' : y = x
    · subst e'
      obtain ⟨cs', hv', hc', hw'⟩ := h.blocks_some hx
      rw [hxv] at hv'
      have hcs : cs = cs' := by cases hv'; rfl
      subst hcs
      exact .inr ⟨{ blk with addr := a, exposed := e, shared := sh }, { blk with contents := cs, addr := a, exposed := e, shared := sh },
        by simp [Mem.update], by simp [Mem.update], cs, rfl, fun j => (hc' j).imp (·.mono hk), fun off ho => (hw' off ho).mono hk⟩
    · simp only [Mem.update, e', ↓reduceIte]
      rcases h.blocks y with hn | ⟨b₁, b₂, h₁, h₂, hr⟩
      · exact .inl hn
      · exact .inr ⟨b₁, b₂, h₁, h₂, hr.mono hk⟩
  · exact h.choiceK j ((InK.congr hk.rep).mp hj)
  · exact h.choice j (fun h' => hj ((InK.congr hk.rep).mpr h'))
  · exact fun h' => h.fresh j hj ((InK.congr hk.rep).mp h')
  · have e₁ := h.rest
    simp only [Mem.update]
    rw [← e₁]

theorem MRel.validAddr (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b : BlockId}
    {blk : Block} {cs : Nat → AByte} {a : Nat} (hv : ValidAddr M b blk a) :
    ValidAddr V b { blk with contents := cs } a := by
  obtain ⟨h₁, h₂, h₃, h₄, pl, hp, hpb⟩ := hv
  refine ⟨h₁, h₂, h₃, fun b' blk' a' hne hb' ha' hlt => ?_, pl, (hpl pl).mp hp, hpb⟩
  obtain ⟨blk₀, cs₀, hb₀, rfl, -⟩ := h.blocks_some' hb'
  exact h₄ b' blk₀ a' hne hb₀ ha' hlt

/-- **A reveal in `M` is a reveal in its view**, the memories after it
related. -/
theorem MRel.reveal (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b : BlockId}
    {M' : Mem} {a : Nat} (hr : Reveal M b M' a) : ∃ V', Reveal V b V' a ∧ MRel K M' V' := by
  cases hr with
  | known hb ha hadr =>
    obtain ⟨cs, hv, -⟩ := h.blocks_some hb
    exact ⟨V, .known hv ha hadr, h⟩
  | @fresh blk _ hb ha hadr hv =>
    obtain ⟨cs, hbv, -⟩ := h.blocks_some hb
    exact ⟨_, .fresh hbv ha hadr (h.validAddr hpl hv), h.update_meta hb hbv (some a) blk.exposed blk.shared (by simp [hadr]) id⟩

/-- **An exposure in `M` is an exposure in its view**, the memories
after it related. -/
theorem MRel.expose (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b : BlockId}
    {M' : Mem} {a : Nat} (hr : Expose M b M' a) : ∃ V', Expose V b V' a ∧ MRel K M' V' := by
  cases hr with
  | @mk M₁ blk₁ _ hrv hb₁ =>
    obtain ⟨V₁, hrv', h₁⟩ := h.reveal hpl hrv
    obtain ⟨cs, hbv, -⟩ := h₁.blocks_some hb₁
    exact ⟨_, .mk hrv' hbv, h₁.update_meta hb₁ hbv blk₁.addr true blk₁.shared (fun _ => rfl) (fun _ => rfl)⟩

/-- **A share in `M` is a share in its view**, the memories after it
related. -/
theorem MRel.share (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {b : BlockId}
    {M' : Mem} {a : Nat} (hr : Share M b M' a) : ∃ V', Share V b V' a ∧ MRel K M' V' := by
  cases hr with
  | @mk M₁ blk₁ _ hrv hb₁ =>
    obtain ⟨V₁, hrv', h₁⟩ := h.reveal hpl hrv
    obtain ⟨cs, hbv, -⟩ := h₁.blocks_some hb₁
    exact ⟨_, .mk hrv' hbv, h₁.update_meta hb₁ hbv blk₁.addr true true (fun _ => rfl) (fun _ => rfl)⟩

end

end VerifiedCC.Logic.VCG
