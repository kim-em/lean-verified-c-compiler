/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapIte

/-!
# A real memory against its view

The real memory `M` of a run and a memory `V` of its view, for the
ambiguity classes `K` the view has committed to their upper blocks
(`MRel K M V`). `V` is `M` but for:
* pointer fragments: where `M` has a fragment of an ambiguity
  `.amb b₁ b₂ i s` of a class of `K`, `V` may have the same fragment of
  the literal `.blk b₂ 0 s` (`ByteRel`, `PRel`);
* the choices of the classes of `K`, true in `V` and not false in `M`;
* placement constraints, the same up to such locations (`LocRel`).

`locOf` reads a location `.amb b₁ b₂ i` as `b₂`'s placement, whatever
the choice, as it reads `.blk b₂ 0`: a constraint observed on the real
side holds exactly when its view twin does, and no constraint stands in
the way of committing a class of `K` to its upper block.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- `j` is in the class of one of the identifiers `K`. -/
def InK (M : Mem) (K : List Nat) (j : Nat) : Prop := ∃ i ∈ K, M.ambRep j = M.ambRep i

/-- The two candidates of an ambiguity, as an integer-to-pointer
conversion (`IntToPtr.two`) or a `malloc` makes it: distinct blocks,
both revealed and exposed, the lower ending where the upper starts; the
upper one a live allocation of the environment's heap (`Owner.envHeap`),
which the fragment never frees, the lower one not empty (`malloc`'s
`NoEmptyExposed`). -/
def Adj (M : Mem) (b₁ b₂ : BlockId) : Prop :=
  b₁ ≠ b₂ ∧ ∃ blk₁ blk₂ a₁, M.blocks b₁ = some blk₁ ∧ M.blocks b₂ = some blk₂ ∧ blk₁.addr = some a₁ ∧
    blk₁.exposed = true ∧ blk₂.addr = some (a₁ + blk₁.size) ∧
    (blk₂.exposed = true ∧ blk₂.alive = true ∧ blk₂.owner = .envHeap ∧ 0 < blk₁.size)

/-- `p` is no ambiguity of a class of `K`. -/
def NotK (K : List Nat) (M : Mem) (p : Ptr) : Prop := ∀ b₁ b₂ i s, p = .amb b₁ b₂ i s → ¬ InK M K i

/-- A real pointer against the view's: the same, not an ambiguity of a
class of `K`; or an ambiguity of a class of `K` (`Adj`) where the view
has its upper block's start. -/
def PRel (K : List Nat) (M : Mem) (p pv : Ptr) : Prop :=
  (p = pv ∧ NotK K M p) ∨ ∃ b₁ b₂ i s, p = .amb b₁ b₂ i s ∧ InK M K i ∧ Adj M b₁ b₂ ∧ pv = .blk b₂ 0 s

/-- A real byte against the view's: the same, not a fragment, or the
same fragment of related pointers. -/
def ByteRel (K : List Nat) (M : Mem) (o ov : AByte) : Prop :=
  (o = ov ∧ ∀ p k, o ≠ .frag p k) ∨ ∃ p pv k, o = .frag p k ∧ ov = .frag pv k ∧ PRel K M p pv

/-- The bytes read as a pointer from a real block and from the view's:
both a pointer copied whole, related, or neither (`wholePtr`). -/
def WholeRel (K : List Nat) (M : Mem) (bs bsv : List AByte) : Prop :=
  (wholePtr bs = none ∧ wholePtr bsv = none) ∨
    ∃ p pv, wholePtr bs = some p ∧ wholePtr bsv = some pv ∧ PRel K M p pv

/-- A real block against the view's: the same but for related bytes,
read alike as whole pointers. -/
def BlkRel (K : List Nat) (M : Mem) (blk blkv : Block) : Prop :=
  ∃ cs, blkv = { blk with contents := cs } ∧ (∀ j, ByteRel K M (blk.contents j) (cs j)) ∧
    ∀ off, WholeRel K M (getBytes blk off 8) (getBytes { blk with contents := cs } off 8)

/-- A real location against the view's. -/
def LocRel (l lv : Loc) : Prop := l = lv ∨ ∃ b₁ b₂ i, l = .amb b₁ b₂ i ∧ lv = .blk b₂ 0

/-- A real placement constraint against the view's. -/
def ConRel (c cv : PlaceCon) : Prop := LocRel c.p cv.p ∧ LocRel c.q cv.q ∧ c.eq = cv.eq

/-- Real constraints against the view's, one by one. -/
inductive ConsRel : List PlaceCon → List PlaceCon → Prop
  | nil : ConsRel [] []
  | cons {c cv cs csv} : ConRel c cv → ConsRel cs csv → ConsRel (c :: cs) (cv :: csv)

/-- **A real memory against its view** (module documentation). -/
structure MRel (K : List Nat) (M V : Mem) : Prop where
  blocks : ∀ x, (M.blocks x = none ∧ V.blocks x = none) ∨
    ∃ blk blkv, M.blocks x = some blk ∧ V.blocks x = some blkv ∧ BlkRel K M blk blkv
  choiceK : ∀ j, InK M K j → V.choiceOf j = some true ∧ M.choiceOf j ≠ some false
  choice : ∀ j, ¬ InK M K j → V.choiceOf j = M.choiceOf j
  cons : ConsRel M.constraints V.constraints
  /-- No identifier a later conversion may take is of a class of `K`. -/
  fresh : ∀ j, M.ambNext ≤ j → ¬ InK M K j
  rest : { V with blocks := M.blocks, ambChoice := M.ambChoice, constraints := M.constraints } = M
  /-- No block at or above `next` (`Mem.Fresh`): an allocation takes a new identifier. -/
  bounded : ∀ x, M.next ≤ x → M.blocks x = none

section
variable {K : List Nat} {M V : Mem}

theorem PRel.loc {p pv : Ptr} (h : PRel K M p pv) : LocRel p.loc pv.loc := by
  rcases h with ⟨rfl, -⟩ | ⟨b₁, b₂, i, s, rfl, -, -, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨b₁, b₂, i, rfl, rfl⟩

/-- `InK` reads only the classes. -/
theorem InK.congr {M' : Mem} (he : M'.ambRep = M.ambRep) {j : Nat} : InK M' K j ↔ InK M K j := by
  simp only [InK, he]

/-- `M'` keeps the classes of `M` and what `Adj` reads of its blocks:
sizes, addresses once revealed, exposure, and the live heap blocks
live, with their owner. -/
structure MemKeep (M M' : Mem) : Prop where
  rep : M'.ambRep = M.ambRep
  blk : ∀ x blk, M.blocks x = some blk → ∃ blk', M'.blocks x = some blk' ∧ blk'.size = blk.size ∧
    (blk.addr ≠ none → blk'.addr = blk.addr) ∧ (blk.exposed = true → blk'.exposed = true) ∧
    (blk.alive = true → blk.owner = .envHeap → blk'.alive = true ∧ blk'.owner = .envHeap)

theorem MemKeep.refl (M : Mem) : MemKeep M M := ⟨rfl, fun _ blk h => ⟨blk, h, rfl, fun _ => rfl, id, fun a o => ⟨a, o⟩⟩⟩

theorem MemKeep.trans {M₁ M₂ M₃ : Mem} (h₁ : MemKeep M₁ M₂) (h₂ : MemKeep M₂ M₃) : MemKeep M₁ M₃ := by
  refine ⟨h₂.rep.trans h₁.rep, fun x blk hb => ?_⟩
  obtain ⟨blk', hb', hs, ha, he, hl⟩ := h₁.blk x blk hb
  obtain ⟨blk'', hb'', hs', ha', he', hl'⟩ := h₂.blk x blk' hb'
  refine ⟨blk'', hb'', hs'.trans hs, fun h => ?_, fun h => he' (he h), fun a o => hl' (hl a o).1 (hl a o).2⟩
  rw [ha' (by rw [ha h]; exact h), ha h]

/-- A change of a block that keeps its size, its address once revealed
and its exposure. -/
theorem MemKeep.update {M : Mem} {x : BlockId} {blk blk' : Block} (hx : M.blocks x = some blk)
    (hs : blk'.size = blk.size) (ha : blk.addr ≠ none → blk'.addr = blk.addr)
    (he : blk.exposed = true → blk'.exposed = true)
    (hl : blk.alive = true → blk.owner = .envHeap → blk'.alive = true ∧ blk'.owner = .envHeap) :
    MemKeep M (M.update x blk') := by
  refine ⟨rfl, fun y b hb => ?_⟩
  by_cases e : y = x
  · subst e; rw [hx] at hb; cases hb
    exact ⟨blk', by simp [Mem.update], hs, ha, he, hl⟩
  · exact ⟨b, by simp [Mem.update, e, hb], rfl, fun _ => rfl, id, fun a o => ⟨a, o⟩⟩

theorem Adj.mono {M' : Mem} (hk : MemKeep M M') {b₁ b₂ : BlockId} (h : Adj M b₁ b₂) : Adj M' b₁ b₂ := by
  obtain ⟨hne, blk₁, blk₂, a₁, h₁, h₂, ha₁, he₁, ha₂, he₂, hl₂, ho₂, hz⟩ := h
  obtain ⟨blk₁', h₁', hs₁, ha₁', he₁', -⟩ := hk.blk _ _ h₁
  obtain ⟨blk₂', h₂', -, ha₂', he₂', hl₂'⟩ := hk.blk _ _ h₂
  refine ⟨hne, blk₁', blk₂', a₁, h₁', h₂', ?_, he₁' he₁, ?_, he₂' he₂, (hl₂' hl₂ ho₂).1, (hl₂' hl₂ ho₂).2, hs₁ ▸ hz⟩
  · rw [ha₁' (by simp [ha₁]), ha₁]
  · rw [ha₂' (by simp [ha₂]), ha₂, hs₁]

theorem NotK.mono {M' : Mem} (hk : MemKeep M M') {p : Ptr} (h : NotK K M p) : NotK K M' p :=
  fun b₁ b₂ i s hp hi => h b₁ b₂ i s hp ((InK.congr hk.rep).mp hi)

theorem PRel.mono {M' : Mem} (hk : MemKeep M M') {p pv : Ptr} (h : PRel K M p pv) : PRel K M' p pv := by
  rcases h with ⟨h, hn⟩ | ⟨b₁, b₂, i, s, h₁, hi, ha, h₂⟩
  · exact .inl ⟨h, hn.mono hk⟩
  · exact .inr ⟨b₁, b₂, i, s, h₁, (InK.congr hk.rep).mpr hi, ha.mono hk, h₂⟩

theorem ByteRel.mono {M' : Mem} (hk : MemKeep M M') {o ov : AByte} (h : ByteRel K M o ov) :
    ByteRel K M' o ov := by
  rcases h with h | ⟨p, pv, k, h₁, h₂, hp⟩
  · exact .inl h
  · exact .inr ⟨p, pv, k, h₁, h₂, hp.mono hk⟩

theorem WholeRel.mono {M' : Mem} (hk : MemKeep M M') {bs bsv : List AByte} (h : WholeRel K M bs bsv) :
    WholeRel K M' bs bsv := by
  rcases h with h | ⟨p, pv, h₁, h₂, hp⟩
  · exact .inl h
  · exact .inr ⟨p, pv, h₁, h₂, hp.mono hk⟩

theorem BlkRel.mono {M' : Mem} (hk : MemKeep M M') {blk blkv : Block} (h : BlkRel K M blk blkv) :
    BlkRel K M' blk blkv := by
  obtain ⟨cs, h₁, h₂, h₃⟩ := h
  exact ⟨cs, h₁, fun j => (h₂ j).mono hk, fun off => (h₃ off).mono hk⟩

theorem MRel.ambRep (h : MRel K M V) : V.ambRep = M.ambRep := by
  have e := congrArg Mem.ambRep h.rest; simpa using e

theorem MRel.next (h : MRel K M V) : V.next = M.next := by
  have e := congrArg Mem.next h.rest; simpa using e

/-- The memory of an update of an existing block has no block at or
above `next`. -/
theorem MRel.bounded_update (h : MRel K M V) {x : BlockId} {blk blk' : Block} (hx : M.blocks x = some blk) :
    ∀ y, (M.update x blk').next ≤ y → (M.update x blk').blocks y = none := by
  intro y hy
  have hne : y ≠ x := by rintro rfl; rw [h.bounded y hy] at hx; cases hx
  simp only [Mem.update, hne, ↓reduceIte] at hy ⊢; exact h.bounded y hy

theorem MRel.clock (h : MRel K M V) : V.clock = M.clock := by
  have e := congrArg Mem.clock h.rest; simpa using e

theorem MRel.ambNext (h : MRel K M V) : V.ambNext = M.ambNext := by
  have e := congrArg Mem.ambNext h.rest; simpa using e

/-- The choice of a class of `K` in `M`: none, or its upper block. -/
theorem MRel.choiceK' (h : MRel K M V) {j : Nat} (hj : InK M K j) :
    V.choiceOf j = some true ∧ (M.choiceOf j = none ∨ M.choiceOf j = some true) := by
  obtain ⟨hv, hm⟩ := h.choiceK j hj
  refine ⟨hv, ?_⟩
  cases e : M.choiceOf j with
  | none => exact .inl rfl
  | some x => cases x <;> simp_all

end

end VerifiedCC.Logic.VCG
