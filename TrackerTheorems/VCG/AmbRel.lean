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

/-- A real pointer against the view's: the same, or an ambiguity of a
class of `K` where the view has its upper block's start. -/
def PRel (K : List Nat) (M : Mem) (p pv : Ptr) : Prop :=
  p = pv ∨ ∃ b₁ b₂ i s, p = .amb b₁ b₂ i s ∧ InK M K i ∧ pv = .blk b₂ 0 s

/-- A real byte against the view's: the same, or the same fragment of
related pointers. -/
def ByteRel (K : List Nat) (M : Mem) (o ov : AByte) : Prop :=
  o = ov ∨ ∃ p pv k, o = .frag p k ∧ ov = .frag pv k ∧ PRel K M p pv

/-- A real block against the view's: the same but for related bytes. -/
def BlkRel (K : List Nat) (M : Mem) (blk blkv : Block) : Prop :=
  ∃ cs, blkv = { blk with contents := cs } ∧ ∀ j, ByteRel K M (blk.contents j) (cs j)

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
  rest : { V with blocks := M.blocks, ambChoice := M.ambChoice, constraints := M.constraints } = M

section
variable {K : List Nat} {M V : Mem}

theorem PRel.refl (K : List Nat) (M : Mem) (p : Ptr) : PRel K M p p := .inl rfl

theorem ByteRel.refl (K : List Nat) (M : Mem) (o : AByte) : ByteRel K M o o := .inl rfl

theorem PRel.loc {p pv : Ptr} (h : PRel K M p pv) : LocRel p.loc pv.loc := by
  rcases h with rfl | ⟨b₁, b₂, i, s, rfl, -, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨b₁, b₂, i, rfl, rfl⟩

/-- `InK` reads only the classes. -/
theorem InK.congr {M' : Mem} (he : M'.ambRep = M.ambRep) {j : Nat} : InK M' K j ↔ InK M K j := by
  simp only [InK, he]

theorem PRel.congr {M' : Mem} (he : M'.ambRep = M.ambRep) {p pv : Ptr} (h : PRel K M p pv) : PRel K M' p pv := by
  rcases h with h | ⟨b₁, b₂, i, s, h₁, hk, h₂⟩
  · exact .inl h
  · exact .inr ⟨b₁, b₂, i, s, h₁, (InK.congr he).mpr hk, h₂⟩

theorem ByteRel.congr {M' : Mem} (he : M'.ambRep = M.ambRep) {o ov : AByte} (h : ByteRel K M o ov) :
    ByteRel K M' o ov := by
  rcases h with h | ⟨p, pv, k, h₁, h₂, hp⟩
  · exact .inl h
  · exact .inr ⟨p, pv, k, h₁, h₂, hp.congr he⟩

theorem BlkRel.refl (K : List Nat) (M : Mem) (blk : Block) : BlkRel K M blk blk :=
  ⟨blk.contents, rfl, fun _ => .inl rfl⟩

theorem BlkRel.congr {M' : Mem} (he : M'.ambRep = M.ambRep) {blk blkv : Block} (h : BlkRel K M blk blkv) :
    BlkRel K M' blk blkv := by
  obtain ⟨cs, h₁, h₂⟩ := h
  exact ⟨cs, h₁, fun j => (h₂ j).congr he⟩

theorem MRel.ambRep (h : MRel K M V) : V.ambRep = M.ambRep := by
  have e := congrArg Mem.ambRep h.rest; simpa using e

theorem MRel.next (h : MRel K M V) : V.next = M.next := by
  have e := congrArg Mem.next h.rest; simpa using e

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
