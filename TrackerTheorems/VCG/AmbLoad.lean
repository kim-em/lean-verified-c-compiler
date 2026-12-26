/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbAccess

/-!
# Loads and stores in a real memory and in its view

An access through related pointers records its commit alike (`MRel.commit`):
the view has committed a class of `K` already, and `M` commits it to the
same upper block.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

section
variable {K : List Nat} {M V : Mem}

theorem commit_ambRep (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).ambRep = m.ambRep := by
  cases p <;> simp only [Mem.commit] <;> (try split) <;> rfl

theorem commit_constraints (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).constraints = m.constraints := by
  cases p <;> simp only [Mem.commit] <;> (try split) <;> rfl

theorem commit_ambNext (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).ambNext = m.ambNext := by
  cases p <;> simp only [Mem.commit] <;> (try split) <;> rfl

theorem memKeep_commit (m : Mem) (p : Ptr) (c : Bool) : MemKeep m (m.commit p c) :=
  ⟨commit_ambRep m p c, fun x blk hb => ⟨blk, by rw [PtrTo.commit_blocks]; exact hb, rfl, fun _ => rfl, id⟩⟩

/-- A commit of `i`'s class, read at `j`. -/
theorem choiceOf_commit_amb (m : Mem) {b₁ b₂ i : Nat} {s : PtrSub} (c : Bool) (j : Nat) :
    (m.commit (.amb b₁ b₂ i s) c).choiceOf j =
      if m.choiceOf i = none ∧ m.ambRep j = m.ambRep i then some c else m.choiceOf j := by
  simp only [Mem.commit]
  by_cases h : m.choiceOf i = none
  · simp only [h, ↓reduceIte, true_and]
    simp only [Mem.choiceOf]
  · simp [h]

/-- The memories after a commit of related pointers to their upper
blocks, related. -/
theorem MRel.commit (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) :
    MRel K (M.commit p true) (V.commit pv true) := by
  have hk := memKeep_commit M p true
  have hrep := h.ambRep
  have hblk : ∀ x, (M.commit p true).blocks x = M.blocks x := fun x => by rw [PtrTo.commit_blocks]
  rcases hp with ⟨rfl, hnk⟩ | ⟨b₁, b₂, i, s, rfl, hi, -, rfl⟩
  · cases p with
    | amb b₁ b₂ i s =>
      have hi := hnk _ _ _ _ rfl
      have hci := h.choice i hi
      refine ⟨fun x => ?_, fun j hj => ?_, fun j hj => ?_, ?_, fun j hj h' => h.fresh j (by simpa [commit_ambNext] using hj) ((InK.congr hk.rep).mp h'), ?_⟩
      · rw [hblk, PtrTo.commit_blocks]
        rcases h.blocks x with hn | ⟨b, bv, h₁, h₂, hr⟩
        · exact .inl hn
        · exact .inr ⟨b, bv, h₁, h₂, hr.mono hk⟩
      · have hj' := (InK.congr hk.rep).mp hj
        have hne : M.ambRep j ≠ M.ambRep i := fun e => hi (by obtain ⟨k, hk', e'⟩ := hj'; exact ⟨k, hk', e ▸ e'⟩)
        rw [choiceOf_commit_amb, choiceOf_commit_amb, hrep]
        simp only [hne, and_false, ↓reduceIte]
        exact h.choiceK j hj'
      · have hj' : ¬ InK M K j := fun e => hj ((InK.congr hk.rep).mpr e)
        rw [choiceOf_commit_amb, choiceOf_commit_amb, hrep, hci, h.choice j hj']
      · rw [commit_constraints, commit_constraints]; exact h.cons
      · have e₁ := h.rest
        simp only [Mem.commit, hci]
        split
        · rw [← e₁]
        · exact e₁
    | blk => exact h
    | addr => exact h
  · refine ⟨fun x => ?_, fun j hj => ?_, fun j hj => ?_, ?_, fun j hj h' => h.fresh j (by simpa [commit_ambNext] using hj) ((InK.congr hk.rep).mp h'), ?_⟩
    · rw [hblk]
      rcases h.blocks x with hn | ⟨b, bv, h₁, h₂, hr⟩
      · exact .inl hn
      · exact .inr ⟨b, bv, h₁, h₂, hr.mono hk⟩
    · have hj' := (InK.congr hk.rep).mp hj
      refine ⟨(h.choiceK j hj').1, ?_⟩
      rw [choiceOf_commit_amb]
      split
      · simp
      · exact (h.choiceK j hj').2
    · have hj' : ¬ InK M K j := fun e => hj ((InK.congr hk.rep).mpr e)
      have hne : M.ambRep j ≠ M.ambRep i := fun e => hj' (by obtain ⟨k, hk', e'⟩ := hi; exact ⟨k, hk', e.trans e'⟩)
      show V.choiceOf j = _
      rw [choiceOf_commit_amb]
      simp only [hne, and_false, ↓reduceIte]
      exact h.choice j hj'
    · rw [commit_constraints]; exact h.cons
    · have e₁ := h.rest
      simp only [Mem.commit]
      split
      · rw [← e₁]
      · exact e₁

theorem MRel.isAlive (h : MRel K M V) (x : BlockId) : V.isAlive x ↔ M.isAlive x := by
  constructor
  · rintro ⟨blkv, hb, ha⟩
    obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
    exact ⟨blk, hb', ha⟩
  · rintro ⟨blk, hb, ha⟩
    obtain ⟨cs, hv, -⟩ := h.blocks_some hb
    exact ⟨_, hv, ha⟩

theorem MRel.livePtr (h : MRel K M V) (q : Ptr) : V.LivePtr q ↔ M.LivePtr q := by
  cases q <;> simp only [Mem.LivePtr, h.isAlive]

/-- A block already so: the update is no change. -/
theorem update_self {m : Mem} {x : BlockId} {blk : Block} (hx : m.blocks x = some blk) : m.update x blk = m := by
  cases m
  simp only [Mem.update, Mem.mk.injEq, and_true]
  funext y
  split <;> simp_all

/-- **A pointer converted to an integer alike** in `M` and its view. -/
theorem MRel.ptrToInt (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {q : Ptr} {M' : Mem}
    {v : BitVec 64} (hr : PtrToInt M q M' v) : ∃ V', PtrToInt V q V' v ∧ MRel K M' V' := by
  cases hr with
  | blk hb ho he =>
    obtain ⟨cs, hv, -⟩ := h.blocks_some hb
    obtain ⟨V', he', h'⟩ := h.expose hpl he
    exact ⟨V', .blk hv ho he', h'⟩
  | addr => exact ⟨V, .addr, h⟩
  | amb he =>
    obtain ⟨V', he', h'⟩ := h.expose hpl he
    exact ⟨V', .amb he', h'⟩

/-- **A pointer revealed alike** in `M` and its view. -/
theorem MRel.revealPtr (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {q : Ptr} {M' : Mem}
    (hr : RevealPtr M q M') : ∃ V', RevealPtr V q V' ∧ MRel K M' V' := by
  cases hr with
  | blk hr =>
    obtain ⟨V', hr', h'⟩ := h.reveal hpl hr
    exact ⟨V', .blk hr', h'⟩
  | addr => exact ⟨V, .addr, h⟩
  | amb hr =>
    obtain ⟨V', hr', h'⟩ := h.reveal hpl hr
    exact ⟨V', .amb hr', h'⟩

/-- **A dead block's address revealed alike** in `M` and its view. -/
theorem MRel.revealDead (h : MRel K M V) (hpl : ∀ pl, Placement M pl ↔ Placement V pl) {q : Ptr} {M' : Mem}
    (hr : RevealDead M q M') : ∃ V', RevealDead V q V' ∧ MRel K M' V' := by
  cases hr with
  | known hb ha hadr =>
    obtain ⟨cs, hv, -⟩ := h.blocks_some hb
    exact ⟨V, .known hv ha hadr, h⟩
  | @fresh b off s blk a hb ha hadr hd =>
    obtain ⟨cs, hv, -⟩ := h.blocks_some hb
    obtain ⟨h₁, h₂, h₃, pl, hp, hpb⟩ := hd
    exact ⟨_, .fresh hv ha hadr ⟨h₁, h₂, h₃, pl, (hpl pl).mp hp, hpb⟩,
      h.update_meta hb hv (some a) blk.exposed blk.shared (by simp [hadr]) id⟩
  | none hb => exact ⟨V, .none (h.blocks_none.mpr hb), h⟩
  | other ho => exact ⟨V, .other ho, h⟩

theorem MRel.fragAddr (h : MRel K M V) (q : Ptr) : V.fragAddr q = M.fragAddr q := by
  cases q with
  | blk b off s =>
    rcases h.blocks b with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, cs, rfl, -⟩ <;> simp [Mem.fragAddr, h₁, h₂]
  | addr => rfl
  | amb b₁ b₂ i s =>
    rcases h.blocks b₂ with ⟨h₁, h₂⟩ | ⟨blk, blkv, h₁, h₂, cs, rfl, -⟩ <;> simp [Mem.fragAddr, Mem.ptrAddr, h₁, h₂]

/-- How `M` and its view read related pointers: alike, or an unresolved
ambiguity of a class of `K`, read as itself with both candidates alive,
or as one past the lower with the upper dead. -/
theorem MRel.norm_cases (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) :
    M.norm p = V.norm pv ∨ ∃ b₁ b₂ i s, p = .amb b₁ b₂ i s ∧ Adj M b₁ b₂ ∧ pv = .blk b₂ 0 s ∧
      M.choiceOf i = none ∧
      ((M.aliveB b₂ = true ∧ M.aliveB b₁ = true ∧ M.norm p = p) ∨
        (M.aliveB b₂ = false ∧ M.norm p = .blk b₁ (M.blockSize b₁) .whole)) := by
  rcases hp with ⟨rfl, hnk⟩ | ⟨b₁, b₂, i, s, rfl, hi, hadj, rfl⟩
  · left
    cases p with
    | amb b₁ b₂ i s => exact (h.norm_amb_eq (h.choice i (hnk _ _ _ _ rfl))).symm
    | _ => rfl
  · rcases h.choiceK' hi with ⟨-, hc | hc⟩
    · cases e₂ : M.aliveB b₂
      · exact .inr ⟨b₁, b₂, i, s, rfl, hadj, rfl, hc, .inr ⟨e₂, by simp [Mem.norm, hc, e₂]⟩⟩
      · cases e₁ : M.aliveB b₁
        · left; simp [Mem.norm, hc, e₂, e₁]
        · exact .inr ⟨b₁, b₂, i, s, rfl, hadj, rfl, hc, .inl ⟨e₂, e₁, by simp [Mem.norm, hc, e₂, e₁]⟩⟩
    · left; simp [Mem.norm, hc]

/-- The upper candidate's address, read through the lower's end. -/
theorem Adj.fragAddr {b₁ b₂ : BlockId} {s : PtrSub} (h : Adj M b₁ b₂) :
    M.fragAddr (.blk b₁ (M.blockSize b₁) .whole) = M.fragAddr (.blk b₂ 0 s) := by
  obtain ⟨-, blk₁, blk₂, a₁, h₁, h₂, ha₁, -, ha₂, -⟩ := h
  simp [Mem.fragAddr, Mem.blockSize, h₁, h₂, ha₁, ha₂]

/-- An ambiguity with its upper candidate alive has that block's address. -/
theorem fragAddr_amb {m : Mem} {b₁ b₂ i : Nat} {s s' : PtrSub} (h : m.aliveB b₂ = true) :
    m.fragAddr (.amb b₁ b₂ i s) = m.fragAddr (.blk b₂ 0 s') := by
  simp only [Mem.aliveB] at h
  cases e : m.blocks b₂ with
  | none => simp [e] at h
  | some blk => simp_all [Mem.fragAddr, Mem.ptrAddr]

/-- **Related bytes have the same integer value** in `M` and its view. -/
theorem MRel.intByte (h : MRel K M V) {o ov : AByte} (ho : ByteRel K M o ov) : V.intByte ov = M.intByte o := by
  rcases ho with ⟨rfl, hnf⟩ | ⟨p, pv, k, rfl, rfl, hp⟩
  · cases o with
    | frag q k => exact absurd rfl (hnf q k)
    | _ => rfl
  · simp only [Mem.intByte]
    rcases h.norm_cases hp with he | ⟨b₁, b₂, i, s, rfl, hadj, rfl, -, ⟨h₂, -, hn⟩ | ⟨-, hn⟩⟩
    · rw [← he, h.fragAddr]
    · rw [hn, h.fragAddr, fragAddr_amb h₂]
      rfl
    · rw [hn, h.fragAddr, hadj.fragAddr]
      rfl

end

end VerifiedCC.Logic.VCG
