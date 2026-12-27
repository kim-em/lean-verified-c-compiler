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

/-- **No live block is empty.** -/
def NoEmptyLive (M : Mem) : Prop := ∀ b blk, M.blocks b = some blk → blk.alive = true → 0 < blk.size

/-! ### No live block of a reveal is new: `LBack` -/

/-- Every live block of `m'` is a live block of `m`, of the same size. -/
def LBack (m m' : Mem) : Prop :=
  ∀ b blk', m'.blocks b = some blk' → blk'.alive = true →
    ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.size = blk'.size

theorem LBack.refl (m : Mem) : LBack m m := fun _ blk h ha => ⟨blk, h, ha, rfl⟩

theorem LBack.trans {m₁ m₂ m₃ : Mem} (h₁ : LBack m₁ m₂) (h₂ : LBack m₂ m₃) : LBack m₁ m₃ := by
  intro b blk₃ hb ha
  obtain ⟨blk₂, hb₂, ha₂, hs₂⟩ := h₂ b blk₃ hb ha
  obtain ⟨blk₁, hb₁, ha₁, hs₁⟩ := h₁ b blk₂ hb₂ ha₂
  exact ⟨blk₁, hb₁, ha₁, hs₁.trans hs₂⟩

theorem NoEmptyLive.back {m m' : Mem} (h : NoEmptyLive m) (hk : LBack m m') : NoEmptyLive m' := by
  intro b blk' hb ha
  obtain ⟨blk, hb₀, ha₀, hs⟩ := hk b blk' hb ha
  rw [← hs]; exact h b blk hb₀ ha₀

theorem _root_.VerifiedCC.Proof.CStep.Shape.lback {m m' : Mem} (h : VerifiedCC.Proof.CStep.Shape m m') : LBack m m' := by
  intro b blk' hb ha
  obtain ⟨blk, hb₀, hs, -, hal, -⟩ := h.back b blk' hb
  exact ⟨blk, hb₀, by rw [← hal]; exact ha, hs.symm⟩

theorem lb_update {m : Mem} {b : BlockId} {blk blk' : Block} (hb : m.blocks b = some blk) (h : VerifiedCC.Proof.CStep.SameSkel blk blk') :
    LBack m (m.update b blk') :=
  (VerifiedCC.Proof.CStep.Shape.update hb h).lback

theorem lb_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : LBack m m' := by
  cases h with
  | known => exact LBack.refl m
  | fresh hb => exact lb_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lb_revealDead {m m' : Mem} {p : Ptr} (h : RevealDead m p m') : LBack m m' := by
  cases h with
  | known => exact LBack.refl m
  | none => exact LBack.refl m
  | other => exact LBack.refl m
  | fresh hb => exact lb_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem lb_revealPtr {m m' : Mem} {p : Ptr} (h : RevealPtr m p m') : LBack m m' := by
  cases h with
  | blk hr => exact lb_reveal hr
  | addr => exact LBack.refl m
  | amb hr => exact lb_reveal hr

theorem NoEmptyLive.commit {m : Mem} (h : NoEmptyLive m) (p : Ptr) (c : Bool) : NoEmptyLive (m.commit p c) :=
  fun b blk hb => h b blk (by rw [PtrTo.commit_blocks] at hb; exact hb)

theorem NoEmptyLive.pickAt {m m' : Mem} {b off : Nat} {xs : List (BitVec 8)} (h : NoEmptyLive m)
    (hp : PickAt m b off xs m') : NoEmptyLive m' := by
  cases hp with
  | mk hb _ _ _ => exact h.back (lb_update hb ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩)

theorem NoEmptyLive.revealMore {m m' : Mem} (h : NoEmptyLive m) (hr : RevealMore m m') : NoEmptyLive m' := by
  induction hr with
  | refl => exact h
  | step hr _ ih => exact ih (h.back (lb_reveal hr))
  | dead hd _ ih => exact ih (h.back (lb_revealDead hd))

theorem lb_revealFrags {m m' : Mem} {bs : List AByte} (h : RevealFrags m bs m') : LBack m m' := by
  induction h with
  | nil => exact LBack.refl _
  | fragLive _ hp _ ih => exact (lb_revealPtr hp).trans ih
  | fragDead _ hd _ ih => exact (lb_revealDead hd).trans ih
  | other _ _ ih => exact ih

section
variable {K : KG} {M V : Mem}

theorem NoEmptyLive.of_view (hM : MRel K M V) (h : NoEmptyLive V) : NoEmptyLive M := by
  intro b blk hb ha
  obtain ⟨cs, hv, -⟩ := hM.blocks_some hb
  have := h b _ hv; exact this ha

theorem NoEmptyLive.to_view (hM : MRel K M V) (h : NoEmptyLive M) : NoEmptyLive V := by
  intro b blkv hb ha
  obtain ⟨blk, cs, hb', rfl, -⟩ := hM.blocks_some' hb
  exact h b blk hb' ha


theorem commit_ambRep (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).ambRep = m.ambRep := by
  cases p <;> simp only [Mem.commit] <;> (try split) <;> rfl

theorem commit_constraints (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).constraints = m.constraints := by
  cases p <;> simp only [Mem.commit] <;> (try split) <;> rfl

theorem commit_ambNext (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).ambNext = m.ambNext := by
  cases p <;> simp only [Mem.commit] <;> (try split) <;> rfl

theorem commit_next (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).next = m.next := by
  cases p <;> simp only [Mem.commit] <;> (try split) <;> rfl

theorem commit_extCalls (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).extCalls = m.extCalls := by
  cases p <;> simp only [Mem.commit] <;> (try split) <;> rfl

theorem memKeep_commit (m : Mem) (p : Ptr) (c : Bool) : MemKeep m (m.commit p c) :=
  ⟨commit_ambRep m p c, Nat.le_of_eq (commit_ambNext m p c).symm, fun x blk hb => ⟨blk, by rw [PtrTo.commit_blocks]; exact hb, rfl, fun _ => rfl, id, fun a o => ⟨a, o⟩⟩⟩

/-- A commit of `i`'s class, read at `j`. -/
theorem choiceOf_commit_amb (m : Mem) {b₁ b₂ i : Nat} {s : PtrSub} (c : Bool) (j : Nat) :
    (m.commit (.amb b₁ b₂ i s) c).choiceOf j =
      if m.choiceOf i = none ∧ m.ambRep j = m.ambRep i then some c else m.choiceOf j := by
  simp only [Mem.commit]
  by_cases h : m.choiceOf i = none
  · simp only [h, ↓reduceIte, true_and]
    simp only [Mem.choiceOf]
  · simp [h]

/-- A commit of a pointer whose class has a choice is no change. -/
theorem commit_chosen {m : Mem} {b₁ b₂ i : Nat} {s : PtrSub} {c : Bool} {x : Bool} (hc : m.choiceOf i = some x) :
    m.commit (.amb b₁ b₂ i s) c = m := by
  simp [Mem.commit, hc]

/-- The memories after a commit of related pointers to their upper
blocks, related. -/
theorem MRel.commit (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) :
    MRel K (M.commit p true) (V.commit pv true) := by
  have hk := memKeep_commit M p true
  have hblk : ∀ x, (M.commit p true).blocks x = M.blocks x := fun x => by rw [PtrTo.commit_blocks]
  rcases hp with ⟨rfl, hnk, -⟩ | ⟨b₁, b₂, i, s, rfl, -, hi, -, hpv⟩
  · cases p with
    | amb b₁ b₂ i s =>
      have hi := hnk _ _ _ _ rfl
      have hci := h.choice i hi
      obtain ⟨r₁, r₂, r₃⟩ := h.reps_keep (commit_ambRep M _ true) (commit_ambRep V _ true) (commit_ambNext M _ true)
      obtain ⟨hh, hcb⟩ := h.offKeep hk (commit_constraints M _ true) (commit_extCalls M _ true)
        (Nat.le_of_eq (commit_next M _ true).symm)
      refine ⟨fun x => ?_, fun j hj => ?_, fun j hj => ?_, ?_, fun j hj h' => h.fresh j (by simpa [commit_ambNext] using hj) ((InK.congr hk.rep).mp h'), ?_,
        fun y hy => by rw [hblk]; exact h.bounded y (by rwa [commit_next] at hy), r₁, r₂, r₃, hh, hcb⟩
      · rw [hblk, PtrTo.commit_blocks]
        rcases h.blocks x with hn | ⟨b, bv, h₁, h₂, hr⟩
        · exact .inl hn
        · exact .inr ⟨b, bv, h₁, h₂, hr.mono hk⟩
      · have hj' := (InK.congr hk.rep).mp hj
        have hne : M.ambRep j ≠ M.ambRep i := fun e => hi (by obtain ⟨k, hk', e'⟩ := hj'; exact ⟨k, hk', e ▸ e'⟩)
        have hne' : V.ambRep j ≠ V.ambRep i := fun e => hne ((h.repOff i j hi).mpr e.symm).symm
        rw [choiceOf_commit_amb, choiceOf_commit_amb]
        simp only [hne, hne', and_false, ↓reduceIte]
        exact h.choiceK j hj'
      · have hj' : ¬ InK M K j := fun e => hj ((InK.congr hk.rep).mpr e)
        rw [choiceOf_commit_amb, choiceOf_commit_amb, hci, h.choice j hj']
        simp only [(h.repOff j i hj').symm]
      · rw [commit_constraints, commit_constraints]; exact h.cons
      · have e₁ := h.rest
        simp only [Mem.commit, hci]
        split
        · rw [← e₁]
        · exact e₁
    | blk => exact h
    | addr => exact h
  · have hV : V.commit pv true = V := by
      rcases hpv with rfl | rfl
      · rfl
      · exact commit_chosen (h.choiceK i hi).1
    rw [hV]
    obtain ⟨r₁, r₂, r₃⟩ := h.reps_keep (commit_ambRep M _ true) rfl (commit_ambNext M _ true)
    obtain ⟨hh, hcb⟩ := h.offKeep hk (commit_constraints M _ true) (commit_extCalls M _ true)
      (Nat.le_of_eq (commit_next M _ true).symm)
    refine ⟨fun x => ?_, fun j hj => ?_, fun j hj => ?_, ?_, fun j hj h' => h.fresh j (by simpa [commit_ambNext] using hj) ((InK.congr hk.rep).mp h'), ?_,
        fun y hy => by rw [hblk]; exact h.bounded y (by rwa [commit_next] at hy), r₁, r₂, r₃, hh, hcb⟩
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
    M.norm p = V.norm pv ∨ ∃ b₁ b₂ i s, p = .amb b₁ b₂ i s ∧ Adj M b₁ b₂ ∧ (pv = .blk b₂ 0 s ∨ pv = p) ∧
      V.norm pv = .blk b₂ 0 s ∧ M.choiceOf i = none ∧
      ((M.aliveB b₂ = true ∧ M.aliveB b₁ = true ∧ M.norm p = p) ∨
        (M.aliveB b₂ = false ∧ M.norm p = .blk b₁ (M.blockSize b₁) .whole)) := by
  rcases hp with ⟨rfl, hnk, -⟩ | ⟨b₁, b₂, i, s, rfl, -, hi, hadj, hpv⟩
  · left
    cases p with
    | amb b₁ b₂ i s => exact (h.norm_amb_eq (h.choice i (hnk _ _ _ _ rfl))).symm
    | _ => rfl
  · rcases h.choiceK' hi with ⟨-, hc | hc⟩
    · cases e₂ : M.aliveB b₂
      · exact .inr ⟨b₁, b₂, i, s, rfl, hadj, hpv, h.normv_K hi hpv, hc, .inr ⟨e₂, by simp [Mem.norm, hc, e₂]⟩⟩
      · cases e₁ : M.aliveB b₁
        · left; rw [h.normv_K hi hpv]; simp [Mem.norm, hc, e₂, e₁]
        · exact .inr ⟨b₁, b₂, i, s, rfl, hadj, hpv, h.normv_K hi hpv, hc, .inl ⟨e₂, e₁, by simp [Mem.norm, hc, e₂, e₁]⟩⟩
    · left; rw [h.normv_K hi hpv]; simp [Mem.norm, hc]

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
    rcases h.norm_cases hp with he | ⟨b₁, b₂, i, s, rfl, hadj, -, hvn, -, ⟨h₂, -, hn⟩ | ⟨-, hn⟩⟩
    · rw [← he, h.fragAddr]
    · rw [hvn, hn, h.fragAddr, fragAddr_amb h₂]
    · rw [hvn, hn, h.fragAddr, hadj.fragAddr]

/-! ### Byte lists -/

/-- Real bytes against the view's, one by one. -/
inductive BytesRel (K : KG) (M : Mem) : List AByte → List AByte → Prop
  | nil : BytesRel K M [] []
  | cons {o ov bs bsv} : ByteRel K M o ov → BytesRel K M bs bsv → BytesRel K M (o :: bs) (ov :: bsv)

theorem BytesRel.mono {M' : Mem} (hk : MemKeep M M') {bs bsv : List AByte} (h : BytesRel K M bs bsv) :
    BytesRel K M' bs bsv := by
  induction h with
  | nil => exact .nil
  | cons ho _ ih => exact .cons (ho.mono hk) ih

theorem MRel.intBytes (h : MRel K M V) {bs bsv : List AByte} (hb : BytesRel K M bs bsv) :
    V.intBytes bsv = M.intBytes bs := by
  induction hb with
  | nil => rfl
  | cons ho _ ih =>
    simp only [Mem.intBytes, List.mapM_cons] at ih ⊢
    rw [h.intByte ho, ih]

theorem MRel.intABytes (h : MRel K M V) {bs bsv : List AByte} (hb : BytesRel K M bs bsv) :
    bsv.map V.intAByte = bs.map M.intAByte := by
  induction hb with
  | nil => rfl
  | cons ho _ ih => simp only [List.map_cons, Mem.intAByte, h.intByte ho, ih]

/-- The bytes `[off, off + n)` of related blocks, related. -/
theorem BlkRel.getBytes {blk : Block} {cs : Nat → AByte} (hc : ∀ j, ByteRelAt K M blk cs j)
    (off n : Nat) (hr : ∀ i, i < n → Readable blk (off + i)) :
    BytesRel K M (Mem.getBytes blk off n) (Mem.getBytes { blk with contents := cs } off n) := by
  simp only [Mem.getBytes]
  have hr' : ∀ i ∈ List.range n, Readable blk (off + i) := fun i hi => hr i (List.mem_range.mp hi)
  generalize List.range n = l at hr'
  induction l with
  | nil => exact .nil
  | cons j l ih =>
    exact .cons ((hc _).rel (hr' j (List.mem_cons_self ..))) (ih fun i hi => hr' i (List.mem_cons_of_mem _ hi))

/-- **A resolved access reads readable bytes**: alive, an object, in range. -/
theorem _root_.VerifiedCC.C.Mem.Resolve.readable {m : Mem} {p : Ptr} {n al b off : Nat} {blk : Block} (hr : m.Resolve p n al b off)
    (hb : m.blocks b = some blk) : ∀ i, i < n → Readable blk (off + i) := by
  intro i hi
  cases hr with
  | blk hb' ha ho hn _ => rw [hb] at hb'; cases hb'; exact ⟨ha, ho, by omega⟩
  | amb hb' ha ho hn _ => rw [hb] at hb'; cases hb'; exact ⟨ha, ho, by omega⟩

/-! ### What a reveal or an exposure keeps -/

theorem memKeep_reveal {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) : MemKeep m m' := by
  cases h with
  | known => exact MemKeep.refl _
  | fresh hb _ hadr => exact MemKeep.update hb rfl (fun h => absurd hadr h) id (fun a o => ⟨a, o⟩)

theorem Reveal.blocks_some {m m' : Mem} {b : BlockId} {a : Nat} (h : Reveal m b m' a) :
    ∃ blk, m'.blocks b = some blk ∧ blk.addr = some a := by
  cases h with
  | @known blk _ hb _ hadr => exact ⟨blk, hb, hadr⟩
  | @fresh blk _ hb _ _ _ => exact ⟨{ blk with addr := some a }, by simp [Mem.update], rfl⟩

theorem memKeep_expose {m m' : Mem} {b : BlockId} {a : Nat} (h : Expose m b m' a) : MemKeep m m' := by
  cases h with
  | mk hr hb => exact (memKeep_reveal hr).trans (MemKeep.update hb rfl (fun _ => rfl) (fun _ => rfl) (fun a o => ⟨a, o⟩))

theorem memKeep_ptrToInt {m m' : Mem} {q : Ptr} {v : BitVec 64} (h : PtrToInt m q m' v) : MemKeep m m' := by
  cases h with
  | blk _ _ he => exact memKeep_expose he
  | addr => exact MemKeep.refl _
  | amb he => exact memKeep_expose he

theorem memKeep_revealPtr {m m' : Mem} {q : Ptr} (h : RevealPtr m q m') : MemKeep m m' := by
  cases h with
  | blk hr => exact memKeep_reveal hr
  | addr => exact MemKeep.refl _
  | amb hr => exact memKeep_reveal hr

theorem memKeep_revealDead {m m' : Mem} {q : Ptr} (h : RevealDead m q m') : MemKeep m m' := by
  cases h with
  | known => exact MemKeep.refl _
  | fresh hb _ hadr => exact MemKeep.update hb rfl (fun h => absurd hadr h) id (fun a o => ⟨a, o⟩)
  | none => exact MemKeep.refl _
  | other => exact MemKeep.refl _

/-- A reveal of a block revealed already changes nothing. -/
theorem reveal_revealed {m m' : Mem} {b : BlockId} {blk : Block} {a a' : Nat} (hb : m.blocks b = some blk)
    (ha : blk.addr = some a') (h : Reveal m b m' a) : m' = m := by
  cases h with
  | known => rfl
  | fresh hb' _ hadr => rw [hb] at hb'; cases hb'; simp [ha] at hadr

/-- An exposure of a block exposed already changes nothing. -/
theorem expose_exposed {m m' : Mem} {b : BlockId} {blk : Block} {a a' : Nat} (hb : m.blocks b = some blk)
    (ha : blk.addr = some a') (he : blk.exposed = true) (h : Expose m b m' a) : m' = m := by
  cases h with
  | mk hr hb₁ =>
    obtain rfl := reveal_revealed hb ha hr
    rw [hb] at hb₁; cases hb₁
    have : { blk with exposed := true } = blk := by cases blk; simp_all
    rw [this, update_self hb]

/-- The dead block's address, revealed already: no change. -/
theorem revealDead_revealed {m m' : Mem} {b off : Nat} {s : PtrSub} {blk : Block} {a' : Nat}
    (hb : m.blocks b = some blk) (ha : blk.addr = some a') (h : RevealDead m (.blk b off s) m') : m' = m := by
  cases h with
  | known => rfl
  | fresh hb' _ hadr => rw [hb] at hb'; cases hb'; simp [ha] at hadr
  | none hb' => simp [hb] at hb'
  | other ho => exact absurd rfl (ho b off s)

/-- **An ambiguity with its upper candidate dead, read as integer
bytes**: in `M` its lower candidate's end, exposed and revealed already;
in the view its dead upper candidate, revealed already. Neither changes
memory. -/
theorem MRel.dead_up (h : MRel K M V) {b₁ b₂ : BlockId} {s : PtrSub} (hadj : Adj M b₁ b₂)
    (hd : M.aliveB b₂ = false) :
    ¬ V.LivePtr (.blk b₂ 0 s) ∧ RevealDead V (.blk b₂ 0 s) V ∧
      (∀ M' v, PtrToInt M (.blk b₁ (M.blockSize b₁) .whole) M' v → M' = M) ∧
      (∀ M', RevealPtr M (.blk b₁ (M.blockSize b₁) .whole) M' → M' = M) ∧
      (∀ M', RevealDead M (.blk b₁ (M.blockSize b₁) .whole) M' → M' = M) := by
  obtain ⟨-, blk₁, blk₂, a₁, h₁, h₂, ha₁, he₁, ha₂, -⟩ := hadj
  obtain ⟨cs, hv₂, -⟩ := h.blocks_some h₂
  have hd' : blk₂.alive = false := by simpa [Mem.aliveB, h₂] using hd
  refine ⟨?_, .known hv₂ hd' ha₂, ?_, ?_, ?_⟩
  · rintro ⟨blk, hb, ha⟩
    rw [hv₂] at hb; cases hb; simp [hd'] at ha
  · intro M' v hr
    cases hr with
    | blk _ _ he => exact expose_exposed h₁ ha₁ he₁ he
  · intro M' hr
    cases hr with
    | blk hr => exact reveal_revealed h₁ ha₁ hr
  · intro M' hr
    exact revealDead_revealed h₁ ha₁ hr

theorem isAlive_of_aliveB {m : Mem} {b : BlockId} (h : m.aliveB b = true) : m.isAlive b := by
  simp only [Mem.aliveB] at h
  split at h
  · exact ⟨_, ‹_›, h⟩
  · cases h

/-- Related memories have the same placements (`AmbOps.lean`). -/
def PlIff (K : KG) : Prop := ∀ M V, MRel K M V → ∀ pl, Placement M pl ↔ Placement V pl

/-- **Fragments read as integer bytes are exposed alike** in `M` and its
view (`ExposeFrags`). -/
theorem MRel.exposeFrags (hpl : PlIff K) {bs : List AByte} {M' : Mem} (he : ExposeFrags M bs M') :
    ∀ {V bsv}, MRel K M V → BytesRel K M bs bsv → ∃ V', ExposeFrags V bsv V' ∧ MRel K M' V' ∧ MemKeep M M' := by
  induction he with
  | nil => intro V bsv h hb; cases hb; exact ⟨V, .nil, h, MemKeep.refl _⟩
  | @fragLive m m₁ m₂ p i bs v hl hpi _ ih =>
    intro V bsv h hb
    cases hb with
    | @cons _ ov _ bsv' ho hb' =>
    rcases ho with ⟨-, hnf⟩ | ⟨p', pv, k, he₁, rfl, hp⟩
    · exact absurd rfl (hnf p i)
    cases he₁
    have hk₁ := memKeep_ptrToInt hpi
    rcases h.norm_cases hp with hn | ⟨b₁, b₂, j, s, rfl, hadj, -, hvn, -, ⟨ha₂, -, hn⟩ | ⟨hd, hn⟩⟩
    · rw [hn] at hl hpi
      obtain ⟨V₁, hpi', h₁⟩ := h.ptrToInt (hpl _ _ h) hpi
      obtain ⟨V₂, he', h₂, hk₂⟩ := ih h₁ (hb'.mono hk₁)
      exact ⟨V₂, .fragLive ((h.livePtr _).mpr hl) hpi' he', h₂, hk₁.trans hk₂⟩
    · rw [hn] at hpi
      cases hpi with
      | @amb _ _ _ _ _ a hx =>
        obtain ⟨V₁, hx', h₁⟩ := h.expose (hpl _ _ h) hx
        obtain ⟨V₂, he', h₂, hk₂⟩ := ih h₁ (hb'.mono hk₁)
        obtain ⟨blk₂, hb₂, -⟩ := isAlive_of_aliveB ha₂
        obtain ⟨cs, hv₂, -⟩ := h.blocks_some hb₂
        have hpv : PtrToInt V (.blk b₂ 0 s) V₁ (BitVec.ofNat 64 a) := by
          simpa using PtrToInt.blk (s := s) hv₂ (Nat.zero_le _) hx'
        exact ⟨V₂, .fragLive (by rw [hvn]; exact (h.isAlive b₂).mpr (isAlive_of_aliveB ha₂)) (by rw [hvn]; exact hpv) he', h₂, hk₁.trans hk₂⟩
    · rw [hn] at hpi
      obtain ⟨hnl, hrd, hpz, -, -⟩ := h.dead_up (s := s) hadj hd
      obtain rfl := hpz _ _ hpi
      obtain ⟨V₂, he', h₂, hk₂⟩ := ih h hb'
      exact ⟨V₂, .fragDead (by rw [hvn]; exact hnl) (by rw [hvn]; exact hrd) he', h₂, hk₂⟩
  | @fragDead m m₁ m₂ p i bs hl hrd _ ih =>
    intro V bsv h hb
    cases hb with
    | @cons _ ov _ bsv' ho hb' =>
    rcases ho with ⟨-, hnf⟩ | ⟨p', pv, k, he₁, rfl, hp⟩
    · exact absurd rfl (hnf p i)
    cases he₁
    have hk₁ := memKeep_revealDead hrd
    rcases h.norm_cases hp with hn | ⟨b₁, b₂, j, s, rfl, hadj, -, hvn, -, ⟨ha₂, -, hn⟩ | ⟨hd, hn⟩⟩
    · rw [hn] at hl hrd
      obtain ⟨V₁, hrd', h₁⟩ := h.revealDead (hpl _ _ h) hrd
      obtain ⟨V₂, he', h₂, hk₂⟩ := ih h₁ (hb'.mono hk₁)
      exact ⟨V₂, .fragDead (fun h' => hl ((h.livePtr _).mp h')) hrd' he', h₂, hk₁.trans hk₂⟩
    · rw [hn] at hl
      exact absurd (isAlive_of_aliveB ha₂) hl
    · rw [hn] at hrd
      obtain ⟨hnl, hrd', -, -, hdz⟩ := h.dead_up (s := s) hadj hd
      obtain rfl := hdz _ hrd
      obtain ⟨V₂, he', h₂, hk₂⟩ := ih h hb'
      exact ⟨V₂, .fragDead (by rw [hvn]; exact hnl) (by rw [hvn]; exact hrd') he', h₂, hk₂⟩
  | @other m m' o bs hnf _ ih =>
    intro V bsv h hb
    cases hb with
    | @cons _ ov _ bsv' ho hb' =>
    rcases ho with ⟨rfl, -⟩ | ⟨p', pv, k, he₁, -, -⟩
    · obtain ⟨V₂, he', h₂, hk₂⟩ := ih h hb'
      exact ⟨V₂, .other hnf he', h₂, hk₂⟩
    · exact absurd he₁ (hnf p' k)

/-- **Fragments read as a pointer's bytes are revealed alike** in `M` and
its view (`RevealFrags`). -/
theorem MRel.revealFrags (hpl : PlIff K) {bs : List AByte} {M' : Mem} (he : RevealFrags M bs M') :
    ∀ {V bsv}, MRel K M V → BytesRel K M bs bsv → ∃ V', RevealFrags V bsv V' ∧ MRel K M' V' ∧ MemKeep M M' := by
  induction he with
  | nil => intro V bsv h hb; cases hb; exact ⟨V, .nil, h, MemKeep.refl _⟩
  | @fragLive m m₁ m₂ p i bs hl hpi _ ih =>
    intro V bsv h hb
    cases hb with
    | @cons _ ov _ bsv' ho hb' =>
    rcases ho with ⟨-, hnf⟩ | ⟨p', pv, k, he₁, rfl, hp⟩
    · exact absurd rfl (hnf p i)
    cases he₁
    have hk₁ := memKeep_revealPtr hpi
    rcases h.norm_cases hp with hn | ⟨b₁, b₂, j, s, rfl, hadj, -, hvn, -, ⟨ha₂, -, hn⟩ | ⟨hd, hn⟩⟩
    · rw [hn] at hl hpi
      obtain ⟨V₁, hpi', h₁⟩ := h.revealPtr (hpl _ _ h) hpi
      obtain ⟨V₂, he', h₂, hk₂⟩ := ih h₁ (hb'.mono hk₁)
      exact ⟨V₂, .fragLive ((h.livePtr _).mpr hl) hpi' he', h₂, hk₁.trans hk₂⟩
    · rw [hn] at hpi
      cases hpi with
      | amb hx =>
        obtain ⟨V₁, hx', h₁⟩ := h.reveal (hpl _ _ h) hx
        obtain ⟨V₂, he', h₂, hk₂⟩ := ih h₁ (hb'.mono hk₁)
        exact ⟨V₂, .fragLive (by rw [hvn]; exact (h.isAlive b₂).mpr (isAlive_of_aliveB ha₂)) (by rw [hvn]; exact .blk hx') he', h₂, hk₁.trans hk₂⟩
    · rw [hn] at hpi
      obtain ⟨hnl, hrd, -, hpz, -⟩ := h.dead_up (s := s) hadj hd
      obtain rfl := hpz _ hpi
      obtain ⟨V₂, he', h₂, hk₂⟩ := ih h hb'
      exact ⟨V₂, .fragDead (by rw [hvn]; exact hnl) (by rw [hvn]; exact hrd) he', h₂, hk₂⟩
  | @fragDead m m₁ m₂ p i bs hl hrd _ ih =>
    intro V bsv h hb
    cases hb with
    | @cons _ ov _ bsv' ho hb' =>
    rcases ho with ⟨-, hnf⟩ | ⟨p', pv, k, he₁, rfl, hp⟩
    · exact absurd rfl (hnf p i)
    cases he₁
    have hk₁ := memKeep_revealDead hrd
    rcases h.norm_cases hp with hn | ⟨b₁, b₂, j, s, rfl, hadj, -, hvn, -, ⟨ha₂, -, hn⟩ | ⟨hd, hn⟩⟩
    · rw [hn] at hl hrd
      obtain ⟨V₁, hrd', h₁⟩ := h.revealDead (hpl _ _ h) hrd
      obtain ⟨V₂, he', h₂, hk₂⟩ := ih h₁ (hb'.mono hk₁)
      exact ⟨V₂, .fragDead (fun h' => hl ((h.livePtr _).mp h')) hrd' he', h₂, hk₁.trans hk₂⟩
    · rw [hn] at hl
      exact absurd (isAlive_of_aliveB ha₂) hl
    · rw [hn] at hrd
      obtain ⟨hnl, hrd', -, -, hdz⟩ := h.dead_up (s := s) hadj hd
      obtain rfl := hdz _ hrd
      obtain ⟨V₂, he', h₂, hk₂⟩ := ih h hb'
      exact ⟨V₂, .fragDead (by rw [hvn]; exact hnl) (by rw [hvn]; exact hrd') he', h₂, hk₂⟩
  | @other m m' o bs hnf _ ih =>
    intro V bsv h hb
    cases hb with
    | @cons _ ov _ bsv' ho hb' =>
    rcases ho with ⟨rfl, -⟩ | ⟨p', pv, k, he₁, -, -⟩
    · obtain ⟨V₂, he', h₂, hk₂⟩ := ih h hb'
      exact ⟨V₂, .other hnf he', h₂, hk₂⟩
    · exact absurd he₁ (hnf p' k)

/-! ### Values and decoding -/

/-- A value that is no pointer and holds no pointer's fragment. -/
def NoFragVal (v : Val) : Prop := (∀ p, v ≠ .ptr p) ∧ (∀ bs, v = .mixed bs → ∀ o ∈ bs, ∀ p k, o ≠ .frag p k) ∧
  ∀ bs, v = .agg bs → ∀ o ∈ bs, ∀ p k, o ≠ .frag p k

/-- A real value against the view's: the same, holding no pointer, or
related pointers. -/
def AVRel (K : KG) (M : Mem) (v vv : Val) : Prop :=
  (v = vv ∧ NoFragVal v) ∨ ∃ p pv, v = .ptr p ∧ vv = .ptr pv ∧ PRel K M p pv

theorem AVRel.mono {M' : Mem} (hk : MemKeep M M') {v vv : Val} (h : AVRel K M v vv) : AVRel K M' v vv := by
  rcases h with h | ⟨p, pv, h₁, h₂, hp⟩
  · exact .inl h
  · exact .inr ⟨p, pv, h₁, h₂, hp.mono hk⟩

theorem NoFragVal.of_ne {v : Val} (hp : ∀ p, v ≠ .ptr p) (hm : ∀ bs, v ≠ .mixed bs) (hg : ∀ bs, v ≠ .agg bs) :
    NoFragVal v :=
  ⟨hp, fun bs e => absurd e (hm bs), fun bs e => absurd e (hg bs)⟩

theorem noFragVal_intABytes (m : Mem) (bs : List AByte) : ∀ o ∈ bs.map m.intAByte, ∀ p k, o ≠ .frag p k := by
  intro o ho p k he
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp ho
  simp only [Mem.intAByte] at he
  split at he <;> cases he

theorem NoFragVal.intABytes (m : Mem) (bs : List AByte) : NoFragVal (.mixed (bs.map m.intAByte)) := by
  unfold NoFragVal
  refine ⟨?_, ?_, ?_⟩
  · intro p e; cases e
  · intro bs' e; cases e; exact noFragVal_intABytes _ _
  · intro bs' e; cases e

theorem memKeep_bumpAmb (M : Mem) : MemKeep M M.bumpAmb :=
  ⟨rfl, Nat.le_succ _, fun x blk hb => ⟨blk, hb, rfl, fun _ => rfl, id, fun a o => ⟨a, o⟩⟩⟩

/-- **Issuing an identifier**, with the ghost recording its candidates
`pr`. -/
theorem MRel.bumpAmb (h : MRel K M V) (pr : BlockId × BlockId) :
    MRel (K.issue M.ambNext pr) M.bumpAmb V.bumpAmb := by
  have h' := h.kext (K.issue_ext pr)
  have hk := memKeep_bumpAmb M
  obtain ⟨hh, hcb⟩ := h'.offKeep hk rfl rfl (Nat.le_refl _)
  refine ⟨fun x => ?_, fun j hj => h'.choiceK j hj, fun j hj => h'.choice j hj, h'.cons,
    fun j hj => h'.fresh j (by simp [Mem.bumpAmb] at hj; omega), ?_, fun y hy => h'.bounded y hy,
    fun j k hj => h'.repOff j k hj, fun i j hi hj e => ?_, fun k hk' j hjk => h'.repFresh k (by simp [Mem.bumpAmb] at hk'; omega) j hjk,
    hh, hcb⟩
  · rcases h'.blocks x with hn | ⟨b, bv, h₁, h₂, hr⟩
    · exact .inl hn
    · exact .inr ⟨b, bv, h₁, h₂, hr.mono hk⟩
  · have e₁ := h.rest
    simp only [Mem.bumpAmb, h.ambNext]
    rw [← e₁]
  · simp only [Mem.bumpAmb] at hi hj e
    by_cases ei : i = M.ambNext
    · by_cases ej : j = M.ambNext
      · rw [ei, ej]
      · exact absurd (ei ▸ e) (h.repFresh _ (Nat.le_refl _) j ej ∘ Eq.symm)
    · by_cases ej : j = M.ambNext
      · exact absurd (ej ▸ e) (h.repFresh _ (Nat.le_refl _) i ei)
      · exact h'.classPair i j (by omega) (by omega) e

theorem MRel.cand (h : MRel K M V) {v : Nat} {b : BlockId} {blkv : Block} {a : Nat}
    (hc : Cand V v b blkv a) : ∃ blk, Cand M v b blk a ∧ blk.size = blkv.size := by
  obtain ⟨hb, h₁⟩ := hc
  obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
  exact ⟨blk, ⟨hb', h₁⟩, rfl⟩

theorem MRel.cand' (h : MRel K M V) {v : Nat} {b : BlockId} {blk : Block} {a : Nat}
    (hc : Cand M v b blk a) : ∃ cs, Cand V v b { blk with contents := cs } a := by
  obtain ⟨hb, h₁⟩ := hc
  obtain ⟨cs, hv, -⟩ := h.blocks_some hb
  exact ⟨cs, hv, h₁⟩

/-- **An integer converts to the same pointer** in `M` and its view. -/
theorem MRel.intToPtr (h : MRel K M V) {x : BitVec 64} {p : Ptr} (hi : IntToPtr M x p) : IntToPtr V x p := by
  cases hi with
  | none hn =>
    exact .none fun b blk a hc => by obtain ⟨blk', hc', -⟩ := h.cand hc; exact hn b blk' a hc'
  | one hc hu =>
    obtain ⟨cs, hc'⟩ := h.cand' hc
    exact .one hc' fun b' blk' a' hc₂ => by obtain ⟨blk₀, hc₀, -⟩ := h.cand hc₂; exact hu b' blk₀ a' hc₀
  | two hne hc₁ hc₂ he₁ he₂ =>
    obtain ⟨cs₁, hc₁'⟩ := h.cand' hc₁
    obtain ⟨cs₂, hc₂'⟩ := h.cand' hc₂
    rw [← h.ambNext]
    exact .two hne hc₁' hc₂' he₁ he₂

theorem MRel.funCand (h : MRel K M V) {v : Nat} {b : BlockId} : FunCand V v b ↔ FunCand M v b := by
  constructor
  · rintro ⟨blkv, hb, h₁⟩
    obtain ⟨blk, cs, hb', rfl, -⟩ := h.blocks_some' hb
    exact ⟨blk, hb', h₁⟩
  · rintro ⟨blk, hb, h₁⟩
    obtain ⟨cs, hv, -⟩ := h.blocks_some hb
    exact ⟨_, hv, h₁⟩

theorem MRel.intToFunPtr (h : MRel K M V) {x : BitVec 64} {p : Ptr} (hi : IntToFunPtr M x p) :
    IntToFunPtr V x p := by
  cases hi with
  | none hn => exact .none fun b hc => hn b (h.funCand.mp hc)
  | one hc hu => exact .one (h.funCand.mpr hc) fun b' hc' => hu b' (h.funCand.mp hc')

/-- A conversion's pointer is of no class of `K`. -/
theorem MRel.notK_intToPtr (h : MRel K M V) {x : BitVec 64} {p : Ptr} (hi : IntToPtr M x p) :
    NotK K M.bumpAmb p := by
  intro b₁ b₂ i s hp hk
  cases hi with
  | none => cases hp
  | one => cases hp
  | two => cases hp; exact h.fresh _ (Nat.le_refl _) hk

/-- The candidates of an ambiguity (anything for another pointer). -/
def ambPair : Ptr → BlockId × BlockId
  | .amb b₁ b₂ _ _ => (b₁, b₂)
  | _ => (0, 0)

/-- A conversion's pointer, with the ghost recording its candidates: the
lower one exposed (`Cand`), and of some bytes, as no live block is empty. -/
theorem pairOK_intToPtr {K : KG} {M : Mem} {x : BitVec 64} {p : Ptr} (hz : NoEmptyLive M) (hi : IntToPtr M x p) :
    PairOK (K.issue M.ambNext (ambPair p)) M.bumpAmb p := by
  intro b₁ b₂ i s hp
  cases hi with
  | none => cases hp
  | one => cases hp
  | two hne hc₁ hc₂ he₁ he₂ =>
    cases hp
    obtain ⟨hb₁, hl₁, -, hx₁, ha₁, -⟩ := hc₁
    obtain ⟨hb₂, -, -, -, ha₂, -⟩ := hc₂
    refine ⟨by simp [Mem.bumpAmb], by simp [KG.issue, ambPair], hne, _, _, _, hb₁, hb₂, ha₁, ?_, hx₁,
      hz _ _ hb₁ hl₁⟩
    rw [ha₂, ← he₂, he₁]

theorem decode_ex {c : Chunk} {bsv : List AByte} {M' : Mem} {v : Val}
    (h : ∃ V' v', Decode V c bsv V' v' ∧ MRel K M' V' ∧ AVRel K M' v v' ∧ MemKeep M M') :
    ∃ K' V' v', K.Ext M K' ∧ Decode V c bsv V' v' ∧ MRel K' M' V' ∧ AVRel K' M' v v' ∧ MemKeep M M' := by
  obtain ⟨V', v', h₁, h₂, h₃, h₄⟩ := h
  exact ⟨K, V', v', .refl M K, h₁, h₂, h₃, h₄⟩

/-- **Related bytes decode alike** in `M` and its view, read as a pointer
from groups read alike (`WholeRel`). -/
theorem MRel.decode (hpl : PlIff K) (h : MRel K M V) (hz : NoEmptyLive M) {c : Chunk} {bs bsv : List AByte} {M' : Mem} {v : Val}
    (hb : BytesRel K M bs bsv) (hw : c = .ptr ∨ c = .fnPtr → WholeRel K M bs bsv) (hd : Decode M c bs M' v) :
    ∃ K' V' v', K.Ext M K' ∧ Decode V c bsv V' v' ∧ MRel K' M' V' ∧ AVRel K' M' v v' ∧ MemKeep M M' := by
  cases hd with
  | ptrWhole hwp =>
    rcases hw (.inl rfl) with ⟨hn, -⟩ | ⟨p, pv, h₁, h₂, hp⟩
    · rw [hn] at hwp; cases hwp
    · rw [hwp] at h₁; cases h₁
      exact decode_ex ⟨V, _, .ptrWhole h₂, h, .inr ⟨_, pv, rfl, rfl, hp⟩, MemKeep.refl _⟩
  | @ptrInts _ m₂ _ p hwp hr hi hp =>
    rcases hw (.inl rfl) with ⟨-, hn⟩ | ⟨p, pv, h₁, -, -⟩
    · obtain ⟨V₂, hr', h₂, hk⟩ := h.revealFrags hpl hr hb
      have hn₂ : M.ambNext ≤ m₂.ambNext := hk.ambNext
      refine ⟨K.issue m₂.ambNext (ambPair p), V₂.bumpAmb, _, (K.issue_ext _).anti hn₂,
        .ptrInts hn hr' (by rw [h₂.intBytes (hb.mono hk)]; exact hi) (h₂.intToPtr hp),
        h₂.bumpAmb _, .inr ⟨_, _, rfl, rfl, .inl ⟨rfl, h₂.notK_intToPtr hp, pairOK_intToPtr (hz.back (lb_revealFrags hr)) hp⟩⟩,
        hk.trans (memKeep_bumpAmb _)⟩
    · rw [hwp] at h₁; cases h₁
  | int he hi =>
    obtain ⟨V₂, he', h₂, hk⟩ := h.exposeFrags hpl he hb
    exact decode_ex ⟨V₂, _, .int he' (by rw [h₂.intBytes (hb.mono hk)]; exact hi), h₂,
      .inl ⟨rfl, .of_ne (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)⟩, hk⟩
  | bool he hi hv =>
    obtain ⟨V₂, he', h₂, hk⟩ := h.exposeFrags hpl he hb
    exact decode_ex ⟨V₂, _, .bool he' (by rw [h₂.intBytes (hb.mono hk)]; exact hi) hv, h₂,
      .inl ⟨rfl, .of_ne (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)⟩, hk⟩
  | @flt f _ _ _ he hi =>
    obtain ⟨V₂, he', h₂, hk⟩ := h.exposeFrags hpl he hb
    exact decode_ex ⟨V₂, _, .flt he' (by rw [h₂.intBytes (hb.mono hk)]; exact hi), h₂,
      .inl ⟨rfl, .of_ne (fun _ e => by cases f <;> simp [fltOfBytes] at e) (fun _ e => by cases f <;> simp [fltOfBytes] at e)
        (fun _ e => by cases f <;> simp [fltOfBytes] at e)⟩, hk⟩
  | @cplx f _ _ _ he hi =>
    obtain ⟨V₂, he', h₂, hk⟩ := h.exposeFrags hpl he hb
    exact decode_ex ⟨V₂, _, .cplx he' (by rw [h₂.intBytes (hb.mono hk)]; exact hi), h₂,
      .inl ⟨rfl, .of_ne (fun _ e => by cases f <;> simp [cplxOfBytes] at e) (fun _ e => by cases f <;> simp [cplxOfBytes] at e)
        (fun _ e => by cases f <;> simp [cplxOfBytes] at e)⟩, hk⟩
  | @indet _ _ m₂ hc₁ hc₂ he hi =>
    obtain ⟨V₂, he', h₂, hk⟩ := h.exposeFrags hpl he hb
    refine decode_ex ⟨V₂, _, .indet hc₁ hc₂ he' (by rw [h₂.intBytes (hb.mono hk)]; exact hi), h₂, .inl ⟨?_, ?_⟩, hk⟩
    · rw [h₂.intABytes (hb.mono hk)]
    · split
      · exact .of_ne (fun _ e => by cases e) (fun _ e => by cases e) (fun _ e => by cases e)
      · exact .intABytes _ _
  | @ptrIndet _ m₂ hwp hr hi =>
    rcases hw (.inl rfl) with ⟨-, hn⟩ | ⟨p, pv, h₁, -, -⟩
    · obtain ⟨V₂, hr', h₂, hk⟩ := h.revealFrags hpl hr hb
      refine decode_ex ⟨V₂, _, .ptrIndet hn hr' (by rw [h₂.intBytes (hb.mono hk)]; exact hi), h₂, .inl ⟨?_, ?_⟩, hk⟩
      · rw [h₂.intABytes (hb.mono hk)]
      · exact .intABytes _ _
    · rw [hwp] at h₁; cases h₁
  | fnWhole hwp =>
    rcases hw (.inr rfl) with ⟨hn, -⟩ | ⟨p, pv, h₁, h₂, hp⟩
    · rw [hn] at hwp; cases hwp
    · rw [hwp] at h₁; cases h₁
      exact decode_ex ⟨V, _, .fnWhole h₂, h, .inr ⟨_, pv, rfl, rfl, hp⟩, MemKeep.refl _⟩
  | fnInts hwp hr hi hp =>
    rcases hw (.inr rfl) with ⟨-, hn⟩ | ⟨p, pv, h₁, -, -⟩
    · obtain ⟨V₂, hr', h₂, hk⟩ := h.revealFrags hpl hr hb
      refine decode_ex ⟨V₂, _, .fnInts hn hr' (by rw [h₂.intBytes (hb.mono hk)]; exact hi) (h₂.intToFunPtr hp), h₂,
        .inr ⟨_, _, rfl, rfl, .inl ⟨rfl, ?_, ?_⟩⟩, hk⟩
      · intro b₁ b₂ i s he; cases hp <;> cases he
      · intro b₁ b₂ i s he; cases hp <;> cases he
    · rw [hwp] at h₁; cases h₁
  | @fnIndet _ m₂ hwp hr hi =>
    rcases hw (.inr rfl) with ⟨-, hn⟩ | ⟨p, pv, h₁, -, -⟩
    · obtain ⟨V₂, hr', h₂, hk⟩ := h.revealFrags hpl hr hb
      refine decode_ex ⟨V₂, _, .fnIndet hn hr' (by rw [h₂.intBytes (hb.mono hk)]; exact hi), h₂, .inl ⟨?_, ?_⟩, hk⟩
      · rw [h₂.intABytes (hb.mono hk)]
      · exact .intABytes _ _
    · rw [hwp] at h₁; cases h₁

/-- **A load reads readable bytes.** -/
theorem _root_.VerifiedCC.C.Mem.Load.readable {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    {blk : Block} (h : Load m c al p b off m' v) (hb : m.blocks b = some blk) :
    ∀ i, i < c.size → Readable blk (off + i) := by
  cases h with
  | mk hr _ _ => exact hr.readable hb

/-- **A scalar read reads readable bytes.** -/
theorem _root_.VerifiedCC.C.Mem.LoadV.readable {m m' : Mem} {c : Chunk} {al : Nat} {p : Ptr} {b off : Nat} {v : Val}
    {blk : Block} (h : LoadV m c al p b off m' v) (hb : m.blocks b = some blk) :
    ∀ i, i < c.size → Readable blk (off + i) := by
  obtain ⟨_, _, hl⟩ := h.toLoad
  exact hl.readable hb

/-- **A load through related pointers, made alike in the view**, of a
positive width: the memories after it related, the values related. -/
theorem MRel.load (hpl : PlIff K) (h : MRel K M V) (hz : NoEmptyLive M) {p pv : Ptr} (hp : PRel K M p pv) {c : Chunk} {al : Nat}
    {b off : Nat} {M' : Mem} {v : Val} (hc : 0 < c.size) (hl : Load M c al p b off M' v) :
    ∃ K' V' v', K.Ext M K' ∧ Load V c al pv b off V' v' ∧ MRel K' M' V' ∧ AVRel K' M' v v' ∧ MemKeep M M' := by
  cases hl with
  | mk hr hb hd =>
    have hr' := h.resolve (hpl _ _ h) hp hc hr
    obtain ⟨cs, hv, hcs, hw⟩ := h.blocks_some hb
    have hk₁ := memKeep_commit M p true
    have hrd := hr.readable hb
    obtain ⟨K', V', v', he, hd', h', hvr, hk⟩ := (h.commit hp).decode hpl (hz.commit p true)
      ((BlkRel.getBytes hcs off c.size hrd).mono hk₁)
      (fun hcp => by rcases hcp with rfl | rfl <;> exact (hw off hrd).mono hk₁) hd
    exact ⟨K', V', v', he.anti hk₁.ambNext, .mk hr' hv hd', h', hvr, hk₁.trans hk⟩

/-! ### Stores -/

theorem range8 : List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] := rfl

theorem wholePtr_some {bs : List AByte} {q : Ptr} (h : wholePtr bs = some q) :
    bs = (List.range 8).map (fun i => .frag q i) := by
  unfold wholePtr at h
  split at h
  · split at h
    · cases h; assumption
    · cases h
  · cases h

theorem wholePtr_frags (q : Ptr) : wholePtr ((List.range 8).map (fun i => (.frag q i : AByte))) = some q := by
  simp [wholePtr, range8]

theorem wholePtr_getBytes {B : Block} {o : Nat} {q : Ptr} (h : wholePtr (getBytes B o 8) = some q) {k : Nat}
    (hk : k < 8) : B.contents (o + k) = .frag q k := by
  have e := congrArg (fun l => l[k]?) (wholePtr_some h)
  simpa [getBytes, List.getElem?_map, List.getElem?_range hk] using e

/-- **A block related to the view's** from its bytes related and its
readable windows read alike. -/
theorem BlkRel.of_rel {blk : Block} {cs : Nat → AByte} (hc : ∀ j, ByteRel K M (blk.contents j) (cs j))
    (hw : ∀ off, ReadableW blk off → WholeRel K M (Mem.getBytes blk off 8) (Mem.getBytes { blk with contents := cs } off 8)) :
    BlkRel K M blk { blk with contents := cs } :=
  ⟨cs, rfl, fun j => .inl (hc j), hw⟩

/-- **A block related to itself**: its readable bytes each related to
themselves. -/
theorem BlkRel.refl_of {blk : Block} (hc : ∀ j, Readable blk j → ByteRel K M (blk.contents j) (blk.contents j)) :
    BlkRel K M blk blk := by
  refine ⟨blk.contents, rfl, fun j => ?_, fun off ho => ?_⟩
  · by_cases hr : Readable blk j
    · exact .inl (hc j hr)
    · exact .inr ⟨hr, rfl⟩
  · show WholeRel K M (Mem.getBytes blk off 8) (Mem.getBytes blk off 8)
    cases e : wholePtr (Mem.getBytes blk off 8) with
    | none => exact .inl ⟨e, e⟩
    | some q =>
      have e0 := wholePtr_getBytes e (k := 0) (by omega)
      rw [Nat.add_zero] at e0
      have hr0 : Readable blk off := by simpa using ho 0 (by omega)
      rcases hc off hr0 with ⟨-, hn⟩ | ⟨p, pv, k, e₁, e₂, hp⟩
      · exact absurd e0 (hn q 0)
      · rw [e0] at e₁ e₂
        cases e₁; cases e₂
        exact .inr ⟨_, _, e, e, hp⟩

theorem getBytes_setBytes_out {B : Block} {off o n : Nat} {bs : List AByte} (hd : o + n ≤ off ∨ off + bs.length ≤ o ∨ bs.length = 0) :
    getBytes (setBytes B off bs) o n = getBytes B o n := by
  simp only [getBytes, setBytes]
  apply List.map_congr_left
  intro i hi
  have := List.mem_range.mp hi
  rw [ite_eq_right (by omega)]

theorem getBytes_setBytes_self {B : Block} {off : Nat} {bs : List AByte} :
    getBytes (setBytes B off bs) off bs.length = bs := by
  simp only [getBytes, setBytes]
  apply List.ext_getElem (by simp)
  intro i h₁ h₂
  simp only [List.getElem_map, List.getElem_range]
  rw [ite_eq_left (by simp at h₁; omega)]
  simp [List.getElem?_eq_getElem h₂]

theorem setBytes_contents_in {B : Block} {off j : Nat} {bs : List AByte} (h₁ : off ≤ j) (h₂ : j < off + bs.length) :
    (setBytes B off bs).contents j = bs[j - off]'(by omega) := by
  simp only [setBytes]
  rw [ite_eq_left ⟨h₁, h₂⟩]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show j - off < bs.length by omega)]

/-- The bytes of a store, real against the view's: the same, none a
fragment; or the fragments of related pointers. -/
def StoreBytes (K : KG) (M : Mem) (bs bsv : List AByte) : Prop :=
  (bs = bsv ∧ ∀ o ∈ bs, ∀ p k, o ≠ .frag p k) ∨
    ∃ p pv, PRel K M p pv ∧ bs = (List.range 8).map (fun i => .frag p i) ∧
      bsv = (List.range 8).map (fun i => .frag pv i)

theorem StoreBytes.length {bs bsv : List AByte} (h : StoreBytes K M bs bsv) : bsv.length = bs.length := by
  rcases h with ⟨rfl, -⟩ | ⟨p, pv, -, rfl, rfl⟩ <;> simp

theorem StoreBytes.mono {M' : Mem} (hk : MemKeep M M') {bs bsv : List AByte} (h : StoreBytes K M bs bsv) :
    StoreBytes K M' bs bsv := by
  rcases h with h | ⟨p, pv, hp, h₁, h₂⟩
  · exact .inl h
  · exact .inr ⟨p, pv, hp.mono hk, h₁, h₂⟩

theorem StoreBytes.get {bs bsv : List AByte} (h : StoreBytes K M bs bsv) (i : Nat) (h₁ : i < bs.length) :
    ByteRel K M bs[i] (bsv[i]'(by rw [h.length]; exact h₁)) := by
  rcases h with ⟨rfl, hn⟩ | ⟨p, pv, hp, rfl, rfl⟩
  · exact .inl ⟨rfl, hn _ (List.getElem_mem _)⟩
  · exact .inr ⟨p, pv, i, by simp, by simp, hp⟩

/-- **A store keeps blocks related**: the stored bytes related. -/
theorem BlkRel.setBytes {blk : Block} {cs : Nat → AByte} (hcs : ∀ j, ByteRelAt K M blk cs j)
    (hw : ∀ o, ReadableW blk o → WholeRel K M (Mem.getBytes blk o 8) (Mem.getBytes { blk with contents := cs } o 8))
    {off : Nat} {bs bsv : List AByte} (hs : StoreBytes K M bs bsv) :
    BlkRel K M (Mem.setBytes blk off bs) (Mem.setBytes { blk with contents := cs } off bsv) := by
  have hl := hs.length
  refine ⟨(Mem.setBytes { blk with contents := cs } off bsv).contents, rfl, fun j => ?_, fun o ho => ?_⟩
  · unfold ByteRelAt
    by_cases hj : off ≤ j ∧ j < off + bs.length
    · rw [setBytes_contents_in hj.1 hj.2, setBytes_contents_in hj.1 (by rw [hl]; exact hj.2)]
      exact .inl (hs.get _ _)
    · simp only [Mem.setBytes]
      rw [ite_eq_right hj, ite_eq_right (by rw [hl]; exact hj)]
      exact hcs j
  · show WholeRel K M (Mem.getBytes (Mem.setBytes blk off bs) o 8) (Mem.getBytes (Mem.setBytes { blk with contents := cs } off bsv) o 8)
    by_cases hd : o + 8 ≤ off ∨ off + bs.length ≤ o ∨ bs.length = 0
    · rw [getBytes_setBytes_out hd, getBytes_setBytes_out (by rw [hl]; exact hd)]
      exact hw o ho
    · -- an overlapping group: the stored pointer's own, or none whole
      have hov : ∀ (B : Block) (cs' : List AByte) (q : Ptr), cs'.length = bs.length →
          (∀ i (h : i < cs'.length), ∀ p k, cs'[i] = .frag p k → k = i) →
          wholePtr (Mem.getBytes (Mem.setBytes B off cs') o 8) = some q → o = off := by
        intro B cs' q hlen hidx hq
        let j := max o off
        have hj₁ : off ≤ j := Nat.le_max_right _ _
        have hj₂ : j < off + cs'.length := by omega
        have hk : j - o < 8 := by omega
        have e := wholePtr_getBytes hq hk
        rw [show o + (j - o) = j by omega, setBytes_contents_in hj₁ hj₂] at e
        have := hidx _ _ _ _ e
        omega
      rcases hs with ⟨rfl, hn⟩ | ⟨p, pv, hp, rfl, rfl⟩
      · refine .inl ⟨?_, ?_⟩ <;>
        · cases e : wholePtr (Mem.getBytes (Mem.setBytes _ off bs) o 8) with
          | none => rfl
          | some q =>
            exfalso
            let j := max o off
            have hj₁ : off ≤ j := Nat.le_max_right _ _
            have hj₂ : j < off + bs.length := by omega
            have hk : j - o < 8 := by omega
            have e' := wholePtr_getBytes e hk
            rw [show o + (j - o) = j by omega, setBytes_contents_in hj₁ hj₂] at e'
            exact hn _ (List.getElem_mem _) q _ e'
      · have hidx : ∀ (r : Ptr) i (h : i < ((List.range 8).map (fun i => (.frag r i : AByte))).length), ∀ p k,
            ((List.range 8).map (fun i => (.frag r i : AByte)))[i] = .frag p k → k = i := by
          intro r i h p k e; simp at e; omega
        by_cases ho : o = off
        · subst ho
          have e₁ := getBytes_setBytes_self (B := blk) (off := o) (bs := (List.range 8).map (fun i => (.frag p i : AByte)))
          have e₂ := getBytes_setBytes_self (B := { blk with contents := cs }) (off := o)
            (bs := (List.range 8).map (fun i => (.frag pv i : AByte)))
          simp only [List.length_map, List.length_range] at e₁ e₂
          rw [e₁, e₂]
          exact .inr ⟨p, pv, wholePtr_frags p, wholePtr_frags pv, hp⟩
        · refine .inl ⟨?_, ?_⟩
          · cases e : wholePtr (Mem.getBytes (Mem.setBytes blk off _) o 8) with
            | none => rfl
            | some q => exact absurd (hov blk _ q rfl (hidx p) e) ho
          · cases e : wholePtr (Mem.getBytes (Mem.setBytes { blk with contents := cs } off _) o 8) with
            | none => rfl
            | some q => exact absurd (hov _ _ q (by simp) (hidx pv) e) ho

theorem encode_noFrag {c : Chunk} {v : Val} {bs : List AByte} (hv : NoFragVal v) (he : encode c v = some bs) :
    ∀ o ∈ bs, ∀ p k, o ≠ .frag p k := by
  obtain ⟨hp, hm, -⟩ := hv
  intro o ho p k e
  subst e
  unfold encode at he
  split at he <;> (try (cases he; simp at ho; done))
  · exact hp _ rfl
  · exact hp _ rfl
  · split at he
    · cases he; exact hm _ rfl _ ho p k rfl
    · cases he
  · cases he

/-- **Related values encode to related bytes.** -/
theorem AVRel.encode {c : Chunk} {v vv : Val} {bs : List AByte} (hv : AVRel K M v vv) (he : encode c v = some bs) :
    ∃ bsv, encode c vv = some bsv ∧ StoreBytes K M bs bsv := by
  rcases hv with ⟨rfl, hn⟩ | ⟨p, pv, rfl, rfl, hp⟩
  · exact ⟨bs, he, .inl ⟨rfl, encode_noFrag hn he⟩⟩
  · have hc : (c = .ptr ∨ c = .fnPtr) ∧ bs = (List.range 8).map (fun i => .frag p i) := by
      unfold Mem.encode at he; split at he <;> simp_all
    obtain ⟨hc | hc, rfl⟩ := hc <;> subst hc <;> exact ⟨_, rfl, .inr ⟨p, pv, hp, rfl, rfl⟩⟩

/-- **A block changed alike** in `M` and its view, its size, address and
exposure kept, the blocks after it related. -/
theorem MRel.update_blk (h : MRel K M V) {x : BlockId} {blk blk' blkv' : Block} (hx : M.blocks x = some blk)
    (hs : blk'.size = blk.size) (ha : blk'.addr = blk.addr) (he : blk'.exposed = blk.exposed)
    (hal : blk'.alive = blk.alive) (ho : blk'.owner = blk.owner)
    (hr : BlkRel K M blk' blkv') : MRel K (M.update x blk') (V.update x blkv') := by
  have hk : MemKeep M (M.update x blk') :=
    MemKeep.update hx hs (fun _ => ha) (fun h => he.trans h) (fun a o => ⟨by rw [hal]; exact a, by rw [ho]; exact o⟩)
  obtain ⟨hh, hcb⟩ := h.offKeep hk rfl rfl (Nat.le_refl _)
  refine ⟨fun y => ?_, fun j hj => ?_, fun j hj => ?_, h.cons, fun j hj h' => ?_, ?_, h.bounded_update hx, h.repOff, h.classPair,
    h.repFresh, hh, hcb⟩
  · by_cases e' : y = x
    · subst e'; exact .inr ⟨blk', blkv', by simp [Mem.update], by simp [Mem.update], hr.mono hk⟩
    · simp only [Mem.update, e', ↓reduceIte]
      rcases h.blocks y with hn | ⟨b₁, b₂, h₁, h₂, hr'⟩
      · exact .inl hn
      · exact .inr ⟨b₁, b₂, h₁, h₂, hr'.mono hk⟩
  · exact h.choiceK j ((InK.congr hk.rep).mp hj)
  · exact h.choice j (fun h' => hj ((InK.congr hk.rep).mpr h'))
  · exact h.fresh j hj ((InK.congr hk.rep).mp h')
  · have e₁ := h.rest
    simp only [Mem.update]
    rw [← e₁]

/-- **A store through related pointers of related values, made alike in
the view**, of a positive width: the memories after it related. -/
theorem MRel.store (hpl : PlIff K) (h : MRel K M V) {p pv : Ptr} (hp : PRel K M p pv) {v vv : Val}
    (hv : AVRel K M v vv) {c : Chunk} {al : Nat} {b off : Nat} {M' : Mem} (hc : 0 < c.size)
    (hs : Store M c al p v b off M') : ∃ V', Store V c al pv vv b off V' ∧ MRel K M' V' ∧ MemKeep M M' := by
  cases hs with
  | @mk blk bs hr hb hwr he =>
    have hr' := h.resolve (hpl _ _ h) hp hc hr
    obtain ⟨cs, hvb, hcs, hw⟩ := h.blocks_some hb
    obtain ⟨bsv, he', hsb⟩ := hv.encode he
    have hk₁ := memKeep_commit M p true
    have h₁ := h.commit hp
    have hb₁ : (M.commit p true).blocks b = some blk := by rw [PtrTo.commit_blocks]; exact hb
    have hrel := BlkRel.setBytes (fun j => (hcs j).imp (·.mono hk₁)) (fun o ho => (hw o ho).mono hk₁) (off := off) (hsb.mono hk₁)
    refine ⟨_, .mk hr' hvb hwr he', h₁.update_blk hb₁ rfl rfl rfl rfl rfl hrel, hk₁.trans (MemKeep.update hb₁ rfl (fun _ => rfl) id (fun a o => ⟨a, o⟩))⟩

end

end VerifiedCC.Logic.VCG
