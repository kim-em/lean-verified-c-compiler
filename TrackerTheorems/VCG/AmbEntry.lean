/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbTop

/-!
# The view at entry, and the simulation relation there

At the start of the leaf's body, the real state is `.stmt st k a stk m`.
Its view (`viewAt`) has no frames and the memory `viewMem Kc m`: `m` with
the classes of `Kc` chosen to their upper block. The ghost (`entryK`)
commits `Kc` and records, for each class, the candidates of an ambiguity
memory holds of it (`entryPair`).

The ambiguities memory holds (`EAmbAt`, `EAmbFresh`, `EAdj`) mirror
`Mem.AmbAt`, `AmbFresh` and `AmbAdj` of MemOK.lean (`MemOK.ambFresh`,
`MemOK.ambAdj`), stated here until those land. Only readable bytes
(`Readable`: of a live object, in range) need their fragments' ambiguities
held, as `EAmbAt`'s first clause gives; `BlkRel` asks nothing of the rest.

`entry_rel`: the real and view memories are related (`MRel`).
`entry_simR`: the configurations are related by `SimR`.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
open VerifiedCC.Proof.Progress

/-! ### The ambiguities memory holds (mirroring MemOK.lean) -/

/-- The value `v` holds the ambiguity `.amb b₁ b₂ j` (`Val.HasAmb`). -/
def EHasAmb (v : Val) (b₁ b₂ : BlockId) (j : Nat) : Prop :=
  match v with
  | .ptr p => ∃ s, p = .amb b₁ b₂ j s
  | .mixed bs => ∃ s k, AByte.frag (.amb b₁ b₂ j s) k ∈ bs
  | .agg bs => ∃ s k, AByte.frag (.amb b₁ b₂ j s) k ∈ bs
  | _ => False

/-- The ambiguity `.amb b₁ b₂ j` is somewhere memory holds one (`Mem.AmbAt`). -/
def EAmbAt (m : Mem) (b₁ b₂ : BlockId) (j : Nat) : Prop :=
  (∃ b blk i s k, m.blocks b = some blk ∧ blk.alive = true ∧ blk.isObject = true ∧ i < blk.size ∧
      blk.contents i = .frag (.amb b₁ b₂ j s) k) ∨
  (∃ c ∈ m.constraints, ¬ c.AmbNull ∧ (c.p = .amb b₁ b₂ j ∨ c.q = .amb b₁ b₂ j)) ∨
  (∃ f h cs, m.extCalls f = some (h, cs) ∧ ∃ c ∈ cs, ∃ v ∈ c.vals, EHasAmb v b₁ b₂ j)

/-- Fresh ambiguity identifiers (`AmbFresh`). -/
structure EAmbFresh (m : Mem) : Prop where
  rep : ∀ k, m.ambNext ≤ k → ∀ j, j ≠ k → m.ambRep j ≠ m.ambRep k
  below : ∀ b₁ b₂ j, EAmbAt m b₁ b₂ j → j < m.ambNext
  pairs : ∀ b₁ b₂ j b₁' b₂' j', EAmbAt m b₁ b₂ j → EAmbAt m b₁' b₂' j' → m.ambRep j = m.ambRep j' →
    b₁ = b₁' ∧ b₂ = b₂'

/-- Adjacent candidates (`AmbAdj`, with `AdjP` for `Mem.AdjPair`). -/
def EAdj (m : Mem) : Prop := ∀ b₁ b₂ j, EAmbAt m b₁ b₂ j → AdjP m b₁ b₂

/-! ### The ghost and the view -/

open Classical in
/-- The candidates of an ambiguity memory holds of the class `r`, or `(0, 0)`. -/
noncomputable def entryPairR (m : Mem) (r : Nat) : BlockId × BlockId :=
  if h : ∃ pr : BlockId × BlockId, ∃ j', m.ambRep j' = r ∧ EAmbAt m pr.1 pr.2 j' then h.choose else (0, 0)

/-- The candidates of an ambiguity memory holds of the class of `j`, or
`(0, 0)`. -/
noncomputable def entryPair (m : Mem) (j : Nat) : BlockId × BlockId := entryPairR m (m.ambRep j)

/-- The ghost at entry: the classes `Kc`, the candidates memory holds. -/
noncomputable def entryK (Kc : List Nat) (m : Mem) : KG := ⟨Kc, entryPair m⟩

/-- `j` is of a class of `Kc`. -/
def inKc (Kc : List Nat) (m : Mem) (j : Nat) : Bool := Kc.any (fun i => decide (m.ambRep j = m.ambRep i))

/-- **A pointer made literal**: an ambiguity of a class of `Kc` as the
start of its upper candidate; any other pointer as it is. -/
def litPtr (Kc : List Nat) (m : Mem) : Ptr → Ptr
  | .amb b₁ b₂ j s => if inKc Kc m j then .blk b₂ 0 s else .amb b₁ b₂ j s
  | p => p

/-- A value made literal: a pointer as `litPtr`, any other value as it is. -/
def litVal (Kc : List Nat) (m : Mem) : Val → Val
  | .ptr p => .ptr (litPtr Kc m p)
  | v => v

open Classical in
/-- **Byte `j` of `blk` made literal**: a fragment `k` of a pointer `p`
stored whole, readable, at `j - k` (`wholePtr`, `ReadableW`), as the
fragment `k` of `litPtr Kc m p`; any other byte as it is. Bytes that are
not of a whole pointer (a fragment copied alone) are kept, so that the
view reads a whole pointer exactly where memory does. -/
noncomputable def litAt (Kc : List Nat) (m : Mem) (blk : Block) (j : Nat) : AByte :=
  match blk.contents j with
  | .frag p k =>
    if k < 8 ∧ k ≤ j ∧ ReadableW blk (j - k) ∧ wholePtr (getBytes blk (j - k) 8) = some p then
      .frag (litPtr Kc m p) k
    else .frag p k
  | o => o

/-- A block made literal (`litAt`). -/
noncomputable def litBlk (Kc : List Nat) (m : Mem) (blk : Block) : Block := { blk with contents := litAt Kc m blk }

/-- **The view's memory**: the classes of `Kc` chosen to their upper
block, and the pointers of those classes memory holds whole made literal
(`litBlk`). Constraints and external calls are kept. -/
noncomputable def viewMem (Kc : List Nat) (m : Mem) : Mem :=
  { m with blocks := fun b => (m.blocks b).map (litBlk Kc m),
           ambChoice := fun r => if Kc.any (fun i => decide (r = m.ambRep i)) then some true else m.ambChoice r }

/-- The view at entry: no frames, the view's memory. -/
noncomputable def viewAt (Kc : List Nat) : State × List Event → State × List Event
  | (.stmt st k a _ m, log) => (.stmt st k a [] (viewMem Kc m), log)
  | c => c

theorem entryPair_rep {m : Mem} {i j : Nat} (e : m.ambRep i = m.ambRep j) : entryPair m i = entryPair m j := by
  simp only [entryPair, e]

theorem entryPair_eq {m : Mem} (hf : EAmbFresh m) {b₁ b₂ j : Nat} (h : EAmbAt m b₁ b₂ j) :
    entryPair m j = (b₁, b₂) := by
  have hx : ∃ pr : BlockId × BlockId, ∃ j', m.ambRep j' = m.ambRep j ∧ EAmbAt m pr.1 pr.2 j' := ⟨(b₁, b₂), j, rfl, h⟩
  unfold entryPair entryPairR
  simp only [hx, ↓reduceDIte]
  obtain ⟨j', e, h'⟩ := hx.choose_spec
  obtain ⟨e₁, e₂⟩ := hf.pairs _ _ _ _ _ _ h' h e
  exact Prod.ext e₁ e₂

theorem inK_entry {Kc : List Nat} {m : Mem} {j : Nat} :
    InK m (entryK Kc m) j ↔ Kc.any (fun i => decide (m.ambRep j = m.ambRep i)) = true := by
  simp [InK, entryK]

theorem viewMem_choiceOf (Kc : List Nat) (m : Mem) (j : Nat) :
    (viewMem Kc m).choiceOf j =
      if Kc.any (fun i => decide (m.ambRep j = m.ambRep i)) then some true else m.choiceOf j := rfl

/-! ### Pointers held at entry against themselves -/

section
variable {Kc : List Nat} {m : Mem}

/-- **A pointer whose ambiguities memory holds is related to itself**: a
`K` class one as an ambiguity whose candidates are `Adj`, any other as
one of no class of `K`. -/
theorem prel_entry (hf : EAmbFresh m) (hadj : EAdj m)
    (hKadj : ∀ i ∈ Kc, Adj m (entryPair m i).1 (entryPair m i).2) {p : Ptr}
    (hp : ∀ b₁ b₂ j s, p = .amb b₁ b₂ j s → EAmbAt m b₁ b₂ j) : PRel (entryK Kc m) m p p := by
  have hpo : PairOK (entryK Kc m) m p := fun b₁ b₂ j s e =>
    ⟨hf.below _ _ _ (hp _ _ _ _ e), entryPair_eq hf (hp _ _ _ _ e), hadj _ _ _ (hp _ _ _ _ e)⟩
  cases p with
  | amb b₁ b₂ j s =>
    by_cases hk : InK m (entryK Kc m) j
    · obtain ⟨i, hi, e⟩ := hk
      have hpi : entryPair m i = (b₁, b₂) := (entryPair_rep e).symm.trans (entryPair_eq hf (hp _ _ _ _ rfl))
      have ha := hKadj i hi
      rw [hpi] at ha
      exact .inr ⟨b₁, b₂, j, s, rfl, hpo, ⟨i, hi, e⟩, ha, .inr rfl⟩
    · exact .inl ⟨rfl, (fun _ _ _ _ e => by cases e; exact hk), hpo⟩
  | blk => exact .inl ⟨rfl, (fun _ _ _ _ e => by cases e), hpo⟩
  | addr => exact .inl ⟨rfl, (fun _ _ _ _ e => by cases e), hpo⟩

theorem litPtr_of_not {Kc : List Nat} {m : Mem} {p : Ptr} (h : ∀ b₁ b₂ j s, p = .amb b₁ b₂ j s → inKc Kc m j = false) :
    litPtr Kc m p = p := by
  cases p with
  | amb b₁ b₂ j s => simp only [litPtr, h _ _ _ _ rfl]; rfl
  | _ => rfl

/-- **A pointer whose ambiguities memory holds is related to its literal
form.** -/
theorem prel_lit (hf : EAmbFresh m) (hadj : EAdj m)
    (hKadj : ∀ i ∈ Kc, Adj m (entryPair m i).1 (entryPair m i).2) {p : Ptr}
    (hp : ∀ b₁ b₂ j s, p = .amb b₁ b₂ j s → EAmbAt m b₁ b₂ j) : PRel (entryK Kc m) m p (litPtr Kc m p) := by
  have hpo : PairOK (entryK Kc m) m p := fun b₁ b₂ j s e =>
    ⟨hf.below _ _ _ (hp _ _ _ _ e), entryPair_eq hf (hp _ _ _ _ e), hadj _ _ _ (hp _ _ _ _ e)⟩
  cases p with
  | amb b₁ b₂ j s =>
    by_cases hk : InK m (entryK Kc m) j
    · have hk' : inKc Kc m j = true := inK_entry.mp hk
      obtain ⟨i, hi, e⟩ := hk
      have hpi : entryPair m i = (b₁, b₂) := (entryPair_rep e).symm.trans (entryPair_eq hf (hp _ _ _ _ rfl))
      have ha := hKadj i hi
      rw [hpi] at ha
      simp only [litPtr, hk', ↓reduceIte]
      exact .inr ⟨b₁, b₂, j, s, rfl, hpo, ⟨i, hi, e⟩, ha, .inl rfl⟩
    · have hk' : inKc Kc m j = false := by
        cases h : inKc Kc m j
        · rfl
        · exact absurd (inK_entry.mpr h) hk
      simp only [litPtr, hk', Bool.false_eq_true, ↓reduceIte]
      exact .inl ⟨rfl, (fun _ _ _ _ e => by cases e; exact hk), hpo⟩
  | blk => exact .inl ⟨rfl, (fun _ _ _ _ e => by cases e), hpo⟩
  | addr => exact .inl ⟨rfl, (fun _ _ _ _ e => by cases e), hpo⟩

/-- A byte made literal: as it was, or a fragment of a whole readable
pointer as the same fragment of its literal form. -/
theorem litAt_cases (blk : Block) (j : Nat) :
    litAt Kc m blk j = blk.contents j ∨ ∃ p k, blk.contents j = .frag p k ∧ litAt Kc m blk j = .frag (litPtr Kc m p) k ∧
      k < 8 ∧ k ≤ j ∧ ReadableW blk (j - k) ∧ wholePtr (getBytes blk (j - k) 8) = some p := by
  unfold litAt
  split
  · rename_i p k e
    split
    · rename_i hc
      exact .inr ⟨p, k, e, rfl, hc⟩
    · exact .inl e.symm
  · rename_i e _
    exact .inl rfl

/-- The bytes of a whole readable pointer, made literal. -/
theorem litAt_whole {blk : Block} {o : Nat} {p : Ptr} (hw : ReadableW blk o) (hp : wholePtr (getBytes blk o 8) = some p)
    {k : Nat} (hk : k < 8) : litAt Kc m blk (o + k) = .frag (litPtr Kc m p) k := by
  have e := wholePtr_getBytes hp hk
  have hc : k < 8 ∧ k ≤ o + k ∧ ReadableW blk (o + k - k) ∧ wholePtr (getBytes blk (o + k - k) 8) = some p := by
    refine ⟨hk, by omega, ?_, ?_⟩ <;> rw [show o + k - k = o by omega]
    · exact hw
    · exact hp
  unfold litAt
  simp only [e, hc, and_self, ↓reduceIte]

theorem getBytes_litBlk_whole {blk : Block} {o : Nat} {p : Ptr} (hw : ReadableW blk o)
    (hp : wholePtr (getBytes blk o 8) = some p) :
    getBytes (litBlk Kc m blk) o 8 = (List.range 8).map (fun k => .frag (litPtr Kc m p) k) := by
  simp only [getBytes, litBlk]
  apply List.map_congr_left
  intro k hk
  exact litAt_whole hw hp (List.mem_range.mp hk)

/-- **A literal block reads a whole pointer only where the block does.** -/
theorem wholePtr_litBlk_none {blk : Block} {o : Nat} (h : wholePtr (getBytes blk o 8) = none) :
    wholePtr (getBytes (litBlk Kc m blk) o 8) = none := by
  cases e : wholePtr (getBytes (litBlk Kc m blk) o 8) with
  | none => rfl
  | some q =>
    exfalso
    have hall : ∀ k, k < 8 → blk.contents (o + k) = .frag q k := by
      intro k hk
      have ev : litAt Kc m blk (o + k) = .frag q k := wholePtr_getBytes e hk
      rcases litAt_cases (Kc := Kc) (m := m) blk (o + k) with e₁ | ⟨p, k', -, e₂, -, -, -, hwp⟩
      · exact e₁.symm.trans ev
      · rw [e₂] at ev
        have hkk : k' = k := (AByte.frag.inj ev).2
        rw [hkk, show o + k - k = o by omega, h] at hwp; cases hwp
    have hg : getBytes blk o 8 = (List.range 8).map (fun k => .frag q k) := by
      simp only [getBytes]
      apply List.map_congr_left
      intro k hk
      exact hall k (List.mem_range.mp hk)
    rw [hg, wholePtr_frags] at h; cases h

theorem byteRel_entry (hf : EAmbFresh m) (hadj : EAdj m)
    (hKadj : ∀ i ∈ Kc, Adj m (entryPair m i).1 (entryPair m i).2) {o : AByte}
    (ho : ∀ b₁ b₂ j s k, o = .frag (.amb b₁ b₂ j s) k → EAmbAt m b₁ b₂ j) : ByteRel (entryK Kc m) m o o := by
  cases o with
  | frag p k => exact .inr ⟨p, p, k, rfl, rfl, prel_entry hf hadj hKadj fun b₁ b₂ j s e => ho b₁ b₂ j s k (e ▸ rfl)⟩
  | _ => exact .inl ⟨rfl, fun _ _ e => by cases e⟩

/-- **A block at entry against its literal form.** -/
theorem blkRel_lit (hf : EAmbFresh m) (hadj : EAdj m)
    (hKadj : ∀ i ∈ Kc, Adj m (entryPair m i).1 (entryPair m i).2) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) : BlkRel (entryK Kc m) m blk (litBlk Kc m blk) := by
  -- the ambiguities of a pointer stored whole at a readable window are held
  have hwin : ∀ o p, ReadableW blk o → wholePtr (getBytes blk o 8) = some p →
      ∀ b₁ b₂ j s, p = .amb b₁ b₂ j s → EAmbAt m b₁ b₂ j := by
    intro o p hw hp b₁ b₂ j s e
    have e0 := wholePtr_getBytes hp (k := 0) (by decide)
    have hr := hw 0 (by decide)
    subst e
    exact .inl ⟨b, blk, o + 0, s, 0, hb, hr.1, hr.2.1, hr.2.2, e0⟩
  refine ⟨litAt Kc m blk, rfl, fun j => ?_, fun o ho => ?_⟩
  · rcases litAt_cases (Kc := Kc) (m := m) blk j with e | ⟨p, k, e₁, e₂, hk, hkj, hw, hp⟩
    · by_cases hr : Readable blk j
      · refine .inl ?_
        rw [e]
        exact byteRel_entry hf hadj hKadj fun b₁ b₂ j' s k e' => .inl ⟨b, blk, j, s, k, hb, hr.1, hr.2.1, hr.2.2, e'⟩
      · exact .inr ⟨hr, e.symm⟩
    · exact .inl (.inr ⟨p, litPtr Kc m p, k, e₁, e₂, prel_lit hf hadj hKadj (hwin _ _ hw hp)⟩)
  · cases hr : wholePtr (getBytes blk o 8) with
    | none => exact .inl ⟨hr, wholePtr_litBlk_none hr⟩
    | some p =>
      refine .inr ⟨p, litPtr Kc m p, hr, ?_, prel_lit hf hadj hKadj (hwin _ _ ho hr)⟩
      show wholePtr (getBytes (litBlk Kc m blk) o 8) = _
      rw [getBytes_litBlk_whole ho hr, wholePtr_frags]

theorem consRel_refl : ∀ cs : List PlaceCon, ConsRel cs cs
  | [] => .nil
  | _ :: cs => .cons ⟨.inl rfl, .inl rfl, rfl⟩ (consRel_refl cs)

/-- **The memories at entry are related.** -/
theorem entry_rel (hf : EAmbFresh m) (hadj : EAdj m)
    (hKc : ∀ i ∈ Kc, ∃ b₁ b₂ j, m.ambRep j = m.ambRep i ∧ EAmbAt m b₁ b₂ j)
    (hKch : ∀ i ∈ Kc, m.choiceOf i ≠ some false)
    (hKadj : ∀ i ∈ Kc, Adj m (entryPair m i).1 (entryPair m i).2)
    (hbd : ∀ x, m.next ≤ x → m.blocks x = none) (hcb : ConsBelow m m.next) :
    MRel (entryK Kc m) m (viewMem Kc m) := by
  have hb : ∀ b blk, m.blocks b = some blk → BlkRel (entryK Kc m) m blk (litBlk Kc m blk) :=
    fun _ _ h => blkRel_lit hf hadj hKadj h
  refine ⟨fun x => ?_, fun j hj => ?_, fun j hj => ?_, consRel_refl _, fun j hj hk => ?_, rfl, hbd,
    fun _ _ _ => Iff.rfl, fun i j _ _ e => entryPair_rep e, hf.rep, fun b₁ b₂ i s ha => ?_, fun c hc b₁ b₂ i hi => ?_⟩
  · cases h : m.blocks x with
    | none => exact .inl ⟨rfl, by simp [viewMem, h]⟩
    | some blk => exact .inr ⟨blk, litBlk Kc m blk, rfl, by simp [viewMem, h], hb x blk h⟩
  · obtain ⟨i, hi, e⟩ := hj
    have ha : Kc.any (fun i => decide (m.ambRep j = m.ambRep i)) = true := List.any_eq_true.mpr ⟨i, hi, by simp [e]⟩
    refine ⟨by rw [viewMem_choiceOf]; simp only [ha, ↓reduceIte], ?_⟩
    have := hKch i hi
    unfold Mem.choiceOf at this ⊢; rwa [e]
  · have ha : ¬ Kc.any (fun i => decide (m.ambRep j = m.ambRep i)) = true := fun h => hj (inK_entry.mpr h)
    rw [viewMem_choiceOf]; simp only [ha, ↓reduceIte, Bool.false_eq_true]
  · obtain ⟨i, hi, e⟩ := hk
    obtain ⟨b₁, b₂, j', e', h'⟩ := hKc i hi
    have hlt := hf.below _ _ _ h'
    have hne : i ≠ j := by
      intro hij; subst hij
      exact hf.rep _ hj j' (by omega) (e'.trans rfl)
    exact hf.rep j hj i hne e.symm
  · -- an ambiguity held outside the bytes is held (`EAmbAt`)
    have he : EAmbAt m b₁ b₂ i := by
      rcases ha with hc | ⟨f, h, cs, hf', c, hc, v, hv, hh⟩
      · exact .inr (.inl hc)
      · exact .inr (.inr ⟨f, h, cs, hf', c, hc, v, hv, by cases v <;> exact hh⟩)
    exact ⟨_, prel_entry hf hadj hKadj fun _ _ _ _ e => by cases e; exact he⟩
  · rcases hi with e | e
    · have := (hcb c hc).1; rw [e] at this; exact this
    · have := (hcb c hc).2; rw [e] at this; exact this

end

/-! ### The simulation relation at entry -/

/-- **The real state at entry and its view are related by `SimR`.** -/
theorem entry_simR {F : Flags} {L : Linked} {Kc : List Nat} {st : Stmt} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} {log : List Event}
    (hS : SInvAt F L (.stmt st k a stk m))
    (hsf : sfragOK st = true) (hk : ContOK k = true) (hsc : ScopeOK m k) (hty : ContTy (TyOK L a.unit) k)
    (hact : ActTy L a) (hmem : VerifiedCC.Proof.Progress.MemOK L m k.scopes []) (hne : NoEmptyLive m)
    (hf : EAmbFresh m) (hadj : EAdj m) (hcb : ConsBelow m m.next)
    (hKc : ∀ i ∈ Kc, ∃ b₁ b₂ j, m.ambRep j = m.ambRep i ∧ EAmbAt m b₁ b₂ j)
    (hKch : ∀ i ∈ Kc, m.choiceOf i ≠ some false)
    (hKadj : ∀ i ∈ Kc, Adj m (entryPair m i).1 (entryPair m i).2)
    (hP : PInv F L (.stmt st k a stk m)) :
    SimR F L (.stmt st k a stk m, log) (viewAt Kc (.stmt st k a stk m, log)) :=
  ⟨entryK Kc m, ⟨rfl, .stmt (entry_rel hf hadj hKc hKch hKadj hmem.1.bounded hcb)⟩, ⟨hsf, hk⟩,
    ⟨⟨hsc, hty, hact⟩, hmem, hne, trivial, hS⟩, hP, rfl⟩

end VerifiedCC.Logic.VCG
