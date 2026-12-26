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
`MemOK.ambAdj`), stated here until those land. Every pointer fragment of
every block is one memory holds (`hall`): a premise until MemOK's
`Mem.AmbAt` covers every byte.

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
  (∃ c ∈ m.constraints, c.p = .amb b₁ b₂ j ∨ c.q = .amb b₁ b₂ j) ∨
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

/-- The view's memory: the classes of `Kc` chosen to their upper block. -/
def viewMem (Kc : List Nat) (m : Mem) : Mem :=
  { m with ambChoice := fun r => if Kc.any (fun i => decide (r = m.ambRep i)) then some true else m.ambChoice r }

/-- The view at entry: no frames, the view's memory. -/
def viewAt (Kc : List Nat) : State × List Event → State × List Event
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

theorem byteRel_entry (hf : EAmbFresh m) (hadj : EAdj m)
    (hKadj : ∀ i ∈ Kc, Adj m (entryPair m i).1 (entryPair m i).2) {o : AByte}
    (ho : ∀ b₁ b₂ j s k, o = .frag (.amb b₁ b₂ j s) k → EAmbAt m b₁ b₂ j) : ByteRel (entryK Kc m) m o o := by
  cases o with
  | frag p k => exact .inr ⟨p, p, k, rfl, rfl, prel_entry hf hadj hKadj fun b₁ b₂ j s e => ho b₁ b₂ j s k (e ▸ rfl)⟩
  | _ => exact .inl ⟨rfl, fun _ _ e => by cases e⟩

theorem consRel_refl : ∀ cs : List PlaceCon, ConsRel cs cs
  | [] => .nil
  | _ :: cs => .cons ⟨.inl rfl, .inl rfl, rfl⟩ (consRel_refl cs)

/-- **The memories at entry are related.** -/
theorem entry_rel (hf : EAmbFresh m) (hadj : EAdj m)
    (hall : ∀ b blk i b₁ b₂ j s k, m.blocks b = some blk → blk.contents i = .frag (.amb b₁ b₂ j s) k → EAmbAt m b₁ b₂ j)
    (hKc : ∀ i ∈ Kc, ∃ b₁ b₂ j, m.ambRep j = m.ambRep i ∧ EAmbAt m b₁ b₂ j)
    (hKch : ∀ i ∈ Kc, m.choiceOf i ≠ some false)
    (hKadj : ∀ i ∈ Kc, Adj m (entryPair m i).1 (entryPair m i).2)
    (hbd : ∀ x, m.next ≤ x → m.blocks x = none) :
    MRel (entryK Kc m) m (viewMem Kc m) := by
  have hb : ∀ b blk, m.blocks b = some blk → BlkRel (entryK Kc m) m blk blk := by
    intro b blk h
    refine ⟨blk.contents, rfl, fun i => byteRel_entry hf hadj hKadj fun b₁ b₂ j s k e => hall b blk i b₁ b₂ j s k h e,
      fun off => ?_⟩
    cases hw : wholePtr (getBytes blk off 8) with
    | none => exact .inl ⟨hw, hw⟩
    | some q =>
      refine .inr ⟨q, q, hw, hw, prel_entry hf hadj hKadj fun b₁ b₂ j s e => ?_⟩
      subst e
      exact hall b blk off b₁ b₂ j s 0 h (by simpa using wholePtr_getBytes hw (k := 0) (by decide))
  refine ⟨fun x => ?_, fun j hj => ?_, fun j hj => ?_, consRel_refl _, fun j hj hk => ?_, rfl, hbd,
    fun _ _ _ => Iff.rfl, fun i j _ _ e => entryPair_rep e, hf.rep⟩
  · cases h : m.blocks x with
    | none => exact .inl ⟨rfl, h⟩
    | some blk => exact .inr ⟨blk, blk, rfl, h, hb x blk h⟩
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

end

/-! ### The simulation relation at entry -/

/-- **The real state at entry and its view are related by `SimR`.** -/
theorem entry_simR {F : Flags} {L : Linked} {Kc : List Nat} {st : Stmt} {k : Cont} {a : Act} {stk : List Frame}
    {m : Mem} {log : List Event}
    (hS : SInvAt F L (.stmt st k a stk m))
    (hsf : sfragOK st = true) (hk : ContOK k = true) (hsc : ScopeOK m k) (hty : ContTy (TyOK L a.unit) k)
    (hact : ActTy L a) (hmem : VerifiedCC.Proof.Progress.MemOK L m k.scopes []) (hne : NoEmptyLive m)
    (hf : EAmbFresh m) (hadj : EAdj m)
    (hall : ∀ b blk i b₁ b₂ j s k, m.blocks b = some blk → blk.contents i = .frag (.amb b₁ b₂ j s) k → EAmbAt m b₁ b₂ j)
    (hKc : ∀ i ∈ Kc, ∃ b₁ b₂ j, m.ambRep j = m.ambRep i ∧ EAmbAt m b₁ b₂ j)
    (hKch : ∀ i ∈ Kc, m.choiceOf i ≠ some false)
    (hKadj : ∀ i ∈ Kc, Adj m (entryPair m i).1 (entryPair m i).2)
    (hP : PInv F (.stmt st k a stk m)) :
    SimR F L (.stmt st k a stk m, log) (viewAt Kc (.stmt st k a stk m, log)) :=
  ⟨entryK Kc m, ⟨rfl, .stmt (entry_rel hf hadj hall hKc hKch hKadj hmem.1.bounded)⟩, ⟨hsf, hk⟩,
    ⟨⟨hsc, hty, hact⟩, hmem, hne, trivial, hS⟩, hP, rfl⟩

end VerifiedCC.Logic.VCG
