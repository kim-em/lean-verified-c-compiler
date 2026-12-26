/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Frame
import TrackerTheorems.VCG.AmbSegEntry

/-!
# The frame across a segment's view

A body proved with the frame rules (`FrB`) enters the view at a segment
(`seg_simR`, `reach_seg`) and comes back to real mode at its end. The
frame is carried across in two steps.

* **Into the view** (`FrB.view`): the real frame `FrB heap L m₀ A S M`
  gives the view's frame over `viewMem Kc M`. Its slots are `S` with
  every pointer value made literal (`litS`), and its entry memory is
  `rMem (viewMem Kc M) m₀`.
* **Back from the view**: the real frame at the segment's end is built
  from the view's frame there, through `rMem`, not from the real frame
  at re-entry.

`rMem N X` is `X`'s blocks with `N`'s contents, and `N`'s choices,
classes and constraints. A chain of frames (`ChainB`) between memories
is one between their `rMem N` (`chainB_rMem`), because its links ask
nothing of contents, and they ask the same choices, classes and
constraints at both ends. When `N` differs from `X` only in contents,
choices, classes and constraints, `rMem N X = N`. So a chain ending at
`X` gives one ending at `N`. Two such `N` are used: the view at
re-entry (`rMem_viewMem`), and the real memory at the segment's end,
which has the view's block metadata (`rMem_of_mRel`, from `MRel`). The
chain's entry memory moves with it, as it does at a commit
(`FrB.commit`) or a store below it (`FrB.setMemAt`).

**The requirement on the view derivation.** The way back starts from
the view's frame at the segment's end. So the view derivation given to
`reach_seg` must carry `FrB` to its end: its `Q`, and its invariant at
the states where the segment is done (`CutNull`), must give
`FrB heap L m₀' A S' V'` of the view memory `V'` there. The view-mode
rules all take and give `FrB`, and `FrB.view` gives it at the start.
The view memory's frame is not mapped back from the real one, because
`MRel` relates only the bytes of the two memories.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic

/-! ### Another memory's contents, choices, classes and constraints -/

/-- Block `b`'s contents taken from `N`, if `N` has it. -/
def cOf (N : Mem) (b : BlockId) (blk : Block) : Block :=
  match N.blocks b with
  | some nb => { blk with contents := nb.contents }
  | none => blk

/-- **`X`'s blocks with `N`'s contents**, and `N`'s choices, classes and
constraints (module documentation). -/
def rMem (N X : Mem) : Mem :=
  { X with blocks := (fun b => (X.blocks b).map (cOf N b)),
           ambChoice := N.ambChoice, ambRep := N.ambRep, constraints := N.constraints }

@[simp] theorem rMem_next (N X : Mem) : (rMem N X).next = X.next := rfl

@[simp] theorem cOf_alive (N : Mem) (b : BlockId) (blk : Block) : (cOf N b blk).alive = blk.alive := by
  unfold cOf; split <;> rfl
@[simp] theorem cOf_died (N : Mem) (b : BlockId) (blk : Block) : (cOf N b blk).died = blk.died := by
  unfold cOf; split <;> rfl
@[simp] theorem cOf_shared (N : Mem) (b : BlockId) (blk : Block) : (cOf N b blk).shared = blk.shared := by
  unfold cOf; split <;> rfl
@[simp] theorem cOf_exposed (N : Mem) (b : BlockId) (blk : Block) : (cOf N b blk).exposed = blk.exposed := by
  unfold cOf; split <;> rfl
@[simp] theorem cOf_owner (N : Mem) (b : BlockId) (blk : Block) : (cOf N b blk).owner = blk.owner := by
  unfold cOf; split <;> rfl

section
variable {N X Y : Mem}

theorem keepsH_rMem (h : KeepsH X Y) : KeepsH (rMem N X) (rMem N Y) where
  next_le := h.next_le
  old b hb := by simp only [rMem] at hb ⊢; rw [h.old b hb]
  dead b blk hb h' := by
    simp only [rMem] at hb h' ⊢
    cases hY : Y.blocks b with
    | none => rw [hY] at h'; cases h'
    | some blk₀ =>
      rw [hY] at h'; simp only [Option.map_some, Option.some.injEq] at h'; subst h'
      rcases h.dead b blk₀ hb hY with he | ⟨ha, d, hd, hlt⟩
      · exact .inl (by simpa [EnvHeap] using he)
      · exact .inr ⟨by simpa using ha, d, by simpa using hd, hlt⟩
  priv b blk hb h' := by
    simp only [rMem] at hb h' ⊢
    cases hY : Y.blocks b with
    | none => rw [hY] at h'; cases h'
    | some blk₀ =>
      rw [hY] at h'; simp only [Option.map_some, Option.some.injEq] at h'; subst h'
      rcases h.priv b blk₀ hb hY with he | ⟨hs, hx⟩
      · exact .inl (by simpa [EnvHeap] using he)
      · exact .inr ⟨by simpa using hs, by simpa using hx⟩
  fresh b hb := by simp only [rMem] at hb ⊢; rw [h.fresh b hb]; rfl
  clock_le := h.clock_le
  ambNext_le := h.ambNext_le
  rest := by
    have e := h.rest
    simp only [keepRest, rMem] at e ⊢
    rw [← e]

theorem keeps_rMem (h : Keeps X Y) : Keeps (rMem N X) (rMem N Y) where
  next_le := h.next_le
  old b hb := by simp only [rMem] at hb ⊢; rw [h.old b hb]
  dead b blk hb h' := by
    simp only [rMem] at hb h' ⊢
    cases hY : Y.blocks b with
    | none => rw [hY] at h'; cases h'
    | some blk₀ =>
      rw [hY] at h'; simp only [Option.map_some, Option.some.injEq] at h'; subst h'
      obtain ⟨ha, d, hd, hlt⟩ := h.dead b blk₀ hb hY
      exact ⟨by simpa using ha, d, by simpa using hd, hlt⟩
  priv b blk hb h' := by
    simp only [rMem] at hb h' ⊢
    cases hY : Y.blocks b with
    | none => rw [hY] at h'; cases h'
    | some blk₀ =>
      rw [hY] at h'; simp only [Option.map_some, Option.some.injEq] at h'; subst h'
      obtain ⟨hs, hx⟩ := h.priv b blk₀ hb hY
      exact ⟨by simpa using hs, by simpa using hx⟩
  fresh b hb := by simp only [rMem] at hb ⊢; rw [h.fresh b hb]; rfl
  clock_le := h.clock_le
  rest := by
    have e := h.rest
    simp only [rMem] at e ⊢
    rw [← e]
  ext := h.ext

theorem keepsB_rMem {hp : Bool} (h : KeepsB hp X Y) : KeepsB hp (rMem N X) (rMem N Y) := by
  cases hp
  · exact keeps_rMem h
  · exact keepsH_rMem h

theorem pushed_rMem {k : Nat} (h : Pushed X Y k) : Pushed (rMem N X) (rMem N Y) k where
  next := h.next
  clock := h.clock
  old b hb := by simp only [rMem] at hb ⊢; rw [h.old b hb]
  new b h1 h2 := by
    obtain ⟨blk, hb, hs, hx, hd⟩ := h.new b h1 h2
    exact ⟨_, by simp only [rMem]; rw [hb]; rfl, by simpa using hs, by simpa using hx, by simpa using hd⟩
  rest := by
    have e := h.rest
    simp only [rMem] at e ⊢
    rw [← e]
  ext := h.ext

theorem isAlive_rMem {b : BlockId} (h : X.isAlive b) : (rMem N X).isAlive b := by
  obtain ⟨blk, hb, ha⟩ := h
  exact ⟨_, by simp only [rMem]; rw [hb]; rfl, by simpa using ha⟩

/-- **A chain of frames, made at `rMem N` of every memory.** -/
theorem chainB_rMem {heap : Bool} {m M : Mem} {sc : List (BlockId × Nat)} (h : ChainB heap m sc M) :
    ChainB heap (rMem N m) sc (rMem N M) := by
  induction h with
  | top hk => exact .top (keepsB_rMem hk)
  | @push m P E M k sc hk hp ha _ ih =>
    have := ChainB.push (keepsB_rMem (N := N) hk) (pushed_rMem hp)
      (fun b' h1 h2 => isAlive_rMem (ha b' h1 h2)) ih
    exact this

end

/-! ### Into the view -/

section
variable {Kc : List Nat}

@[simp] theorem viewMem_blocks (M : Mem) (b : BlockId) : (viewMem Kc M).blocks b = (M.blocks b).map (litBlk Kc M) := rfl

/-- The view at re-entry is its memory's `rMem`. -/
theorem rMem_viewMem (M : Mem) : rMem (viewMem Kc M) M = viewMem Kc M := by
  have hb : (fun b => (M.blocks b).map (cOf (viewMem Kc M) b)) = (viewMem Kc M).blocks := by
    funext b
    cases h : M.blocks b with
    | none => simp [h]
    | some blk => simp [h, cOf, litBlk]
  simp only [rMem]; rw [hb]; rfl

/-- A literal pointer names only blocks the pointer names. -/
theorem ptrBlock_litPtr {M : Mem} {p : Ptr} {b : BlockId} (h : PtrBlock (litPtr Kc M p) b) : PtrBlock p b := by
  cases p with
  | amb b₁ b₂ j s =>
    simp only [litPtr] at h
    split at h
    · rcases h with ⟨o, s', e⟩ | ⟨_, _, _, _, e, _⟩ <;> cases e
      exact .inr ⟨_, _, _, _, rfl, .inr rfl⟩
    · exact h
  | _ => exact h

/-- A literal ambiguity is the pointer's own. -/
theorem litPtr_amb {M : Mem} {p : Ptr} {b₁ b₂ : BlockId} {j : Nat} {s : PtrSub}
    (h : litPtr Kc M p = .amb b₁ b₂ j s) : p = .amb b₁ b₂ j s := by
  cases p with
  | amb =>
    simp only [litPtr] at h
    split at h
    · cases h
    · exact h
  | _ => exact h

/-- A fragment of a literal block: the block's, or the literal form of
the block's. -/
theorem litBlk_frag {M : Mem} {blk : Block} {i : Nat} {p : Ptr} {k : Nat}
    (h : (litBlk Kc M blk).contents i = .frag p k) :
    ∃ p₀, blk.contents i = .frag p₀ k ∧ (p = p₀ ∨ p = litPtr Kc M p₀) := by
  rcases litAt_cases (Kc := Kc) (m := M) blk i with e | ⟨p₀, k₀, e₁, e₂, -⟩
  · exact ⟨p, (e.symm.trans h), .inl rfl⟩
  · have h' : litAt Kc M blk i = .frag p k := h
    rw [e₂] at h'
    obtain ⟨rfl, rfl⟩ := AByte.frag.inj h'
    exact ⟨p₀, e₁, .inr rfl⟩

/-- A whole pointer of a literal block: the block's, or its literal form. -/
theorem litBlk_wholePtr {M : Mem} {blk : Block} {o : Nat} {p : Ptr}
    (h : wholePtr (getBytes (litBlk Kc M blk) o 8) = some p) :
    ∃ p₀, wholePtr (getBytes blk o 8) = some p₀ ∧ (p = p₀ ∨ p = litPtr Kc M p₀) := by
  cases hw : wholePtr (getBytes blk o 8) with
  | none => rw [wholePtr_litBlk_none hw] at h; cases h
  | some p₀ =>
    refine ⟨p₀, rfl, ?_⟩
    by_cases hr : ReadableW blk o
    · rw [getBytes_litBlk_whole hr hw, wholePtr_frags] at h
      exact .inr (Option.some.inj h).symm
    · -- no byte of the window is made literal: each would need the window readable
      have e : getBytes (litBlk Kc M blk) o 8 = getBytes blk o 8 := by
        simp only [getBytes, litBlk]
        apply List.map_congr_left
        intro k hk
        have hk := List.mem_range.mp hk
        rcases litAt_cases (Kc := Kc) (m := M) blk (o + k) with e | ⟨q, k', e₁, -, -, -, hw', -⟩
        · exact e
        · exfalso
          have := wholePtr_getBytes hw hk
          rw [this] at e₁
          obtain ⟨-, rfl⟩ := AByte.frag.inj e₁
          rw [show o + k - k = o by omega] at hw'
          exact hr hw'
      rw [e, hw] at h
      exact .inl (Option.some.inj h).symm

/-- What the view memory holds, the real one holds. -/
theorem ambAt_viewMem {M : Mem} {b₁ b₂ : BlockId} {j : Nat} (h : (viewMem Kc M).AmbAt b₁ b₂ j) : M.AmbAt b₁ b₂ j := by
  rcases h with ⟨b, blk, i, s, k, hb, ha, ho, hi, hc⟩ | hc | he
  · simp only [viewMem_blocks, Option.map_eq_some_iff] at hb
    obtain ⟨blk₀, hb₀, rfl⟩ := hb
    obtain ⟨p₀, e₀, e⟩ := litBlk_frag hc
    have : p₀ = .amb b₁ b₂ j s := by
      rcases e with e | e
      · exact e.symm
      · exact litPtr_amb e.symm
    subst this
    exact .inl ⟨b, blk₀, i, s, k, hb₀, ha, ho, hi, e₀⟩
  · exact .inr (.inl hc)
  · exact .inr (.inr he)

/-- The view keeps every block, its size and its address. -/
theorem keepsAddr_viewMem (M : Mem) : KeepsAddr M (viewMem Kc M) := by
  intro b blk hb
  exact ⟨litBlk Kc M blk, by simp [hb], rfl, fun _ h => h⟩

/-- **The view memory is sound** (`MemOK`). -/
theorem memOK_viewMem {M : Mem} (h : MemOK M) : MemOK (viewMem Kc M) := by
  have hbk : ∀ b blk, (viewMem Kc M).blocks b = some blk → ∃ blk₀, M.blocks b = some blk₀ ∧ blk = litBlk Kc M blk₀ := by
    intro b blk hb
    simp only [viewMem_blocks, Option.map_eq_some_iff] at hb
    obtain ⟨blk₀, hb₀, rfl⟩ := hb
    exact ⟨blk₀, hb₀, rfl⟩
  have hlift : ∀ b₀ (P : Block → Prop), (∃ blk₀, M.blocks b₀ = some blk₀ ∧ P blk₀) →
      (∀ blk, P blk → P (litBlk Kc M blk)) → ∃ blk₀, (viewMem Kc M).blocks b₀ = some blk₀ ∧ P blk₀ := by
    intro b₀ P ⟨blk₀, hb, hp⟩ hP
    exact ⟨_, by simp [hb], hP _ hp⟩
  refine ⟨⟨fun b hb => by simp [h.minv.bounded b hb], fun b blk hb ha => ?_, ?_⟩, fun b blk d hb hd => ?_,
    h.cons, fun b blk hb hx => ?_, fun b blk i p hb hs hi hw b₀ hp => ?_, fun b blk i p k hb ho hs hi hc b₀ hp => ?_,
    ⟨h.ambFresh.rep, fun b₁ b₂ j ha => h.ambFresh.below _ _ _ (ambAt_viewMem ha),
      fun b₁ b₂ j b₁' b₂' j' ha ha' e => h.ambFresh.pairs _ _ _ _ _ _ (ambAt_viewMem ha) (ambAt_viewMem ha') e⟩,
    h.ambAdj.sub (keepsAddr_viewMem M) fun _ _ _ ha => ambAt_viewMem ha⟩
  · obtain ⟨blk₀, hb₀, rfl⟩ := hbk b blk hb
    exact h.minv.died b blk₀ hb₀ ha
  · obtain ⟨pl, hc⟩ := h.minv.consistent
    refine ⟨pl, fun b blk hb => ?_, fun b b' blk blk' hne hb hb' ho ho' => ?_, hc.2.2⟩
    · obtain ⟨blk₀, hb₀, rfl⟩ := hbk b blk hb
      exact hc.1 b blk₀ hb₀
    · obtain ⟨blk₀, hb₀, rfl⟩ := hbk b blk hb
      obtain ⟨blk₀', hb₀', rfl⟩ := hbk b' blk' hb'
      exact hc.2.1 b b' blk₀ blk₀' hne hb₀ hb₀' ho ho'
  · obtain ⟨blk₀, hb₀, rfl⟩ := hbk b blk hb
    exact h.clocked b blk₀ d hb₀ hd
  · obtain ⟨blk₀, hb₀, rfl⟩ := hbk b blk hb
    exact h.exposed b blk₀ hb₀ hx
  · obtain ⟨blk₀, hb₀, rfl⟩ := hbk b blk hb
    obtain ⟨p₀, hw₀, e⟩ := litBlk_wholePtr hw
    have hp₀ : PtrBlock p₀ b₀ := by
      rcases e with rfl | rfl
      · exact hp
      · exact ptrBlock_litPtr hp
    exact hlift b₀ (fun blk => blk.shared = true) (h.words b blk₀ i p₀ hb₀ hs hi hw₀ b₀ hp₀) fun _ h => h
  · obtain ⟨blk₀, hb₀, rfl⟩ := hbk b blk hb
    obtain ⟨p₀, e₀, e⟩ := litBlk_frag hc
    have hp₀ : PtrBlock p₀ b₀ := by
      rcases e with rfl | rfl
      · exact hp
      · exact ptrBlock_litPtr hp
    exact hlift b₀ (fun blk => blk.shared = true ∧ blk.addr.isSome = true)
      (h.frags b blk₀ i p₀ k hb₀ ho hs hi e₀ b₀ hp₀) fun _ h => h

/-! ### The slots made literal -/

/-- A slot's value with its pointer made literal. -/
def litSV (Kc : List Nat) (M : Mem) : SV → SV
  | .ptr q => .ptr (litPtr Kc M q)
  | v => v

/-- A slot with its pointer made literal. -/
def litSlot (Kc : List Nat) (M : Mem) (s : Slot) : Slot := { s with v := litSV Kc M s.v }

/-- **The scopes with their slots' pointers made literal.** -/
def litS (Kc : List Nat) (M : Mem) (S : List Scope) : List Scope :=
  S.map fun sc => { sc with σ := sc.σ.map (litSlot Kc M) }

theorem flat_litS (M : Mem) (S : List Scope) : flat (litS Kc M S) = (flat S).map (litSlot Kc M) := by
  simp [flat, litS, List.flatMap, List.map_flatten, Function.comp_def]

theorem bounds_litS (M : Mem) (S : List Scope) : bounds (litS Kc M S) = bounds S := by
  simp [bounds, litS, Function.comp_def]

theorem intsOf_map_congr {f g : Nat → AByte}
    (h : ∀ i, f i = g i ∨ ((∃ p k, f i = .frag p k) ∧ ∃ p k, g i = .frag p k)) :
    ∀ l : List Nat, intsOf (l.map f) = intsOf (l.map g)
  | [] => rfl
  | i :: l => by
    rcases h i with e | ⟨⟨p, k, hf⟩, ⟨q, k', hg⟩⟩
    · simp only [List.map_cons, e]
      generalize g i = a
      cases a <;> simp only [intsOf, intsOf_map_congr h l]
    · simp only [List.map_cons, hf, hg, intsOf]

/-- A literal block holds the block's integer bytes. -/
theorem intsOf_litBlk {M : Mem} (blk : Block) (off n : Nat) :
    intsOf (getBytes (litBlk Kc M blk) off n) = intsOf (getBytes blk off n) := by
  refine intsOf_map_congr (fun i => ?_) _
  rcases litAt_cases (Kc := Kc) (m := M) blk (off + i) with e | ⟨p, k, e₁, e₂, -⟩
  · exact .inl e
  · exact .inr ⟨⟨_, _, e₂⟩, ⟨_, _, e₁⟩⟩

/-- **A pointer cell in the view**: the pointer made literal. -/
theorem ptrCellAt_viewMem {M : Mem} {b : BlockId} {off al : Nat} {q : Ptr} (h : ptrCellAt M b off al = some q) :
    ptrCellAt (viewMem Kc M) b off al = some (litPtr Kc M q) := by
  unfold ptrCellAt at h ⊢
  simp only [viewMem_blocks]
  cases hb : M.blocks b with
  | none => rw [hb] at h; cases h
  | some blk =>
    rw [hb] at h
    dsimp only at h ⊢
    split at h
    · rename_i hr
      have hw : ReadableW blk off := fun i hi => ⟨hr.2.1, hr.2.2.1, by have := hr.2.2.2.1; omega⟩
      simp only [Option.map_some, show ReadOK (litBlk Kc M blk) off 8 al from hr, ↓reduceIte]
      rw [getBytes_litBlk_whole hw h, wholePtr_frags]
    · cases h

/-- **An integer cell in the view** holds the same integer. -/
theorem cellVal_viewMem (M : Mem) (b : BlockId) (n : Nat) (sg : Bool) (al : Nat) :
    cellVal (viewMem Kc M) b n sg al = cellVal M b n sg al := by
  unfold cellVal
  simp only [viewMem_blocks]
  cases M.blocks b with
  | none => rfl
  | some blk =>
    simp only [Option.map_some]
    rw [intsOf_litBlk]
    rfl

/-- **An integer read in the view** reads the same integer. -/
theorem cellValAt_viewMem (M : Mem) (b : BlockId) (off n : Nat) (sg : Bool) (al : Nat) :
    cellValAt (viewMem Kc M) b off n sg al = cellValAt M b off n sg al := by
  unfold cellValAt
  simp only [viewMem_blocks]
  cases M.blocks b with
  | none => rfl
  | some blk =>
    simp only [Option.map_some]
    rw [intsOf_litBlk]
    rfl

theorem cellAt_viewMem {M : Mem} {b : BlockId} {n al : Nat} (h : CellAt M b n al) : CellAt (viewMem Kc M) b n al := by
  obtain ⟨blk, hb, hc⟩ := h
  exact ⟨litBlk Kc M blk, by simp [hb], hc⟩

theorem slotAt_viewMem {M : Mem} {b : BlockId} {off n al : Nat} (h : SlotAt M b off n al) :
    SlotAt (viewMem Kc M) b off n al := by
  obtain ⟨blk, hb, hc⟩ := h
  exact ⟨litBlk Kc M blk, by simp [hb], hc⟩

/-- **A slot holds in the view**, its pointer made literal. -/
theorem svOK_viewMem {M : Mem} {b : BlockId} {l : Lay} {v : SV} (h : SVOK M b l v) :
    SVOK (viewMem Kc M) b l (litSV Kc M v) := by
  cases l <;> cases v <;> simp only [SVOK, litSV] at h ⊢
  · exact ⟨cellAt_viewMem h.1, by rw [cellVal_viewMem]; exact h.2⟩
  · exact cellAt_viewMem h
  · exact ⟨ptrCellAt_viewMem h.1, slotAt_viewMem h.2⟩
  · exact slotAt_viewMem h
  · exact cellAt_viewMem h

/-- **A slot of the frame holds in the view**, its pointer made literal. -/
theorem slotOK_viewMem {L : Linked} {A : Act} {M : Mem} {s : Slot} (h : SlotOK L A M s) :
    SlotOK L A (viewMem Kc M) (litSlot Kc M s) :=
  ⟨h.loc, h.vol, svOK_viewMem h.val⟩

theorem lookL_litSlot (M : Mem) (σ : List Slot) (x : String) :
    lookL (σ.map (litSlot Kc M)) x = (lookL σ x).map (litSlot Kc M) := by
  simp only [lookL, List.find?_map]
  rfl

/-- The view's slot named `x` is the real one's, made literal. -/
theorem look_litS (M : Mem) (S : List Scope) (x : String) : look (litS Kc M S) x = (look S x).map (litSlot Kc M) := by
  simp only [look, flat_litS, lookL_litSlot]

/-! ### The frame in the view -/

/-- **V1: the frame in the view** (module documentation): the real frame
at re-entry gives the view's, over the view memory, its slots' pointers
made literal, its entry memory the view's `rMem`. -/
theorem FrB.view {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
    (hF : FrB heap L m₀ A S M) :
    FrB heap L (rMem (viewMem Kc M) m₀) A (litS Kc M S) (viewMem Kc M) := by
  have hch := chainB_rMem (N := viewMem Kc M) hF.base.chain
  rw [rMem_viewMem] at hch
  refine ⟨⟨memOK_viewMem hF.base.ok, by rw [bounds_litS]; exact hch, ?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    rw [flat_litS, List.mem_map] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := hs
    exact slotOK_viewMem (hF.base.slots s₀ hs₀)
  · intro s hs
    rw [flat_litS, List.mem_map] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := hs
    rw [bounds_litS]
    exact hF.base.live s₀ hs₀
  · rw [flat_litS, List.map_map]
    exact hF.base.nodup
  · intro sc hsc x hx
    simp only [litS, List.mem_map] at hsc
    obtain ⟨sc₀, hsc₀, rfl⟩ := hsc
    simp only [List.mem_map] at hx
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    exact hF.within sc₀ hsc₀ x₀ hx₀

end

end VerifiedCC.Logic.VCG
