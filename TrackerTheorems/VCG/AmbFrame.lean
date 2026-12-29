/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Frame
import TrackerTheorems.VCG.AmbSegEntry
import TrackerTheorems.VCG.AmbPost

/-!
# The frame across a segment's view

A body proved with the frame rules (`FrB`) enters the view at a segment
(`seg_simR`, `reach_seg`) and comes back to real mode at its end. The
frame is carried across in two steps.

* **Into the view** (`FrB.view`): the real frame `FrB heap L m₀ A S M`
  gives the view's frame over `viewMem Kc M`. Its slots are `S` with
  every pointer value made literal (`litS`), and its entry memory is
  `rMem (viewMem Kc M) m₀`.
* **Back from the view** (`FrB.back`, and `frB_of_seg` at `reach_seg`'s
  end): the real frame at the segment's end is built from the view's
  frame there, through `rMem`, not from the real frame at re-entry. Its
  slots hold what the real memory holds (`realS`: a pointer slot the real
  cell's pointer, related to the view's), and its memory is sound
  (`memOK_of_view`).

`rMem N X` is `X`'s blocks with `N`'s contents, and `N`'s choices,
classes and constraints. A chain of frames (`ChainB`) between memories
is one between their `rMem N` (`chainB_rMem`). Its links compare old
blocks whole (`Keeps.old`, `KeepsH.old`, `Pushed.old`), contents
included, and `rMem N` gives a block the same contents at both ends of a
link, `N`'s; the other parts its links compare (choices, classes,
constraints) are `N`'s at both ends too. When `N` differs from `X` only in contents,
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
The real frame at the segment's end is not mapped from the real frame at
re-entry: `MRel` relates the real and view memories at one point of the
run (their blocks' bytes and attributes, choices, constraints and
classes, the rest equal), and says nothing of how the real memory at the
segment's end came from the one at re-entry.

**The real memory sound at the end** (`memOK_of_view`) comes from the
view's (`MemOK V`) and `MRel`, with no invariant of the real run of its
own. The blocks' attributes are the view's. A real pointer fragment is
the view's or of an ambiguity whose candidates are exposed (`Adj`). An
ambiguity the real memory holds in its bytes is related as a pointer
(`PRel`, so issued, of the ghost's candidates, adjacent). The spike
assumed `MRel` as it was would give the rest. It does not: `MRel.cons`
relates a real constraint to the view's only up to its locations
(`LocRel`), and says nothing of an ambiguity a real constraint or a
recorded external call's argument holds. A comparison of a real pointer
records the first kind; the second comes from calls before the segment
(the fragment makes none). So `MRel` carries that too. `MRel.held`: an
ambiguity of a constraint other than one with null found unequal
(`PlaceCon.AmbNull`), or of a recorded argument, is related as a pointer
would be, `Adj` included for a class of `K`; at entry from `EAmbFresh`
and `EAdj`, as a pointer held in memory is. `MRel.consBelow`: both
candidate identifiers of an ambiguity of any constraint, one with null
included, are below `next`; at entry from `MemOK`'s `ConsBelow`. Both
are kept by every step of the fragment.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Logic VerifiedCC.Sem TrackerTheorems.Run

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

attribute [local simp] viewMem_blocks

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

/-- Every ambiguity the view memory holds (`Mem.AmbAt`), the real one holds. -/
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
  exact ⟨litBlk Kc M blk, by simp [hb], rfl, fun _ h => h, id⟩

/-- **The view memory is sound** (`MemOK`). -/
theorem memOK_viewMem {M : Mem} (h : MemOK M) (hKc : ∀ i ∈ Kc, i < M.ambNext) : MemOK (viewMem Kc M) := by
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
      fun b₁ b₂ j b₁' b₂' j' ha ha' e => h.ambFresh.pairs _ _ _ _ _ _ (ambAt_viewMem ha) (ambAt_viewMem ha') e,
      fun k hk => ?_⟩,
    h.ambAdj.sub (keepsAddr_viewMem M) fun _ _ _ ha => ambAt_viewMem ha, fun b blk hb ha ho hx => ?_⟩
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
  · -- an identifier not yet issued is of no class of `Kc`, so keeps its choice
    have hn : ¬ (Kc.any fun i => decide (M.ambRep k = M.ambRep i)) = true := by
      simp only [List.any_eq_true, decide_eq_true_eq, not_exists, not_and]
      intro i hi e
      exact h.ambFresh.rep k hk i (Nat.ne_of_lt (Nat.lt_of_lt_of_le (hKc i hi) hk)) e.symm
    have := h.ambFresh.choice k hk
    simp only [Mem.choiceOf, viewMem] at this ⊢
    rw [if_neg hn]; exact this
  · obtain ⟨blk₀, hb₀, rfl⟩ := hbk b blk hb
    exact h.noEmptyExposed b blk₀ hb₀ ha ho hx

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

/-- A literal block holds the block's integer bytes. -/
theorem intsOf_litBlk {M : Mem} (blk : Block) (off n : Nat) :
    intsOf (getBytes (litBlk Kc M blk) off n) = intsOf (getBytes blk off n) :=
  intsOf_map_congr _ fun _ _ _ => litAt_int

/-- **A pointer cell in the view**: the pointer made literal. -/
theorem ptrCellAt_viewMem_some {M : Mem} {b : BlockId} {off al : Nat} {q : Ptr} (h : ptrCellAt M b off al = some q) :
    ptrCellAt (viewMem Kc M) b off al = some (litPtr Kc M q) := by
  rw [ptrCellAt_viewMem, h]; rfl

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
  · exact ⟨ptrCellAt_viewMem_some h.1, slotAt_viewMem h.2⟩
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
made literal, its entry memory the view's `rMem`. The classes `Kc` are of
identifiers already issued. -/
theorem FrB.view {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}
    (hF : FrB heap L m₀ A S M) (hKc : ∀ i ∈ Kc, i < M.ambNext) :
    FrB heap L (rMem (viewMem Kc M) m₀) A (litS Kc M S) (viewMem Kc M) := by
  have hch := chainB_rMem (N := viewMem Kc M) hF.base.chain
  rw [rMem_viewMem] at hch
  refine ⟨⟨memOK_viewMem hF.base.ok hKc, by rw [bounds_litS]; exact hch, ?_, ?_, ?_⟩, ?_⟩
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

/-! ### Back from the view -/

section
variable {K : KG} {M V : Mem}

/-- **The real memory is its view's `rMem`**: the view's blocks are the
real ones but for their bytes (`MRel.blocks`), the rest the same
(`MRel.rest`). -/
theorem rMem_of_mRel (h : MRel K M V) : rMem M V = M := by
  have e := h.rest
  have hb : (fun b => (V.blocks b).map (cOf M b)) = M.blocks := by
    funext x
    rcases h.blocks x with ⟨h1, h2⟩ | ⟨blk, blkv, h1, h2, cs, rfl, -⟩
    · rw [h1, h2]; rfl
    · rw [h1, h2]; simp only [Option.map_some, cOf, h1]
  simp only [rMem]; rw [hb]; exact e

/-- A slot's value as the real memory holds it: a pointer slot's the
real cell's pointer, any other as it is. -/
def realSV (M : Mem) (b : BlockId) : SV → SV
  | .ptr _ => match ptrCellAt M b 0 8 with
    | some q => .ptr q
    | none => .undef
  | v => v

/-- A slot with its value as the real memory holds it. -/
def realSlot (M : Mem) (s : Slot) : Slot := { s with v := realSV M s.b s.v }

/-- **The scopes with their slots' values as the real memory holds them.** -/
def realS (M : Mem) (S : List Scope) : List Scope :=
  S.map fun sc => { sc with σ := sc.σ.map (realSlot M) }

theorem flat_realS (S : List Scope) : flat (realS M S) = (flat S).map (realSlot M) := by
  simp [flat, realS, List.flatMap, List.map_flatten, Function.comp_def]

theorem bounds_realS (S : List Scope) : bounds (realS M S) = bounds S := by
  simp [bounds, realS, Function.comp_def]

theorem lookL_realSlot (σ : List Slot) (x : String) :
    lookL (σ.map (realSlot M)) x = (lookL σ x).map (realSlot M) := by
  simp only [lookL, List.find?_map]
  rfl

/-- The real slot named `x` is the view's, its value as the real memory holds it. -/
theorem look_realS (S : List Scope) (x : String) : look (realS M S) x = (look S x).map (realSlot M) := by
  simp only [look, flat_realS, lookL_realSlot]

theorem cellAt_of_view (h : MRel K M V) {b : BlockId} {n al : Nat} (hv : CellAt V b n al) : CellAt M b n al := by
  obtain ⟨blkv, hb, hc⟩ := hv
  obtain ⟨blk, hm, e⟩ := h.blocks_of_view hb
  rw [e] at hc
  exact ⟨blk, hm, hc⟩

theorem slotAt_of_view (h : MRel K M V) {b : BlockId} {off n al : Nat} (hv : SlotAt V b off n al) :
    SlotAt M b off n al := by
  obtain ⟨blkv, hb, hc⟩ := hv
  obtain ⟨blk, hm, e⟩ := h.blocks_of_view hb
  rw [e] at hc
  exact ⟨blk, hm, hc⟩

/-- **A view's slot holds in the real memory**, its value as the real
memory holds it. -/
theorem svOK_of_view (h : MRel K M V) {b : BlockId} {l : Lay} {v : SV} (hv : SVOK V b l v) :
    SVOK M b l (realSV M b v) := by
  cases l <;> cases v <;> simp only [SVOK, realSV] at hv ⊢
  · exact ⟨cellAt_of_view h hv.1, h.cellVal_of_view hv.2⟩
  · exact cellAt_of_view h hv
  · obtain ⟨q', e, -⟩ := h.ptrCellAt_of_view hv.1
    simp only [e]
    exact ⟨by simp, slotAt_of_view h hv.2⟩
  · exact slotAt_of_view h hv
  · exact cellAt_of_view h hv

/-- **A view's pointer slot's pointer is related to the real one's.** -/
theorem realSV_ptr (h : MRel K M V) {b : BlockId} {q : Ptr} (hv : ptrCellAt V b 0 8 = some q) :
    ∃ q', realSV M b (.ptr q) = .ptr q' ∧ ptrCellAt M b 0 8 = some q' ∧ PRel K M q' q := by
  obtain ⟨q', e, hp⟩ := h.ptrCellAt_of_view hv
  exact ⟨q', by simp only [realSV, e], e, hp⟩

theorem slotOK_of_view {L : Linked} {A : Act} (h : MRel K M V) {s : Slot} (hs : SlotOK L A V s) :
    SlotOK L A M (realSlot M s) :=
  ⟨hs.loc, hs.vol, svOK_of_view h hs.val⟩

/-! ### The real memory sound, from the view's -/

theorem ConsRel.mem : ∀ {cs csv : List PlaceCon}, ConsRel cs csv → ∀ {c}, c ∈ cs → ∃ cv ∈ csv, ConRel c cv
  | _, _, .nil, _, hc => by cases hc
  | _, _, .cons hr hs, _, hc => by
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨_, List.mem_cons_self .., hr⟩
    · obtain ⟨cv, hcv, h⟩ := hs.mem hc
      exact ⟨cv, List.mem_cons_of_mem _ hcv, h⟩

/-- A real pointer fragment: the view's byte, or a fragment of an
ambiguity whose candidates are `Adj`. -/
theorem ByteRelAt.frag_view {blk : Block} {cs : Nat → AByte} {j : Nat} {p : Ptr} {k : Nat}
    (h : ByteRelAt K M blk cs j) (hc : blk.contents j = .frag p k) :
    cs j = .frag p k ∨ ∃ b₁ b₂ i s, p = .amb b₁ b₂ i s ∧ Adj M b₁ b₂ := by
  rcases h with (⟨e, hn⟩ | ⟨p', pv, k', e₁, e₂, hp⟩) | ⟨-, e⟩
  · exact absurd hc (hn p k)
  · rw [hc] at e₁; obtain ⟨rfl, rfl⟩ := AByte.frag.inj e₁
    rcases hp with ⟨rfl, -⟩ | ⟨b₁, b₂, i, s, rfl, -, -, ha, -⟩
    · exact .inl e₂
    · exact .inr ⟨b₁, b₂, i, s, rfl, ha⟩
  · exact .inl (e.symm.trans hc)

/-- **An ambiguity the real memory holds is related as a pointer.** -/
theorem MRel.ambAt_prel (h : MRel K M V) {b₁ b₂ : BlockId} {j : Nat} (ha : M.AmbAt b₁ b₂ j) :
    ∃ s pv, PRel K M (.amb b₁ b₂ j s) pv := by
  rcases ha with ⟨b, blk, i, s, k, hb, hal, ho, hi, hc⟩ | hc | he
  · obtain ⟨cs, -, hcs, -⟩ := h.blocks_some hb
    rcases hcs i with (⟨e, hn⟩ | ⟨p', pv, k', e₁, -, hp⟩) | ⟨hr, -⟩
    · exact absurd hc (hn _ _)
    · rw [hc] at e₁; obtain ⟨rfl, rfl⟩ := AByte.frag.inj e₁
      exact ⟨s, pv, hp⟩
    · exact absurd ⟨hal, ho, hi⟩ hr
  · exact ⟨.whole, h.held b₁ b₂ j .whole (.inl hc)⟩
  · exact ⟨.whole, h.held b₁ b₂ j .whole (.inr he)⟩

theorem PRel.amb_pairOK {b₁ b₂ : BlockId} {j : Nat} {s : PtrSub} {pv : Ptr} (h : PRel K M (.amb b₁ b₂ j s) pv) :
    j < M.ambNext ∧ K.pair j = (b₁, b₂) ∧ AdjP M b₁ b₂ :=
  h.pairOK _ _ _ _ rfl

/-- **V2: the real memory is sound** at the segment's end, from the
view's (`MemOK V`) and the two related (`MRel`). -/
theorem memOK_of_view (h : MRel K M V) (hV : MemOK V) : MemOK M := by
  -- the attributes of blocks are the view's
  have hto : ∀ {b blk}, M.blocks b = some blk → ∃ cs, V.blocks b = some { blk with contents := cs } :=
    fun hb => h.blocks_to_view hb
  have hof : ∀ {b blkv}, V.blocks b = some blkv → ∃ blk, M.blocks b = some blk ∧ blkv = { blk with contents := blkv.contents } :=
    fun hb => h.blocks_of_view hb
  have hexp : ExposedShared M := fun b blk hb hx => by
    obtain ⟨cs, hv⟩ := hto hb
    exact hV.exposed b { blk with contents := cs } hv hx
  -- a block the view's memory has shared (with an address) the real one has too
  have hsh : ∀ {b₀} (P : Block → Prop), (∀ blk cs, P { blk with contents := cs } → P blk) →
      (∃ blk₀, V.blocks b₀ = some blk₀ ∧ P blk₀) → ∃ blk₀, M.blocks b₀ = some blk₀ ∧ P blk₀ := by
    intro b₀ P hP ⟨blkv, hv, hp⟩
    obtain ⟨blk, hb, e⟩ := hof hv
    rw [e] at hp
    exact ⟨blk, hb, hP _ _ hp⟩
  -- the candidates of an `Adj` pair are shared, with addresses
  have hadj : ∀ {b₁ b₂ b₀}, Adj M b₁ b₂ → (b₀ = b₁ ∨ b₀ = b₂) →
      ∃ blk₀, M.blocks b₀ = some blk₀ ∧ blk₀.shared = true ∧ blk₀.addr.isSome = true := by
    rintro b₁ b₂ b₀ ⟨-, blk₁, blk₂, a₁, h₁, h₂, ha₁, hx₁, ha₂, hx₂, -⟩ e
    rcases e with rfl | rfl
    · exact ⟨blk₁, h₁, hexp _ _ h₁ hx₁, by simp [ha₁]⟩
    · exact ⟨blk₂, h₂, hexp _ _ h₂ hx₂, by simp [ha₂]⟩
  have hamb : ∀ {p b₀}, PtrBlock p b₀ → ∀ {b₁ b₂ i s}, p = .amb b₁ b₂ i s → b₀ = b₁ ∨ b₀ = b₂ := by
    intro p b₀ hp b₁ b₂ i s e
    subst e
    rcases hp with ⟨_, _, e⟩ | ⟨_, _, _, _, e, hb⟩
    · cases e
    · cases e; exact hb
  refine ⟨⟨h.bounded, fun b blk hb ha => ?_, ?_⟩, fun b blk d hb hd => ?_, fun c hc => ?_, hexp,
    fun b blk i p hb hs hi hw b₀ hp => ?_, fun b blk i p k hb ho hs hi hc b₀ hp => ?_,
    ⟨h.repFresh, fun b₁ b₂ j ha => ?_, fun b₁ b₂ j b₁' b₂' j' ha ha' e => ?_, fun k hk => ?_⟩, fun b₁ b₂ j ha => ?_,
    fun b blk hb ha ho hx => ?_⟩
  · obtain ⟨cs, hv⟩ := hto hb
    exact hV.minv.died b { blk with contents := cs } hv ha
  · obtain ⟨pl, hc⟩ := hV.minv.consistent
    exact ⟨pl, (h.consistent_iff pl).mpr hc⟩
  · obtain ⟨cs, hv⟩ := hto hb
    have := hV.clocked b { blk with contents := cs } d hv hd
    rwa [h.clock] at this
  · -- a constraint's locations: the view's, or ambiguities whose candidate identifiers are below `next`
    obtain ⟨cv, hcv, hp, hq, -⟩ := h.cons.mem hc
    have hcb := hV.cons cv hcv
    rw [h.next] at hcb
    have hloc : ∀ l lv, LocRel l lv → PtrBelow M.next lv →
        (∀ b₁ b₂ i, l = .amb b₁ b₂ i → b₁ < M.next ∧ b₂ < M.next) → PtrBelow M.next l := by
      intro l lv hr hb ha
      rcases hr with rfl | ⟨b₁, b₂, i, rfl, -⟩
      · exact hb
      · exact ha b₁ b₂ i rfl
    exact ⟨hloc _ _ hp hcb.1 fun b₁ b₂ i e => h.consBelow c hc b₁ b₂ i (.inl e),
      hloc _ _ hq hcb.2 fun b₁ b₂ i e => h.consBelow c hc b₁ b₂ i (.inr e)⟩
  · -- a whole pointer of a shared block: the view's, or of an `Adj` pair
    obtain ⟨cs, hv, hcs, -⟩ := h.blocks_some hb
    by_cases hall : ∀ k, k < 8 → cs (i + k) = .frag p k
    · have hg : getBytes { blk with contents := cs } i 8 = getBytes blk i 8 := by
        simp only [getBytes]
        apply List.map_congr_left
        intro k hk
        rw [hall k (List.mem_range.mp hk), wholePtr_getBytes hw (List.mem_range.mp hk)]
      have hw' : wholePtr (getBytes { blk with contents := cs } i 8) = some p := by rw [hg]; exact hw
      exact hsh (fun blk => blk.shared = true) (fun _ _ h => h) (hV.words b { blk with contents := cs } i p hv hs hi hw' b₀ hp)
    · obtain ⟨k, hk'⟩ := Classical.not_forall.mp hall
      have hk : k < 8 := Classical.byContradiction fun h8 => hk' fun h => absurd h h8
      have hne : cs (i + k) ≠ .frag p k := fun e => hk' fun _ => e
      rcases (hcs (i + k)).frag_view (wholePtr_getBytes hw hk) with e | ⟨b₁, b₂, x, s, rfl, ha⟩
      · exact absurd e hne
      · obtain ⟨blk₀, h₀, hs₀, -⟩ := hadj ha (hamb hp rfl)
        exact ⟨blk₀, h₀, hs₀⟩
  · -- a pointer fragment of a shared object: the view's, or of an `Adj` pair
    obtain ⟨cs, hv, hcs, -⟩ := h.blocks_some hb
    rcases (hcs i).frag_view hc with e | ⟨b₁, b₂, x, s, rfl, ha⟩
    · exact hsh (fun blk => blk.shared = true ∧ blk.addr.isSome = true) (fun _ _ h => h)
        (hV.frags b { blk with contents := cs } i p k hv ho hs hi e b₀ hp)
    · exact hadj ha (hamb hp rfl)
  · obtain ⟨s, pv, hp⟩ := h.ambAt_prel ha
    exact hp.amb_pairOK.1
  · obtain ⟨s, pv, hp⟩ := h.ambAt_prel ha
    obtain ⟨s', pv', hp'⟩ := h.ambAt_prel ha'
    have e' := h.classPair j j' hp.amb_pairOK.1 hp'.amb_pairOK.1 e
    rw [hp.amb_pairOK.2.1, hp'.amb_pairOK.2.1] at e'
    exact ⟨(Prod.mk.inj e').1, (Prod.mk.inj e').2⟩
  · -- an identifier not yet issued is of no class of `K`: its choice is the view's
    rw [← h.choice k (h.fresh k hk)]
    exact hV.ambFresh.choice k (by rw [h.ambNext]; exact hk)
  · obtain ⟨s, pv, hp⟩ := h.ambAt_prel ha
    exact hp.amb_pairOK.2.2
  · obtain ⟨cs, hv⟩ := hto hb
    exact hV.noEmptyExposed b { blk with contents := cs } hv ha ho hx

/-- **V2, given the real memory sound: the frame back from the view**
(module documentation). The view's frame at the segment's end gives the
real one, its slots' values as the real memory holds them, its entry
memory the real memory's `rMem`. -/
theorem FrB.of_view {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope}
    (hF : FrB heap L m₀ A S V) (h : MRel K M V) (hok : MemOK M) :
    FrB heap L (rMem M m₀) A (realS M S) M := by
  have hch := chainB_rMem (N := M) hF.base.chain
  rw [rMem_of_mRel h] at hch
  refine ⟨⟨hok, by rw [bounds_realS]; exact hch, ?_, ?_, ?_⟩, ?_⟩
  · intro s hs
    rw [flat_realS, List.mem_map] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := hs
    exact slotOK_of_view h (hF.base.slots s₀ hs₀)
  · intro s hs
    rw [flat_realS, List.mem_map] at hs
    obtain ⟨s₀, hs₀, rfl⟩ := hs
    rw [bounds_realS]
    exact hF.base.live s₀ hs₀
  · rw [flat_realS, List.map_map]
    exact hF.base.nodup
  · intro sc hsc x hx
    simp only [realS, List.mem_map] at hsc
    obtain ⟨sc₀, hsc₀, rfl⟩ := hsc
    simp only [List.mem_map] at hx
    obtain ⟨x₀, hx₀, rfl⟩ := hx
    exact hF.within sc₀ hsc₀ x₀ hx₀

/-- **V2: the frame back from the view** (module documentation): the
view's frame at the segment's end gives the real one, its slots' values
as the real memory holds them, its entry memory the real memory's `rMem`. -/
theorem FrB.back {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope}
    (hF : FrB heap L m₀ A S V) (h : MRel K M V) : FrB heap L (rMem M m₀) A (realS M S) M :=
  hF.of_view h (memOK_of_view h hF.base.ok)

/-- **V2 at a segment's end** (`reach_seg`): a real state whose cut state
is simulated by a view statement state with a frame has the frame back
(`FrB.back`), its memory related to the view's. -/
theorem frB_of_seg {F : VerifiedCC.Proof.Progress.Flags} {L : Linked} {kR : Cont} {heap : Bool} {A : Act}
    {c : State × List Event}
    (h : Lift (TruncR kR) (Lift (SimR F L) fun cv =>
      ∃ st kv stk V m₀ S, cv.1 = .stmt st kv A stk V ∧ FrB heap L m₀ A S V) c) :
    ∃ st k stk M K V m₀ S, c.1 = .stmt st k A stk M ∧ MRel K M V ∧ FrB heap L (rMem M m₀) A (realS M S) M := by
  obtain ⟨c₁, t⟩ := c
  obtain ⟨⟨x, t'⟩, ⟨-, htr⟩, cv, ⟨K, ⟨-, hst⟩, -⟩, st, kv, stk, V, m₀, S, e, hF⟩ := h
  rw [e] at hst
  simp only at htr hst ⊢
  cases hst with
  | stmt hM =>
    cases htr with
    | stmt hc => exact ⟨_, _, _, _, K, V, m₀, S, rfl, hM, FrB.back hF hM⟩
    | same h₁ _ => exact absurd rfl (h₁ _ _ _ _ _)

end

end VerifiedCC.Logic.VCG
