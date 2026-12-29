/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapPtr

/-!
# The memory across accesses through pointers that may be ambiguous

An access through a pointer `q` with `PtrTo m q b off` (`HeapPtr.lean`)
commits `q`'s class to `b` (`Mem.commit q true`). It writes no block, and
it records no choice other than `true`. `HeapFrame m M X` says exactly
this of a change of memory. The blocks outside `X` are as they were, and
every block keeps its liveness and size. The ambiguity classes are the
same (`ambRep`), and a choice is either kept or newly made `true`.

* `PtrTo.heapFrame`: such a change keeps every `PtrTo` short of one past
  the end of its block (`off < blockSize b`). A choice made `true` reads
  an ambiguity `.amb b₁ b₂` as `b₂`, which is its block in the second
  disjunct of `PtrTo`, and also what memory read it as with `b₁` dead.
  Only one past the end of `b₁` (`b₂` dead) can move.
* `PtrToAt.heapFrame`, `PtrTosAt.heapFrame`: the same for pointer cells,
  one at a time or for a whole list of them, the cells not in `X`.
* `HeapFrame.commit`, `.setMem`, `.bumpAmb`, `.observe`, `.trans`:
  commits, stores, new ambiguity identifiers, observations and their
  sequences.
-/
open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem LeanCFrontend LeanCFrontend.Ast

namespace VerifiedCC.Logic.VCG

/-- **`M` is `m` with only the blocks `X` written and choices only made
`true`** (module documentation). -/
structure HeapFrame (m M : Mem) (X : List BlockId) : Prop where
  blocks : ∀ b, b ∉ X → M.blocks b = m.blocks b
  alive : ∀ b, M.aliveB b = m.aliveB b
  size : ∀ b, M.blockSize b = m.blockSize b
  rep : M.ambRep = m.ambRep
  choice : ∀ i, M.choiceOf i = m.choiceOf i ∨ (m.choiceOf i = none ∧ M.choiceOf i = some true)

namespace HeapFrame
variable {m m₁ m₂ m₃ M : Mem} {X Y : List BlockId}

theorem refl (m : Mem) : HeapFrame m m [] :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => .inl rfl⟩

theorem mono (h : HeapFrame m M X) (hXY : ∀ b, b ∈ X → b ∈ Y) : HeapFrame m M Y :=
  { h with blocks := fun b hb => h.blocks b fun hx => hb (hXY b hx) }

theorem trans (h₁ : HeapFrame m₁ m₂ X) (h₂ : HeapFrame m₂ m₃ Y) : HeapFrame m₁ m₃ (X ++ Y) where
  blocks b hb := by
    simp only [List.mem_append, not_or] at hb
    rw [h₂.blocks b hb.2, h₁.blocks b hb.1]
  alive b := by rw [h₂.alive, h₁.alive]
  size b := by rw [h₂.size, h₁.size]
  rep := by rw [h₂.rep, h₁.rep]
  choice i := by
    rcases h₁.choice i with e₁ | ⟨n₁, t₁⟩ <;> rcases h₂.choice i with e₂ | ⟨n₂, t₂⟩
    · exact .inl (e₂.trans e₁)
    · exact .inr ⟨by rw [← e₁]; exact n₂, t₂⟩
    · exact .inr ⟨n₁, by rw [e₂]; exact t₁⟩
    · rw [t₁] at n₂; cases n₂

/-- The same as `trans`, with the written blocks stated at once. -/
theorem trans' (h₁ : HeapFrame m₁ m₂ X) (h₂ : HeapFrame m₂ m₃ Y) {Z : List BlockId}
    (hZ : ∀ b, b ∈ X ∨ b ∈ Y → b ∈ Z) : HeapFrame m₁ m₃ Z :=
  (h₁.trans h₂).mono fun b hb => hZ b (List.mem_append.mp hb)

/-- A `true` commit of any pointer. -/
theorem commit (m : Mem) (p : Ptr) : HeapFrame m (m.commit p true) [] where
  blocks _ _ := by rw [PtrTo.commit_blocks]
  alive b := PtrTo.commit_aliveB m p true b
  size b := PtrTo.commit_blockSize m p true b
  rep := by cases p <;> simp only [Mem.commit] <;> (try split) <;> rfl
  choice i := by
    cases p with
    | amb b₁ b₂ j s =>
      simp only [Mem.commit]
      split
      · rename_i hj
        by_cases hr : m.ambRep i = m.ambRep j
        · right
          simp only [Mem.choiceOf] at hj ⊢
          rw [hr]; exact ⟨hj, by simp⟩
        · left; simp [Mem.choiceOf, hr]
      · exact .inl rfl
    | _ => exact .inl rfl

/-- A store into `b`, keeping its liveness and size. -/
theorem update {b : BlockId} {blk blk' : Block} (hb : M.blocks b = some blk) (ha : blk'.alive = blk.alive)
    (hs : blk'.size = blk.size) : HeapFrame M (M.update b blk') [b] where
  blocks x hx := by
    simp only [List.mem_singleton] at hx
    simp [Mem.update, hx]
  alive x := by
    by_cases hx : x = b
    · subst hx; simp [Mem.aliveB, Mem.update, hb, ha]
    · simp [Mem.aliveB, Mem.update, hx]
  size x := by
    by_cases hx : x = b
    · subst hx; simp [Mem.blockSize, Mem.update, hb, hs]
    · simp [Mem.blockSize, Mem.update, hx]
  rep := rfl
  choice _ := .inl rfl

/-- The frame of `VerifiedCC.Logic.setMem m b off bs`, a raw byte update
of `b` (no access check): only `b` is written; with no block `b`, `m`
itself. -/
theorem setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    HeapFrame m (VerifiedCC.Logic.setMem m b off bs) [b] := by
  unfold VerifiedCC.Logic.setMem
  split
  · next blk hb => exact update hb rfl rfl
  · exact (refl m).mono nofun

/-- A new ambiguity identifier (`Mem.bumpAmb`) writes nothing. -/
theorem bumpAmb (m : Mem) : HeapFrame m m.bumpAmb [] :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => .inl rfl⟩

/-- An observation (`Mem.observe`) writes nothing. -/
theorem observe (m : Mem) (p q : Ptr) (r : Bool) : HeapFrame m (m.observe p q r) [] :=
  ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl, rfl, fun _ => .inl rfl⟩

theorem aliveB_eq (h : HeapFrame m M X) (b : BlockId) : M.aliveB b = m.aliveB b := h.alive b

theorem choice_some (h : HeapFrame m M X) {i : Nat} {c : Bool} (hc : m.choiceOf i = some c) :
    M.choiceOf i = some c := by
  rcases h.choice i with e | ⟨n, -⟩
  · rw [e, hc]
  · rw [hc] at n; cases n

end HeapFrame

namespace PtrTo
variable {m M : Mem} {X : List BlockId} {q : Ptr} {b : BlockId} {off : Nat}

/-- **A `PtrTo` short of one past the end survives a `HeapFrame`.** -/
theorem heapFrame (hF : HeapFrame m M X) (h : PtrTo m q b off) (hoff : off < m.blockSize b) : PtrTo M q b off := by
  rcases h with h | ⟨rfl, b₁, i, hne, rfl, hci⟩
  · cases q with
    | blk => left; simpa [Mem.norm] using h
    | addr => simp [Mem.norm] at h
    | amb b₁ b₂ i s =>
      left
      simp only [Mem.norm] at h ⊢
      rcases hF.choice i with e | ⟨n, t⟩
      · rw [e, hF.alive b₂, hF.alive b₁]
        rw [hF.size b₁]
        exact h
      · rw [n] at h; rw [t]
        by_cases h₂ : m.aliveB b₂ = true
        · by_cases h₁ : m.aliveB b₁ = true
          · simp [h₁, h₂] at h
          · simp [h₁, h₂] at h; obtain ⟨rfl, rfl, rfl⟩ := h; rfl
        · simp [h₂] at h; obtain ⟨rfl, rfl⟩ := h; exact absurd hoff (Nat.lt_irrefl _)
  · rcases hF.choice i with e | ⟨-, t⟩
    · exact .inr ⟨rfl, b₁, i, hne, rfl, by rw [e]; exact hci⟩
    · left; simp [Mem.norm, t]

end PtrTo

/-- **The choices `M` changed are all in `q`'s class**: every other
choice is as in `m`. A rule's accesses through `q` commit only `q`. -/
def ChoicesFrom (m M : Mem) (q : Ptr) : Prop :=
  ∀ j, M.choiceOf j = m.choiceOf j ∨ ∃ b₁ b₂ i s, q = .amb b₁ b₂ i s ∧ m.ambRep j = m.ambRep i

namespace ChoicesFrom
variable {m₁ m₂ m₃ : Mem} {q : Ptr}

theorem refl (m : Mem) (q : Ptr) : ChoicesFrom m m q := fun _ => .inl rfl

theorem commit (m : Mem) (q : Ptr) (c : Bool) : ChoicesFrom m (m.commit q c) q := by
  intro j
  cases q with
  | amb b₁ b₂ i s =>
    by_cases hr : m.ambRep j = m.ambRep i
    · exact .inr ⟨b₁, b₂, i, s, rfl, hr⟩
    · exact .inl (PtrTo.choiceOf_commit_ne fun _ _ _ _ e => by cases e; exact fun h => hr h.symm)
  | _ => exact .inl rfl

/-- Across two changes, the classes read in the first memory (`rep`
kept by the first). -/
theorem trans (h₁ : ChoicesFrom m₁ m₂ q) (h₂ : ChoicesFrom m₂ m₃ q) (hr : m₂.ambRep = m₁.ambRep) :
    ChoicesFrom m₁ m₃ q := by
  intro j
  rcases h₂ j with e₂ | ⟨b₁, b₂, i, s, hq, hj⟩
  · rcases h₁ j with e₁ | h
    · exact .inl (e₂.trans e₁)
    · exact .inr h
  · exact .inr ⟨b₁, b₂, i, s, hq, by rw [hr] at hj; exact hj⟩

end ChoicesFrom

/-- **A `PtrTo` of a pointer outside `q`'s class survives** at any offset,
one past the end included, when only `q`'s class changed. -/
theorem PtrTo.choicesFrom {m M : Mem} {X : List BlockId} {q r : Ptr} {b : BlockId} {off : Nat}
    (hF : HeapFrame m M X) (hC : ChoicesFrom m M q) (h : PtrTo m r b off)
    (hr : ∀ b₁ b₂ j s, r = .amb b₁ b₂ j s → ∀ b₁' b₂' i s', q = .amb b₁' b₂' i s' → m.ambRep j ≠ m.ambRep i) :
    PtrTo M r b off := by
  refine h.mono ?_ (fun ha => by rw [hF.alive]; exact ha) (hF.size b) ?_
  · intro b₁ b₂ j s hrj
    rcases hC j with e | ⟨b₁', b₂', i, s', hq, hj⟩
    · exact e
    · exact absurd hj (hr b₁ b₂ j s hrj b₁' b₂' i s' hq)
  · intro _ _ _ _ _
    exact ⟨fun h => by rw [hF.alive]; exact h, fun h => by rw [hF.alive]; exact h⟩

/-- **A pointer that is not ambiguous** points where it did, in any
memory. -/
theorem PtrTo.of_notAmb {m M : Mem} {r : Ptr} {b : BlockId} {off : Nat} (h : PtrTo m r b off)
    (hr : ∀ b₁ b₂ j s, r ≠ .amb b₁ b₂ j s) : PtrTo M r b off := by
  rcases h with h | ⟨-, b₁, i, -, e, -⟩
  · left; cases r with
    | amb b₁ b₂ j s => exact absurd rfl (hr b₁ b₂ j s)
    | blk => simpa [Mem.norm] using h
    | addr => simp [Mem.norm] at h
  · exact absurd e (hr _ _ _ _)

/-- **A pointer cell pointing to offset `off` of `b`** (nauty's `PtrToAt`,
WP0 v8): the cell holds some `q` with `PtrTo`. -/
def PtrToAt (m : Mem) (slot : BlockId) (o : Nat) (b : BlockId) (off : Nat) : Prop :=
  ∃ q, ptrCellAt m slot o 8 = some q ∧ PtrTo m q b off

theorem ptrCellAt_eqB {m M : Mem} {x : BlockId} (h : M.blocks x = m.blocks x) (o al : Nat) :
    ptrCellAt M x o al = ptrCellAt m x o al := by
  unfold ptrCellAt; rw [h]

theorem PtrToAt.heapFrame {m M : Mem} {X : List BlockId} {slot : BlockId} {o : Nat} {b : BlockId} {off : Nat}
    (hF : HeapFrame m M X) (h : PtrToAt m slot o b off) (hs : slot ∉ X) (hoff : off < m.blockSize b) :
    PtrToAt M slot o b off := by
  obtain ⟨q, h1, h2⟩ := h
  exact ⟨q, by rw [ptrCellAt_eqB (hF.blocks slot hs)]; exact h1, h2.heapFrame hF hoff⟩

/-- **A cell holding a literal block pointer** points there in any
`HeapFrame` that keeps the cell, one past the end included (`worktop`). -/
theorem PtrToAt.of_blkCell {m M : Mem} {X : List BlockId} {slot : BlockId} {o : Nat} {b : BlockId} {off : Nat}
    (hF : HeapFrame m M X) (hc : ptrCellAt m slot o 8 = some (.blk b off .whole)) (hs : slot ∉ X) :
    PtrToAt M slot o b off :=
  ⟨_, by rw [ptrCellAt_eqB (hF.blocks slot hs)]; exact hc, PtrTo.blk b off⟩

/-- A pointer cell outside `q`'s class, at any offset. -/
theorem PtrToAt.choicesFrom {m M : Mem} {X : List BlockId} {q : Ptr} {slot : BlockId} {o : Nat} {b : BlockId}
    {off : Nat} (hF : HeapFrame m M X) (hC : ChoicesFrom m M q) {r : Ptr} (hc : ptrCellAt m slot o 8 = some r)
    (h : PtrTo m r b off) (hs : slot ∉ X)
    (hr : ∀ b₁ b₂ j s, r = .amb b₁ b₂ j s → ∀ b₁' b₂' i s', q = .amb b₁' b₂' i s' → m.ambRep j ≠ m.ambRep i) :
    PtrToAt M slot o b off :=
  ⟨r, by rw [ptrCellAt_eqB (hF.blocks slot hs)]; exact hc, h.choicesFrom hF hC hr⟩

/-- **Pointer cells en masse**: for each `(slot, o, b, off)` of `l`, the
cell at offset `o` of `slot` points to offset `off` of `b`, short of
one past its end. -/
def PtrTosAt (m : Mem) (l : List (BlockId × Nat × BlockId × Nat)) : Prop :=
  ∀ t ∈ l, PtrToAt m t.1 t.2.1 t.2.2.1 t.2.2.2 ∧ t.2.2.2 < m.blockSize t.2.2.1

namespace PtrTosAt
variable {m M : Mem} {X : List BlockId} {l : List (BlockId × Nat × BlockId × Nat)}

theorem heapFrame (hF : HeapFrame m M X) (h : PtrTosAt m l) (hx : ∀ t ∈ l, t.1 ∉ X) : PtrTosAt M l :=
  fun t ht => ⟨(h t ht).1.heapFrame hF (hx t ht) (h t ht).2, by rw [hF.size]; exact (h t ht).2⟩

theorem get (h : PtrTosAt m l) {slot : BlockId} {o : Nat} {b : BlockId} {off : Nat} (ht : (slot, o, b, off) ∈ l) :
    PtrToAt m slot o b off := (h _ ht).1

theorem nil (m : Mem) : PtrTosAt m [] := fun _ h => by cases h

theorem cons {t : BlockId × Nat × BlockId × Nat} (h₁ : PtrToAt m t.1 t.2.1 t.2.2.1 t.2.2.2)
    (h₂ : t.2.2.2 < m.blockSize t.2.2.1) (h : PtrTosAt m l) : PtrTosAt m (t :: l) := by
  intro u hu
  rcases List.mem_cons.mp hu with rfl | hu
  · exact ⟨h₁, h₂⟩
  · exact h u hu

end PtrTosAt

end VerifiedCC.Logic.VCG
