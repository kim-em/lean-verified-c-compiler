/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapAsgCmp
import TrackerTheorems.VCG.AllocNull
import TrackerTheorems.VCG.AmbRedB

/-!
# Relational comparisons of pointers read through heap pointer cells

`a < b` (`<`, `>`, `<=`, `>=`; C17 6.5.8p5) of two pointer operands of
the fragment (`HFrag`), which may read through the pointer cells `E`,
pointing into one common live block of the model in the view (`hview`;
the model compares at block granularity, one past the end included,
not C17 6.5.8p5's array and aggregate cases): the comparison of the
offsets of their literals (`litF`; `condVal`'s `ptrRelVal` of `litC` is
a case). `reach_heap_test` does not take
it: `pureVal` has no value for a pointer comparison. The operands run in
the real memory, their trees related (`RRel`) to the view's; the real
comparison (`Red.ptrRel`) relates the pointers as the memory reads them
(`Mem.norm`, `Mem.SameObj`). A cell's pointer whose class has no choice,
both its blocks alive, reads as the ambiguity itself; against a pointer into its upper block
it is `SameObj.ambSecond` or `secondAmb`, which record the upper block,
a step of the run (`MStep`), and against itself `SameObj.ambSame`.

Two cells' ambiguities with one upper block are asked to be of one class
(`HSameRep`, a provenance condition: nauty's ambiguities all come from
`malloc`, one identifier per call). Of two uncommitted identifiers of
distinct classes with one upper block (two integer-to-pointer
conversions of one address, `Mem.IntToPtr.two`), the real comparison may
link them (`SameObj.ambLink`, `Mem.link`, which rewrites `ambRep`, a
change `HInv` does not allow), or, of two different lower blocks, has no
step (both operands still ambiguous after `Mem.norm`). Of
one class, the link changes nothing (`link_self`), and `MemOK` gives the
one pair (`HSame.of`).

A pointer one past the end of the object (the bound `top` of
`for (p = a; p < top; ++p)`) is an operand like any other: the view's
literal is the real pointer (`LeafRel.refl`), not a cell's literal
(`HCells` asks a cell's offset inside its block).

An ambiguity one past the end of its lower block (`litF`: its class chose
the lower block, or has no choice and its upper block is dead) reads as
that pointer in the run when no run commits its class: a recorded choice
stays (`HeapFrame`), and an uncommitted class that is no cell's stays
uncommitted (`FKeep`, `ChoicesFromL`). An uncommitted ambiguity with its
lower block dead and its upper block alive reads as the start of the
upper block, as a commit would make it. longprune's `bottom` and `top`
at one such endpoint is a provenance the caller supplies (an empty store
over an unambiguous workspace is two copies of its start).

The rules deliver `HInv` and `HCells`, not the choice made.

* `HSameRep`, `HSame`, `litF`, `FKeep`, `PRelH` (`PRelH.of`,
  `PRelH.of_condVal`): the premises. `PRF`: the forms.
* `reach_ptrRelH`; `reach_vcg_iteRelH`, `reach_vcg_whileRelH`, and from
  `condVal`, `reach_vcg_iteRelTo`, `reach_vcg_whileRelTo`.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG

/-! ### Pointers as a real memory reads them -/

theorem isLiveObject_revealMore' {m m₁ : Mem} (h : Mem.RevealMore m m₁) {b : BlockId} :
    m₁.isLiveObject b ↔ m.isLiveObject b := by
  rcases shapeLE_revealMore h b with ⟨h₁, h₂⟩ | ⟨blk₁, blk, h₁, h₂, hle⟩
  · simp [Mem.isLiveObject, h₁, h₂]
  · simp only [Mem.isLiveObject, h₁, h₂, Option.some.injEq, exists_eq_left']
    simp only [hle.2.2.1, Block.isObject, hle.2.2.2.1]

theorem choiceOf_revealMore {m m₁ : Mem} (h : Mem.RevealMore m m₁) (i : Nat) : m₁.choiceOf i = m.choiceOf i := by
  obtain ⟨hc, hr⟩ := choice_revealMore h
  simp [Mem.choiceOf, hc, hr]

/-- **A pointer's literal, as more of `Mem.norm`'s block forms**: an
ambiguity `.amb b₁ b₂ i s` is `.blk b₂ 0 s` if its class chose the upper
block (as `litC`) or has no choice with `b₁` dead and `b₂` alive, and
`.blk b₁ (blockSize b₁)` (one past the end of the lower block) if its
class chose the lower block or has no choice with `b₂` dead. With no
choice and both blocks alive it is the ambiguity itself; every other
pointer is returned unchanged. -/
def litF (m : Mem) : Ptr → Ptr
  | p@(.amb b₁ b₂ i s) => match m.choiceOf i with
    | some true => .blk b₂ 0 s
    | some false => .blk b₁ (m.blockSize b₁) .whole
    | none => if m.aliveB b₂ then (if m.aliveB b₁ then p else .blk b₂ 0 s) else .blk b₁ (m.blockSize b₁) .whole
  | p => p

@[simp] theorem litF_blk (m : Mem) (b off : Nat) (s : PtrSub) : litF m (.blk b off s) = .blk b off s := rfl

theorem litF_of_litC {m : Mem} {p : Ptr} {b o : Nat} {s : PtrSub} (h : litC m p = .blk b o s) :
    litF m p = .blk b o s := by
  rcases litC_eq_blk h with rfl | ⟨b₁, i, rfl, rfl, hc⟩
  · rfl
  · simp [litF, hc]

/-- **A literal `litF` read of an uncommitted ambiguity with a dead upper
block stays**: its class is no cell's, so no run commits it (`HInv`). -/
def FKeep (M : Mem) (E : List HCell) (p : Ptr) : Prop :=
  ∀ b₁ b₂ i s, p = .amb b₁ b₂ i s → M.choiceOf i = none → M.aliveB b₂ = false →
    ∀ c ∈ E, ∀ b₁' b₂' j s', c.q = .amb b₁' b₂' j s' → M.ambRep i ≠ M.ambRep j

theorem FKeep.of_litC {M : Mem} {E : List HCell} {p : Ptr} {b o : Nat} {s : PtrSub}
    (h : litC (hview M E) p = .blk b o s) : FKeep M E p := by
  intro b₁ b₂ i s' hp hc
  rcases litC_eq_blk h with rfl | ⟨_, _, hq, -, hc'⟩
  · cases hp
  · rw [hp] at hq; cases hq
    rw [hview_choiceOf, hc] at hc'; cases hc'

/-- `FKeep` when no cell holds an ambiguity. -/
theorem FKeep.of_noAmb {M : Mem} {E : List HCell} (h : ∀ c ∈ E, ∀ b₁ b₂ j s, c.q ≠ .amb b₁ b₂ j s) (p : Ptr) :
    FKeep M E p := fun _ _ _ _ _ _ _ c hc _ _ _ _ hq => absurd hq (h c hc _ _ _ _)

theorem hview_aliveB (m : Mem) (E : List HCell) (b : BlockId) : (hview m E).aliveB b = m.aliveB b := by
  simp only [Mem.aliveB, hview_blocks]; cases m.blocks b <;> rfl

theorem hview_blockSize (m : Mem) (E : List HCell) (b : BlockId) : (hview m E).blockSize b = m.blockSize b := by
  simp only [Mem.blockSize, hview_blocks]; cases m.blocks b <;> rfl

/-- **A memory of the run reads a pointer as its view literal `litF`**,
when that literal is a block pointer and `FKeep` holds: a recorded
choice stays (`HeapFrame.choice_some`); with no choice, `b₁` dead and
`b₂` alive, a run may only commit the class to `b₂`, which reads the
same; with no choice and `b₂` dead, the class is no cell's (`FKeep`), so
it stays uncommitted. -/
theorem norm_of_litF {M m : Mem} {E : List HCell} (hI : HInv M E m) {p : Ptr} {b o : Nat} {s : PtrSub}
    (hk : FKeep M E p) (h : litF (hview M E) p = .blk b o s) : m.norm p = .blk b o s := by
  cases p with
  | amb b₁ b₂ i s' =>
    simp only [litF, hview_choiceOf, hview_aliveB, hview_blockSize] at h
    cases hc : M.choiceOf i with
    | some c =>
      have hm := hI.frame.choice_some hc
      cases c <;> simp only [hc] at h <;> simp only [Mem.norm, hm, hI.frame.size, h]
    | none =>
      simp only [hc] at h
      by_cases ha : M.aliveB b₂ = true
      · by_cases ha₁ : M.aliveB b₁ = true
        · simp [ha, ha₁] at h
        · simp only [ha, ha₁, Bool.false_eq_true, ↓reduceIte] at h
          rcases hI.frame.choice i with e | ⟨-, e⟩
          · simp only [Mem.norm, e, hc, hI.frame.alive, ha, ha₁, Bool.false_eq_true, ↓reduceIte, h]
          · simp only [Mem.norm, e, h]
      · have hm : m.choiceOf i = none := by
          rcases hI.choices i with e | ⟨c, hcE, b₁', b₂', j, s'', hq, hr⟩
          · rw [e, hc]
          · exact absurd hr (hk _ _ _ _ rfl hc (by simpa using ha) c hcE _ _ _ _ hq)
        simp only [ha, Bool.false_eq_true, ↓reduceIte] at h
        simp only [Mem.norm, hm, hI.frame.alive, ha, Bool.false_eq_true, ↓reduceIte, hI.frame.size, h]
  | blk => simp only [litF] at h; rw [h]; rfl
  | _ => simp [litF] at h

/-- **How a real memory reads a related pointer whose view literal is
`b` at `o`**: as that literal, or (a cell's pointer whose class has no
choice, both its blocks live) as the ambiguity itself, at offset 0 of
its upper block `b`. -/
def RShape (m : Mem) (E : List HCell) (p : Ptr) (b : BlockId) (o : Nat) (s : PtrSub) : Prop :=
  m.norm p = .blk b o s ∨
    (o = 0 ∧ s = .whole ∧ ∃ c ∈ E, ∃ b₁ i, c.q = p ∧ p = .amb b₁ b i .whole ∧ b₁ ≠ b ∧ m.choiceOf i = none ∧
      m.norm p = p)

/-- **Two cells' ambiguities with one upper block are of one class** in
`M` (`ambRep`), a provenance condition the caller states. nauty's
ambiguities all come from `malloc`, one fresh identifier per call: copies
of one result have one identifier (`HSameRep.of_id`), and distinct
results have distinct upper blocks (vacuous). `MemOK` alone does not give
it: two integer-to-pointer conversions of one address
(`Mem.IntToPtr.two`) issue two identifiers of one pair, the state this
excludes, where the real comparison may link the two
(`SameObj.ambLink`). -/
def HSameRep (E : List HCell) (M : Mem) : Prop :=
  ∀ c ∈ E, ∀ d ∈ E, ∀ b₁ b₁' b i j s s', c.q = .amb b₁ b i s → d.q = .amb b₁' b j s' → M.ambRep i = M.ambRep j

/-- **Two cells' ambiguities with one upper block are of one class and one
pair** in `m`: what the comparison's proof uses (`HSame.of`). -/
def HSame (m : Mem) (E : List HCell) : Prop :=
  ∀ c ∈ E, ∀ d ∈ E, ∀ b₁ b₁' b i j s s', c.q = .amb b₁ b i s → d.q = .amb b₁' b j s' →
    b₁ = b₁' ∧ m.ambRep i = m.ambRep j

/-- One identifier per upper block among the cells' ambiguities gives
`HSameRep`. -/
theorem HSameRep.of_id {E : List HCell} {M : Mem}
    (h : ∀ c ∈ E, ∀ d ∈ E, ∀ b₁ b₁' b i j s s', c.q = .amb b₁ b i s → d.q = .amb b₁' b j s' → i = j) :
    HSameRep E M := fun c hc d hd _ _ _ _ _ _ _ h₁ h₂ => by rw [h c hc d hd _ _ _ _ _ _ _ h₁ h₂]

/-- **`HSame` from the caller's `HSameRep`**, for cells held in a sound
memory (`MemOK`: one class has one pair, `AmbFresh.pairs`), in a memory
with `HInv` (which keeps `ambRep`). -/
theorem HSame.of {E : List HCell} {M m : Mem} (hok : MemOK M) (hE : HCells M E) (hR : HSameRep E M)
    (hI : HInv M E m) : HSame m E := by
  intro c hc d hd b₁ b₁' b i j s s' h₁ h₂
  have hr := hR c hc d hd _ _ _ _ _ _ _ h₁ h₂
  have ha₁ := ptrCellAt_held (hE c hc).1 _ _ _ _ h₁
  have ha₂ := ptrCellAt_held (hE d hd).1 _ _ _ _ h₂
  exact ⟨(hok.ambFresh.pairs _ _ _ _ _ _ ha₁ ha₂ hr).1, by rw [hI.rep]; exact hr⟩

theorem link_self {m : Mem} {i j : Nat} (h : m.ambRep i = m.ambRep j) : m.link i j = m := by
  have : (fun k => if m.ambRep k = m.ambRep j then m.ambRep i else m.ambRep k) = m.ambRep := by
    funext k; split <;> simp_all
  simp only [Mem.link, this]

section
variable {M m : Mem} {E : List HCell}

theorem leafRel_rshape (hE : HCells M E) (hI : HInv M E m) {p pv : Ptr} (hl : LeafRel E p pv) {b : BlockId}
    {o : Nat} {s : PtrSub} (hk : FKeep M E pv) (hlit : litF (hview M E) pv = .blk b o s) : RShape m E p b o s := by
  rcases hl with rfl | ⟨c, hc, rfl, rfl⟩
  · exact .inl (norm_of_litF hI hk hlit)
  · simp only [HCell.lit, litF_blk, Ptr.blk.injEq] at hlit
    obtain ⟨rfl, rfl, rfl⟩ := hlit
    obtain ⟨-, hP, ha, -⟩ := (hI.cells hE) c hc
    rcases hP with hn | ⟨ho, b₁, i, hne, hq, hch⟩
    · exact .inl hn
    · rw [ho]
      by_cases ha₁ : m.aliveB b₁ = true
      · exact .inr ⟨rfl, rfl, c, hc, b₁, i, rfl, hq, hne, hch, by rw [hq]; simp [Mem.norm, hch, ha, ha₁]⟩
      · refine .inl ?_
        rw [hq]; simp [Mem.norm, hch, ha, ha₁]

theorem RShape.revealMore {m₁ : Mem} {p : Ptr} {b : BlockId} {o : Nat} {s : PtrSub} (h : RShape m E p b o s)
    (hr : Mem.RevealMore m m₁) : RShape m₁ E p b o s := by
  rcases h with hn | ⟨h₁, h₂, c, hc, b₁, i, hq, hp, hne, hch, hn⟩
  · exact .inl (by rw [revealMore_norm hr]; exact hn)
  · exact .inr ⟨h₁, h₂, c, hc, b₁, i, hq, hp, hne, by rw [choiceOf_revealMore hr]; exact hch,
      by rw [revealMore_norm hr]; exact hn⟩

theorem HSame.revealMore {m₁ : Mem} (h : HSame m E) (hr : Mem.RevealMore m m₁) : HSame m₁ E := by
  intro c hc d hd b₁ b₁' b i j s s' h₁ h₂
  obtain ⟨e₁, e₂⟩ := h c hc d hd _ _ _ _ _ _ _ h₁ h₂
  exact ⟨e₁, by rw [(choice_revealMore hr).2]; exact e₂⟩

/-- **The real comparison of two related pointers into one block of the
view** (offsets one past the end included) compares the view's offsets,
its memory a step of the run. -/
theorem sameObj_rshape (hNL : HSame m E) {p q : Ptr} {b : BlockId} {o₁ o₂ : Nat} {s₁ s₂ : PtrSub}
    (h₁ : RShape m E p b o₁ s₁) (h₂ : RShape m E q b o₂ s₂) {m' : Mem} {bk : BlockId} {o₁' o₂' : Nat}
    (hso : m.SameObj (m.norm p) (m.norm q) m' bk o₁' o₂') : o₁' = o₁ ∧ o₂' = o₂ ∧ MStep E m m' := by
  rcases h₁ with hn₁ | ⟨rfl, rfl, c, hc, b₁, i, hcq, rfl, hne₁, hch₁, hn₁⟩ <;>
    rcases h₂ with hn₂ | ⟨rfl, rfl, d, hd, b₁', j, hdq, rfl, hne₂, hch₂, hn₂⟩ <;> rw [hn₁, hn₂] at hso
  · cases hso; exact ⟨rfl, rfl, .inl rfl⟩
  · cases hso with
    | firstAmb => exact absurd rfl hne₂
    | secondAmb => exact ⟨rfl, rfl, .inr ⟨d, hd, by rw [hdq]⟩⟩
  · cases hso with
    | ambFirst => exact absurd rfl hne₁
    | ambSecond => exact ⟨rfl, rfl, .inr ⟨c, hc, by rw [hcq]⟩⟩
  · obtain ⟨rfl, hr⟩ := hNL c hc d hd _ _ _ _ _ _ _ hcq hdq
    cases hso with
    | ambSame => exact ⟨rfl, rfl, .inl rfl⟩
    | ambLink => exact ⟨rfl, rfl, .inl (link_self hr)⟩
    | ambUpLow hac => exact absurd rfl hne₁
    | ambLowUp hac => exact absurd rfl hne₁

/-- **The real comparison of two related pointers into one live block of
the view has a step** (offsets one past the end included). -/
theorem sameObj_rshape_exists (hNL : HSame m E) {p q : Ptr} {b : BlockId} {o₁ o₂ : Nat} {s₁ s₂ : PtrSub}
    (h₁ : RShape m E p b o₁ s₁) (h₂ : RShape m E q b o₂ s₂) (hl : m.isLiveObject b) :
    ∃ m' bk o₁' o₂', m.SameObj (m.norm p) (m.norm q) m' bk o₁' o₂' := by
  rcases h₁ with hn₁ | ⟨rfl, rfl, c, hc, b₁, i, hcq, rfl, hne₁, hch₁, hn₁⟩ <;>
    rcases h₂ with hn₂ | ⟨rfl, rfl, d, hd, b₁', j, hdq, rfl, hne₂, hch₂, hn₂⟩ <;> rw [hn₁, hn₂]
  · exact ⟨_, _, _, _, .blk hl⟩
  · exact ⟨_, _, _, _, .secondAmb hl⟩
  · exact ⟨_, _, _, _, .ambSecond hl⟩
  · obtain ⟨rfl, -⟩ := hNL c hc d hd _ _ _ _ _ _ _ hcq hdq
    by_cases hij : i = j
    · subst hij; exact ⟨_, _, _, _, .ambSame hl⟩
    · exact ⟨_, _, _, _, .ambLink hij hch₁ hch₂ hl⟩

end

/-! ### The premises and forms -/

theorem isLiveObject_of_hview {M m : Mem} {E : List HCell} (hI : HInv M E m) {b : BlockId}
    (h : (hview M E).isLiveObject b) : m.isLiveObject b := by
  obtain ⟨blk, hb, ha, ho⟩ := h
  rw [hview_blocks] at hb
  cases hM : M.blocks b with
  | none => simp [hM] at hb
  | some blk₀ =>
    simp only [hM, Option.map_some, Option.some.injEq] at hb
    subst hb
    exact ⟨blk₀, by rw [hI.blocks]; exact hM, ha, ho⟩

/-- **A pointer cell of a block holding none of the cells reads the
same in the view** (the bound `top`, one past the end, in a local). -/
theorem ptrCellAt_to_hview_off {m : Mem} {E : List HCell} {x : BlockId} {o al : Nat} {p : Ptr}
    (hx : ∀ c ∈ E, c.sb ≠ x) (h : ptrCellAt m x o al = some p) : ptrCellAt (hview m E) x o al = some p := by
  obtain ⟨blk, hb, -, -⟩ := ptrCellAt_some h
  have hw : wblk E x blk = blk := by
    simp only [wblk]
    congr 1
    funext j
    rcases wb_cases E x j (blk.contents j) with ⟨-, he⟩ | ⟨c, hc, ⟨rfl, -⟩, -⟩
    · exact he
    · exact absurd rfl (hx c hc)
  unfold ptrCellAt at h ⊢
  rw [hview_blocks, hb, Option.map_some, hw]
  rw [hb] at h
  exact h

theorem isLiveObject_to_hview {m : Mem} {E : List HCell} {b : BlockId} (h : m.isLiveObject b) :
    (hview m E).isLiveObject b := by
  obtain ⟨blk, hb, ha, ho⟩ := h
  exact ⟨wblk E b blk, by rw [hview_blocks, hb]; rfl, ha, ho⟩

/-- **The premises of `a op b`**, `op` relational, at entry memory `M`
and cells `E`: both operands of the fragment, their view values `pa`,
`pb` with literals (`litF`) into one live block `bk` of the view at `o₁`,
`o₂` (one past the end allowed: no separate bound here), `FKeep` for
both, and the cells' ambiguities of one class per upper block in every
memory with `HInv` (`HSame.of`). -/
structure PRelH (X : Ctx) (M : Mem) (E : List HCell) (o : CmpOp) (a b : Ast.Expr) (pa pb : Ptr) (bk : BlockId)
    (o₁ o₂ : Nat) (s₁ s₂ : PtrSub) : Prop where
  ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge
  fa : HFrag a
  fb : HFrag b
  cells : HCells M E
  same : ∀ m, HInv M E m → HSame m E
  va : ptrVal X (hview M E) a = some pa
  vb : ptrVal X (hview M E) b = some pb
  la : litF (hview M E) pa = .blk bk o₁ s₁
  lb : litF (hview M E) pb = .blk bk o₂ s₂
  ka : FKeep M E pa
  kb : FKeep M E pb
  live : (hview M E).isLiveObject bk

section
variable (L : Linked) (ac : Act) (M : Mem) (E : List HCell) (o : CmpOp) (a b : Ast.Expr) (fe : Bool)
  (ty : QualType) (cat : ValueCat) (loc : SrcPos) (x : Int)

/-- **The forms of `a op b`**: an invariant on the real tree and memory,
the memory with `HInv` relative to the entry memory. -/
inductive PRF : RExpr → Mem → Prop
  | src : PRF (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) M
  | node {m ka kav kb kbv} : HInv M E m → RRel E ka kav → PE ⟨L, ac⟩ (hview M E) a kav → RRel E kb kbv →
      PE ⟨L, ac⟩ (hview M E) b kbv → PRF (.op (.cmp o .pointer a b fe) ty [ka, kb]) m
  | done {m fp} : HInv M E m → Reads fp → PRF (.val (.int x) fp) m

end

/-- The work left. -/
def prW (a b : Ast.Expr) : RExpr → Nat
  | .src _ => ew a + ew b + 2
  | .op _ _ kids => Wl kids + 1
  | _ => 0

section
variable {L : Linked} {ac : Act} {M m : Mem} {E : List HCell} {o : CmpOp} {a b : Ast.Expr} {pa pb : Ptr}
  {bk : BlockId} {o₁ o₂ : Nat} {s₁ s₂ : PtrSub} {fe : Bool} {ty : QualType}

/-- An operand's related tree, done: a real pointer related to the view's. -/
theorem RRel.ptr_done {e : Ast.Expr} {p₀ : Ptr} (hv : ptrVal ⟨L, ac⟩ (hview M E) e = some p₀) {k kv : RExpr}
    (hrel : RRel E k kv) (hpe : PE ⟨L, ac⟩ (hview M E) e kv) (hd : k.done.isSome) :
    ∃ p f, k = .val (.ptr p) f ∧ kv = .val (.ptr p₀) f ∧ LeafRel E p p₀ ∧ Reads f := by
  obtain ⟨q, f, hq, hf, rfl⟩ := hpe.done_ptr (hrel.done_of hd) (by simp [hv])
  rw [hv] at hq; cases hq
  cases hrel with
  | val hnp => exact absurd rfl (hnp _)
  | ptr hl => exact ⟨_, _, rfl, rfl, hl, hf⟩

variable (h : PRelH ⟨L, ac⟩ M E o a b pa pb bk o₁ o₂ s₁ s₂)
include h

/-- **The steps of the comparison's node**: the comparison of the view's
offsets, the memory a step of the run. -/
theorem PRelH.red_node (hI : HInv M E m) {ka kav kb kbv : RExpr} (hra : RRel E ka kav)
    (hpa : PE ⟨L, ac⟩ (hview M E) a kav) (hrb : RRel E kb kbv) (hpb : PE ⟨L, ac⟩ (hview M E) b kbv)
    {r' : RExpr} {m' : Mem} (hr : Red ⟨L, ac⟩ (.op (.cmp o .pointer a b fe) ty [ka, kb]) m r' m') :
    ∃ fp, r' = .val (.int (if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0)) fp ∧ Reads fp ∧ MStep E m m' := by
  have hho := h.ho
  cases hr
  case ptrRel =>
    obtain ⟨p', f₁', e₁, -, hl₁, hf₁⟩ := hra.ptr_done h.va hpa (by simp [RExpr.done])
    obtain ⟨q', f₂', e₂, -, hl₂, hf₂⟩ := hrb.ptr_done h.vb hpb (by simp [RExpr.done])
    cases e₁; cases e₂
    have hs₁ := leafRel_rshape h.cells hI hl₁ h.ka h.la
    have hs₂ := leafRel_rshape h.cells hI hl₂ h.kb h.lb
    obtain ⟨rfl, rfl, hms⟩ := sameObj_rshape (h.same m hI) hs₁ hs₂ ‹m.SameObj _ _ _ _ _ _›
    exact ⟨_, rfl, reads_append hf₁ hf₂, hms⟩
  case pendLift hk =>
    exfalso
    have hm := List.mem_of_getElem? hk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with he | he
    · exact hra.not_pend he.symm
    · exact hrb.not_pend he.symm
  all_goals rcases hho with rfl | rfl | rfl | rfl <;>
    simp_all [cmpIsInt, cmpFltOf, cmpCplxOf, storeLhs, compoundLhs, vmStride, Ast.Expr.ty]


/-- **The comparison's node has a step**, its operands done, in every
memory with more addresses revealed. -/
theorem PRelH.red_exists (hI : HInv M E m) {ka kav kb kbv : RExpr} (hra : RRel E ka kav)
    (hpa : PE ⟨L, ac⟩ (hview M E) a kav) (hrb : RRel E kb kbv) (hpb : PE ⟨L, ac⟩ (hview M E) b kbv)
    (hda : ka.done.isSome) (hdb : kb.done.isSome) {m₁ : Mem} (hrm : Mem.RevealMore m m₁) :
    ∃ r' m', Red ⟨L, ac⟩ (.op (.cmp o .pointer a b fe) ty [ka, kb]) m₁ r' m' := by
  obtain ⟨p', f₁, rfl, -, hl₁, hf₁⟩ := hra.ptr_done h.va hpa hda
  obtain ⟨q', f₂, rfl, -, hl₂, hf₂⟩ := hrb.ptr_done h.vb hpb hdb
  have hs₁ := (leafRel_rshape h.cells hI hl₁ h.ka h.la).revealMore hrm
  have hs₂ := (leafRel_rshape h.cells hI hl₂ h.kb h.lb).revealMore hrm
  have hlive := (isLiveObject_revealMore' hrm).mpr (isLiveObject_of_hview hI h.live)
  obtain ⟨m', bk', o₁', o₂', hso⟩ := sameObj_rshape_exists ((h.same m hI).revealMore hrm) hs₁ hs₂ hlive
  refine ⟨_, _, .ptrRel h.ho (noConflict_reads fun f hf => ?_) hso⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl
  · exact hf₁
  · exact hf₂

theorem PRelH.inert_node (hI : HInv M E m) {ka kav kb kbv : RExpr} (hra : RRel E ka kav)
    (hpa : PE ⟨L, ac⟩ (hview M E) a kav) (hrb : RRel E kb kbv) (hpb : PE ⟨L, ac⟩ (hview M E) b kbv) :
    Inert L ac m (.op (.cmp o .pointer a b fe) ty [ka, kb]) :=
  inert_cmp fun _ hrm hk => h.red_exists hI hra hpa hrb hpb (hk _ (by simp)) (hk _ (by simp)) hrm

end

theorem nc_nodeR {L : Linked} {ac : Act} {M : Mem} {E : List HCell} {a b : Ast.Expr} {nd : ExprNode}
    {ty : QualType} {ka kav kb kbv : RExpr} (hra : RRel E ka kav) (hpa : PE ⟨L, ac⟩ (hview M E) a kav)
    (hrb : RRel E kb kbv) (hpb : PE ⟨L, ac⟩ (hview M E) b kbv) : ¬ ExprConflict (.op nd ty [ka, kb]) :=
  not_exprConflict_two (hra.not_exprConflict hpa) (hrb.not_exprConflict hpb)
    (not_kidsConflict_pair (conflict_reads (hra.reads hpa) (hrb.reads hpb))
      (conflict_reads (hrb.reads hpb) (hra.reads hpa)))

/-! ### The engine -/

section
variable {L : Linked} {ac : Act} {M : Mem} {E : List HCell} {o : CmpOp} {a b : Ast.Expr} {pa pb : Ptr}
  {bk : BlockId} {o₁ o₂ : Nat} {s₁ s₂ : PtrSub} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  (h : PRelH ⟨L, ac⟩ M E o a b pa pb bk o₁ o₂ s₁ s₂)
include h

/-- The comparison's value. -/
abbrev rx (o : CmpOp) (o₁ o₂ : Nat) : Int := if cmpNum o (o₁ : Int) (o₂ : Int) then 1 else 0

omit h in
theorem PRF.nc {x : Int} {k : RExpr} {m : Mem} (hf : PRF L ac M E o a b fe ty cat loc x k m) :
    ¬ ExprConflict k := by
  cases hf with
  | src => exact not_exprConflict_src
  | node _ hra hpa hrb hpb => exact nc_nodeR hra hpa hrb hpb
  | done => rintro ⟨_, _, _, _, _, hp, -⟩; cases (plug_val hp).1

theorem PRF.inert {k r₀ x' k' : RExpr} {m : Mem} (hf : PRF L ac M E o a b fe ty cat loc (rx o o₁ o₂) k m)
    (hp : Plug k r₀ x' k') : Inert L ac m r₀ := by
  cases hf with
  | src => obtain ⟨rfl, -⟩ := plug_src hp; exact inert_src (by intros; simp)
  | node hI hra hpa hrb hpb =>
    rcases plug_pair hp with ⟨rfl, -⟩ | ⟨_, hp', -⟩ | ⟨_, hp', -⟩
    · exact h.inert_node hI hra hpa hrb hpb
    · exact hra.inert_at h.cells hI hpa hp'
    · exact hrb.inert_at h.cells hI hpb hp'
  | done => obtain ⟨rfl, -⟩ := plug_val hp; exact inert_val

theorem PRF.inertRet {k r₀ x' k' : RExpr} {m : Mem} (hf : PRF L ac M E o a b fe ty cat loc (rx o o₁ o₂) k m)
    (hp : PlugRet k r₀ x' k') : Inert L ac m r₀ := by
  cases hf with
  | src => obtain ⟨rfl, -⟩ := plugRet_src hp; exact inert_src (by intros; simp)
  | node hI hra hpa hrb hpb =>
    rcases plugRet_pair hp with rfl | ⟨_, hp'⟩ | ⟨_, hp'⟩
    · exact h.inert_node hI hra hpa hrb hpb
    · exact hra.inert_ret h.cells hI hpa hp'
    · exact hrb.inert_ret h.cells hI hpb hp'
  | done => obtain ⟨rfl, -⟩ := plugRet_val hp; exact inert_val

theorem PRF.step {k r₀ x' k' : RExpr} {m m' : Mem} (hf : PRF L ac M E o a b fe ty cat loc (rx o o₁ o₂) k m)
    (hp : Plug k r₀ x' k') (hred : Red ⟨L, ac⟩ r₀ m x' m') :
    PRF L ac M E o a b fe ty cat loc (rx o o₁ o₂) k' m' ∧ prW a b k' < prW a b k := by
  cases hf with
  | src =>
    obtain ⟨rfl, rfl⟩ := plug_src hp
    cases hred with
    | unfold hk' =>
      simp [kidsOf] at hk'; subst hk'
      exact ⟨.node (.refl M E) (.src h.fa) (.src (.inr (.inr (.inl (by simp [h.va])))))
        (.src h.fb) (.src (.inr (.inr (.inl (by simp [h.vb]))))), by simp [prW, Wl, W]⟩
    | vmUnfold hk' => simp [vmKids] at hk'
  | @node m ka kav kb kbv hI hra hpa hrb hpb =>
    rcases plug_pair hp with ⟨rfl, rfl⟩ | ⟨ka', hp', rfl⟩ | ⟨kb', hp', rfl⟩
    · obtain ⟨fp, rfl, hfp, hms⟩ := h.red_node hI hra hpa hrb hpb hred
      exact ⟨.done (hms.hInv hI) hfp, by simp [prW]⟩
    · obtain ⟨kav', hpa', hra', hlt, hI'⟩ := hra.step h.cells hI hpa hp' hred
      refine ⟨.node hI' hra' hpa' hrb hpb, ?_⟩
      have h₁ := hra.W_eq
      have h₂ := hra'.W_eq
      simp [prW, Wl]; omega
    · obtain ⟨kbv', hpb', hrb', hlt, hI'⟩ := hrb.step h.cells hI hpb hp' hred
      refine ⟨.node hI' hra hpa hrb' hpb', ?_⟩
      have h₁ := hrb.W_eq
      have h₂ := hrb'.W_eq
      simp [prW, Wl]; omega
  | done => obtain ⟨rfl, -⟩ := plug_val hp; cases hred

theorem PRF.exists {k : RExpr} {m : Mem} (hf : PRF L ac M E o a b fe ty cat loc (rx o o₁ o₂) k m)
    (hd : k.done = none) : ∃ r₀ x' k' m', Plug k r₀ x' k' ∧ Red ⟨L, ac⟩ r₀ m x' m' ∧ r₀.isBuiltin = false := by
  cases hf with
  | src => exact ⟨_, _, _, _, .here, .unfold rfl, rfl⟩
  | @node m ka kav kb kbv hI hra hpa hrb hpb =>
    cases hda : ka.done with
    | none =>
      obtain ⟨r₀, x', r', m'', hp, hb, hred⟩ := hra.exists_red h.cells hI hpa hda
      exact ⟨_, _, _, _, .kid (i := 0) rfl hp, hred, hb⟩
    | some _ =>
      cases hdb : kb.done with
      | none =>
        obtain ⟨r₀, x', r', m'', hp, hb, hred⟩ := hrb.exists_red h.cells hI hpb hdb
        exact ⟨_, _, _, _, .kid (i := 1) rfl hp, hred, hb⟩
      | some _ =>
        obtain ⟨r', m', hred⟩ := h.red_exists hI hra hpa hrb hpb (by simp [hda]) (by simp [hdb]) .refl
        exact ⟨_, _, _, _, .here, hred, rfl⟩
  | done => simp [RExpr.done] at hd

end

/-! ### Reach rules -/

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {ac : Act} {M : Mem} {E : List HCell} {o : CmpOp} {a b : Ast.Expr} {pa pb : Ptr}
  {bk : BlockId} {o₁ o₂ : Nat} {s₁ s₂ : PtrSub} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- **`a op b` evaluates silently** to the comparison of the view's
offsets, the exit memory with `HInv`. -/
theorem reach_ptrRelH (hIK : IKeep I K) (h : PRelH ⟨L, ac⟩ M E o a b pa pb bk o₁ o₂ s₁ s₂) {ec : ExprCont}
    {k : Cont} {stk : List Frame} (hc : NotAsm ec)
    (hI : I (.expr (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) ec k ac stk M, log))
    (hk : ∀ m fp, HInv M E m → I (.expr (.val (.int (rx o o₁ o₂)) fp) ec k ac stk m, log) →
      Reach (openLTS L E') I W Q (.expr (.val (.int (rx o o₁ o₂)) fp) ec k ac stk m, log)) :
    Reach (openLTS L E') I W Q (.expr (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) ec k ac stk M, log) := by
  refine reach_exprInv hIK (s₀ := .expr (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) ec k ac stk M) rfl
    (PRF L ac M E o a b fe ty cat loc (rx o o₁ o₂)) (prW a b) ?_ ?_ ?_ hI ?_ _ _ .src
  · intro r m hf
    cases hf with
    | src => exact Kept.refl _
    | node hI' => exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
    | done hI' => exact Kept.of_blocks hI'.blocks (Nat.le_of_eq hI'.next.symm)
  · intro r m hf hd
    obtain ⟨r₀, x, k', m', hp, hred, hb⟩ := hf.exists h hd
    exact step_of_red hf.nc hb hp hred
  · intro r m hf hd l st hs
    obtain ⟨rfl, r₀, x, r', m', hp, hred, rfl⟩ := step_inert (fun _ _ _ hp => hf.inert h hp)
      (fun _ _ _ hp => hf.inertRet h hp) hf.nc hd hc hs
    obtain ⟨h', hw'⟩ := hf.step h hp hred
    exact ⟨rfl, r', m', rfl, h', hw'⟩
  · intro r m hf hd hI'
    cases hf with
    | done hI'' => exact hk _ _ hI'' hI'
    | _ => simp [RExpr.done] at hd


/-- **A relational pointer test**: from a state whose only successor
evaluates `a op b`, to the value's only successor `s' M'`, in a real
memory of the run. -/
theorem reach_heap_testR (hIK : IKeep I K) (h : PRelH ⟨L, ac⟩ M E o a b pa pb bk o₁ o₂ s₁ s₂) {cn : ExprCont}
    {k : Cont} {stk : List Frame} {s : State} {s' : Mem → State} (hc : NotAsm cn)
    (h₀ : Only L E' log s (.expr (.src (.mk (.cmp o .pointer a b fe) ty cat loc)) cn k ac stk M))
    (hs : memOf s = some M) (hV : ∀ fp M', Only L E' log (.expr (.val (.int (rx o o₁ o₂)) fp) cn k ac stk M') (s' M'))
    (h₁ : ∀ M', memOf (s' M') = some M') (hI : I (s, log))
    (hk : ∀ M', HInv M E M' → I (s' M', log) → Reach (openLTS L E') I W Q (s' M', log)) :
    Reach (openLTS L E') I W Q (s, log) :=
  Only.reachSame hIK h₀ hs rfl hI fun hI₀ => reach_ptrRelH hIK h hc hI₀ fun M' fp hI' hI₁ =>
    Only.reachSame hIK (hV fp M') rfl (h₁ M') hI₁ (hk M' hI')

end

/-! ### Statement rules, the frame carried -/

section
variable {L : Linked} {heap : Bool} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop}
  {log : List Event} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}
  {o : CmpOp} {a b : Ast.Expr} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}
  {pa pb : Ptr} {bk : BlockId} {o₁ o₂ : Nat} {s₁ s₂ : PtrSub}

/-- **`PRelH` from the view's facts**, for cells of one class per upper
block (`HSameRep`) in a sound memory (`MemOK`). -/
theorem PRelH.of {E : List HCell} (hok : MemOK M) (hE : HCells M E) (hR : HSameRep E M)
    (ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge) (ha : HFrag a) (hb : HFrag b)
    (hva : ptrVal ⟨L, A⟩ (hview M E) a = some pa) (hvb : ptrVal ⟨L, A⟩ (hview M E) b = some pb)
    (hla : litF (hview M E) pa = .blk bk o₁ s₁) (hlb : litF (hview M E) pb = .blk bk o₂ s₂)
    (hka : FKeep M E pa) (hkb : FKeep M E pb) (hl : (hview M E).isLiveObject bk) :
    PRelH ⟨L, A⟩ M E o a b pa pb bk o₁ o₂ s₁ s₂ :=
  ⟨ho, ha, hb, hE, fun _ hI => HSame.of hok hE hR hI, hva, hvb, hla, hlb, hka, hkb, hl⟩

/-- `PRelH` from the view's value of the comparison (`condVal`). -/
theorem PRelH.of_condVal {E : List HCell} (hok : MemOK M) (hE : HCells M E) (hR : HSameRep E M)
    (ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge) (ha : HFrag a) (hb : HFrag b) {x : Int}
    (hv : condVal ⟨L, A⟩ (hview M E) (.mk (.cmp o .pointer a b fe) ty cat loc) = some x) :
    ∃ pa pb bk o₁ o₂ s₁ s₂, PRelH ⟨L, A⟩ M E o a b pa pb bk o₁ o₂ s₁ s₂ ∧ x = rx o o₁ o₂ := by
  obtain ⟨p, q, hpa, hpb, ⟨ho', -⟩ | ⟨-, bk, o₁, o₂, s₁, s₂, hlp, hlq, hl, rfl⟩⟩ := condVal_ptrCmp_inv hv
  · rcases ho with rfl | rfl | rfl | rfl <;> simp at ho'
  exact ⟨p, q, bk, o₁, o₂, s₁, s₂, PRelH.of hok hE hR ho ha hb hpa hpb (litF_of_litC hlp) (litF_of_litC hlq)
    (FKeep.of_litC hlp) (FKeep.of_litC hlq) hl, rfl⟩

/-- **`if (a op b) t else f`**, `op` relational (`<`, `>`, `<=`, `>=`),
with `a` and `b` pointers of the fragment that may read through the heap
pointer cells `E` (`PRelH`): the frame, the memory's frame and the cells
carried to the branch the comparison of the view's offsets picks, as
`reach_vcg_iteTo`; the memory's choices `f`, the entry memory's too,
keep every raw entry (`some v`) of `m₀`'s table. -/
theorem reach_vcg_iteRelH (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {t f : Stmt} {E : List HCell}
    (hP : PRelH ⟨L, A⟩ M E o a b pa pb bk o₁ o₂ s₁ s₂)
    (hI : I (.stmt (.ite (.mk (.cmp o .pointer a b fe) ty cat loc) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      ChoicesFromL M M' E → HCells M' E →
      I (.stmt (if rx o o₁ o₂ ≠ 0 then t else f) k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt (if rx o o₁ o₂ ≠ 0 then t else f) k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (.mk (.cmp o .pointer a b fe) ty cat loc) t f) k A stk M, log) := by
  refine reach_heap_testR hIK hP (s' := fun M' => .stmt (if rx o o₁ o₂ ≠ 0 then t else f) k A stk M') notAsm_ite
    ⟨.iteS, by intro l s hs; cases hs <;> simp_all⟩ rfl (fun _ _ => only_iteV) (fun _ => rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn, f, hM, h₀⟩ := hF.heapInv hI'
  -- The raw choices kept: `HInv.mono` from `M`, whose table is the entry memory's (`FrB.choice`).
  have hq : ∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
      ∀ i v, m₀.ambChoice i = some v → f i = some v :=
    ⟨f, hM, h₀, fun i v hv => by
      have h' := hI'.mono i v (by rw [hF.choice.1]; exact hv)
      rw [hM] at h'; exact h'⟩
  exact h m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hP.cells) hI''

/-- **A `while` loop's relational pointer test** (longprune's
`while (bottom < top)`), as `reach_vcg_iteRelH`. -/
theorem reach_vcg_whileRelH (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {body : Stmt} {E : List HCell}
    (hP : PRelH ⟨L, A⟩ M E o a b pa pb bk o₁ o₂ s₁ s₂)
    (hI : I (.stmt (.while (.mk (.cmp o .pointer a b fe) ty cat loc) body) k A stk M, log))
    (ht : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      ChoicesFromL M M' E → HCells M' E → rx o o₁ o₂ ≠ 0 →
      I (.stmt body (.loopWhile (.mk (.cmp o .pointer a b fe) ty cat loc) body k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopWhile (.mk (.cmp o .pointer a b fe) ty cat loc) body k) A stk M', log))
    (hf' : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      ChoicesFromL M M' E → HCells M' E → rx o o₁ o₂ = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.while (.mk (.cmp o .pointer a b fe) ty cat loc) body) k A stk M, log) := by
  refine reach_heap_testR hIK hP
    (s' := fun M' => if rx o o₁ o₂ ≠ 0 then .stmt body (.loopWhile (.mk (.cmp o .pointer a b fe) ty cat loc) body k) A stk M'
      else .stmt .null k A stk M')
    notAsm_whileCond only_whileS rfl (fun _ _ => only_whileV) (fun _ => by split <;> rfl) hI ?_
  intro M' hI' hI''
  obtain ⟨m₀', hF', hm, hn, f, hM, h₀⟩ := hF.heapInv hI'
  -- The raw choices kept: `HInv.mono` from `M`, whose table is the entry memory's (`FrB.choice`).
  have hq : ∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
      ∀ i v, m₀.ambChoice i = some v → f i = some v :=
    ⟨f, hM, h₀, fun i v hv => by
      have h' := hI'.mono i v (by rw [hF.choice.1]; exact hv)
      rw [hM] at h'; exact h'⟩
  by_cases hx : rx o o₁ o₂ = 0
  · simp only [hx, ne_eq, not_true_eq_false, ↓reduceIte] at hI'' ⊢
    exact hf' m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hP.cells) hx hI''
  · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte] at hI'' ⊢
    exact ht m₀' M' hF' hm hn hI'.frame hI'.blocks hq hI'.choices (hI'.cells hP.cells) hx hI''

/-- **`if (a op b) t else f`** from the view's value `x` of the
comparison (`condVal`), as `reach_vcg_iteRelH`. -/
theorem reach_vcg_iteRelTo (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {t f : Stmt} {E : List HCell}
    (hE : HCells M E) (hR : HSameRep E M) (ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge) (ha : HFrag a)
    (hb : HFrag b) {x : Int} (hv : condVal ⟨L, A⟩ (hview M E) (.mk (.cmp o .pointer a b fe) ty cat loc) = some x)
    (hI : I (.stmt (.ite (.mk (.cmp o .pointer a b fe) ty cat loc) t f) k A stk M, log))
    (h : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      ChoicesFromL M M' E → HCells M' E →
      I (.stmt (if x ≠ 0 then t else f) k A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt (if x ≠ 0 then t else f) k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.ite (.mk (.cmp o .pointer a b fe) ty cat loc) t f) k A stk M, log) := by
  obtain ⟨pa, pb, bk, o₁, o₂, s₁, s₂, hP, rfl⟩ := PRelH.of_condVal hF.base.ok hE hR ho ha hb hv
  exact reach_vcg_iteRelH hIK hF hP hI h

/-- **A `while` loop's relational pointer test** from the view's value
`x` of the comparison (`condVal`), as `reach_vcg_whileRelH`. -/
theorem reach_vcg_whileRelTo (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {body : Stmt} {E : List HCell}
    (hE : HCells M E) (hR : HSameRep E M) (ho : o = .lt ∨ o = .gt ∨ o = .le ∨ o = .ge) (ha : HFrag a)
    (hb : HFrag b) {x : Int} (hv : condVal ⟨L, A⟩ (hview M E) (.mk (.cmp o .pointer a b fe) ty cat loc) = some x)
    (hI : I (.stmt (.while (.mk (.cmp o .pointer a b fe) ty cat loc) body) k A stk M, log))
    (ht : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      ChoicesFromL M M' E → HCells M' E → x ≠ 0 →
      I (.stmt body (.loopWhile (.mk (.cmp o .pointer a b fe) ty cat loc) body k) A stk M', log) →
      Reach (openLTS L E') I W Q (.stmt body (.loopWhile (.mk (.cmp o .pointer a b fe) ty cat loc) body k) A stk M', log))
    (hf' : ∀ m₀' M', FrB heap L m₀' A S M' → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HeapFrame M M' [] →
      M'.blocks = M.blocks → (∃ f, M' = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f } ∧
        ∀ i v, m₀.ambChoice i = some v → f i = some v) →
      ChoicesFromL M M' E → HCells M' E → x = 0 →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.while (.mk (.cmp o .pointer a b fe) ty cat loc) body) k A stk M, log) := by
  obtain ⟨pa, pb, bk, o₁, o₂, s₁, s₂, hP, rfl⟩ := PRelH.of_condVal hF.base.ok hE hR ho ha hb hv
  exact reach_vcg_whileRelH hIK hF hP hI ht hf'

end

end VerifiedCC.Logic.VCG
