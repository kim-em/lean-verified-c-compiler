/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.AmbEntry

/-!
# A view's postconditions read in the real memory

`reach_of_view` (AmbRun.lean) ends a real run at a state its view's
derivation ends at, the two related by `SimR`: at a return, a real memory
`M` against the view's `V` (`MRel K M V`) and a real returned value
against the view's (`RVRel`, `SimR.ret`). A leaf's postcondition, proved
of the view, reads in `M` as follows.

* Integer cells (`cellValAt`, `cellVal`): the same in both
  (`MRel.cellValAt_of_view`, `MRel.cellValAt_to_view`): an integer byte
  is related only to itself.
* Pointer cells (`ptrCellAt`): a view's cell holds `q`, the real one a
  related `q'` (`MRel.ptrCellAt_of_view`); what a pointer points to as
  memory reads it (`PtrToM`, a mirror of LvccNautyProofs' `Spec.PtrTo`)
  carries over (`MRel.ptrToM_of_view`).
* The attributes of blocks (all but their bytes): the same
  (`MRel.blocks_of_view`, `MRel.blocks_to_view`); so `next`, `clock`,
  `ambNext` (`MRel.next`, …).
* The returned value: an integer or any value that is no pointer and no
  aggregate is the same (`RVRel.eq_of_view`).
* A block the view leaves as it was at entry (`viewMem`, the real blocks
  with their whole pointers of the classes `Kc` made literal): the real
  block keeps its attributes, and its bytes are related to the literal
  entry block's (`MRel.block_kept`). A byte that was no pointer fragment is
  kept (`MRel.byte_kept`); a pointer fragment may be any fragment the view's
  relates to (an ambiguity of a class of the view's committed ones or the
  start of its upper candidate). Its integer cells are kept
  (`MRel.cellValAt_kept`), its pointer cells hold a pointer related to the
  literal form of the one they held (`MRel.ptrCellAt_kept`).

Not carried over from the ends of a run alone: that the real memory's
pointer fragments are equal where the view's are, that its choices made
stay made, that its constraints grow by a prefix, and that its classes of
ambiguities are as they were. What is carried over of its constraints and
external calls: every ambiguity they hold, but for a comparison with null
found unequal, is related as a pointer would be (`MRel.held`: issued, of
the ghost's candidates, adjacent, and `Adj` if of a class of `K`), and
both candidate identifiers of every ambiguity of a constraint are below
`next` (`MRel.consBelow`). A real link of a class of the view's
committed ambiguities (`MRel.link_K`) changes the real classes and not the
view's.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic

section
variable {K : KG} {M V : Mem}

/-! ### Bytes and blocks -/

theorem ByteRelAt.int_of_view {blk : Block} {cs : Nat → AByte} {j : Nat} {x : BitVec 8}
    (h : ByteRelAt K M blk cs j) (hx : cs j = .int x) : blk.contents j = .int x := by
  rcases h with (⟨e, -⟩ | ⟨p, pv, k, -, e, -⟩) | ⟨-, e⟩
  · rw [e, hx]
  · rw [hx] at e; cases e
  · rw [e, hx]

theorem ByteRelAt.int_to_view {blk : Block} {cs : Nat → AByte} {j : Nat} {x : BitVec 8}
    (h : ByteRelAt K M blk cs j) (hx : blk.contents j = .int x) : cs j = .int x := by
  rcases h with (⟨e, -⟩ | ⟨p, pv, k, e, -, -⟩) | ⟨-, e⟩
  · rw [← e, hx]
  · rw [hx] at e; cases e
  · rw [← e, hx]

/-- Integer bytes of the view's block are the real block's. -/
theorem getBytes_ints_of_view {blk : Block} {cs : Nat → AByte} (hc : ∀ j, ByteRelAt K M blk cs j)
    {off n : Nat} {ints : List (BitVec 8)} (h : intsOf (getBytes { blk with contents := cs } off n) = some ints) :
    getBytes blk off n = getBytes { blk with contents := cs } off n := by
  have hm := intsOf_mem h
  simp only [getBytes] at hm ⊢
  apply List.map_congr_left
  intro i hi
  obtain ⟨x, hx⟩ := hm _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  exact ((hc _).int_of_view hx).trans hx.symm

/-- Integer bytes of the real block are the view's block's. -/
theorem getBytes_ints_to_view {blk : Block} {cs : Nat → AByte} (hc : ∀ j, ByteRelAt K M blk cs j)
    {off n : Nat} {ints : List (BitVec 8)} (h : intsOf (getBytes blk off n) = some ints) :
    getBytes { blk with contents := cs } off n = getBytes blk off n := by
  have hm := intsOf_mem h
  simp only [getBytes] at hm ⊢
  apply List.map_congr_left
  intro i hi
  obtain ⟨x, hx⟩ := hm _ (List.mem_map.mpr ⟨i, hi, rfl⟩)
  exact ((hc _).int_to_view hx).trans hx.symm

/-- **A view's block is a real block's attributes**, its bytes aside. -/
theorem MRel.blocks_of_view (h : MRel K M V) {b : BlockId} {blkv : Block} (hv : V.blocks b = some blkv) :
    ∃ blk, M.blocks b = some blk ∧ blkv = { blk with contents := blkv.contents } := by
  obtain ⟨blk, cs, hb, rfl, -⟩ := h.blocks_some' hv
  exact ⟨blk, hb, rfl⟩

/-- **A real block is a view's block's attributes**, its bytes aside. -/
theorem MRel.blocks_to_view (h : MRel K M V) {b : BlockId} {blk : Block} (hb : M.blocks b = some blk) :
    ∃ cs, V.blocks b = some { blk with contents := cs } := by
  obtain ⟨cs, hv, -⟩ := h.blocks_some hb
  exact ⟨cs, hv⟩

/-! ### Integer cells -/

/-- **An integer cell of the view is the real one.** -/
theorem MRel.cellValAt_of_view (h : MRel K M V) {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (hv : cellValAt V b off n s al = some v) : cellValAt M b off n s al = some v := by
  unfold cellValAt at hv ⊢
  rcases h.blocks b with ⟨-, hvb⟩ | ⟨blk, blkv, hm, hvb, cs, rfl, hc, -⟩
  · simp [hvb] at hv
  · simp only [hvb] at hv; simp only [hm]
    by_cases hr : ReadOK blk off n al
    · have hr' : ReadOK { blk with contents := cs } off n al := hr
      simp only [hr', ↓reduceIte] at hv; simp only [hr, ↓reduceIte]
      obtain ⟨ints, hi, -⟩ := Option.map_eq_some_iff.mp hv
      rw [getBytes_ints_of_view hc hi]; exact hv
    · have hr' : ¬ ReadOK { blk with contents := cs } off n al := hr
      simp [hr'] at hv

/-- **A real integer cell is the view's.** -/
theorem MRel.cellValAt_to_view (h : MRel K M V) {b : BlockId} {off n : Nat} {s : Bool} {al : Nat} {v : Int}
    (hm : cellValAt M b off n s al = some v) : cellValAt V b off n s al = some v := by
  unfold cellValAt at hm ⊢
  rcases h.blocks b with ⟨hmb, -⟩ | ⟨blk, blkv, hmb, hvb, cs, rfl, hc, -⟩
  · simp [hmb] at hm
  · simp only [hmb] at hm; simp only [hvb]
    by_cases hr : ReadOK blk off n al
    · have hr' : ReadOK { blk with contents := cs } off n al := hr
      simp only [hr, ↓reduceIte] at hm; simp only [hr', ↓reduceIte]
      obtain ⟨ints, hi, -⟩ := Option.map_eq_some_iff.mp hm
      rw [getBytes_ints_to_view hc hi]; exact hm
    · simp [hr] at hm

theorem MRel.cellVal_of_view (h : MRel K M V) {b : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (hv : cellVal V b n s al = some v) : cellVal M b n s al = some v := by
  unfold cellVal at hv ⊢
  rcases h.blocks b with ⟨-, hvb⟩ | ⟨blk, blkv, hm, hvb, cs, rfl, hc, -⟩
  · simp [hvb] at hv
  · simp only [hvb] at hv; simp only [hm]
    by_cases hr : CellOK blk n al
    · have hr' : CellOK { blk with contents := cs } n al := hr
      simp only [hr', ↓reduceIte] at hv; simp only [hr, ↓reduceIte]
      obtain ⟨ints, hi, -⟩ := Option.map_eq_some_iff.mp hv
      rw [getBytes_ints_of_view hc hi]; exact hv
    · have hr' : ¬ CellOK { blk with contents := cs } n al := hr
      simp [hr'] at hv

theorem MRel.cellVal_to_view (h : MRel K M V) {b : BlockId} {n : Nat} {s : Bool} {al : Nat} {v : Int}
    (hm : cellVal M b n s al = some v) : cellVal V b n s al = some v := by
  unfold cellVal at hm ⊢
  rcases h.blocks b with ⟨hmb, -⟩ | ⟨blk, blkv, hmb, hvb, cs, rfl, hc, -⟩
  · simp [hmb] at hm
  · simp only [hmb] at hm; simp only [hvb]
    by_cases hr : CellOK blk n al
    · have hr' : CellOK { blk with contents := cs } n al := hr
      simp only [hr, ↓reduceIte] at hm; simp only [hr', ↓reduceIte]
      obtain ⟨ints, hi, -⟩ := Option.map_eq_some_iff.mp hm
      rw [getBytes_ints_to_view hc hi]; exact hm
    · simp [hr] at hm

/-! ### Pointer cells -/

theorem ReadOK.readableW {blk : Block} {off al : Nat} (h : ReadOK blk off 8 al) : ReadableW blk off :=
  fun _ hi => ⟨h.2.1, h.2.2.1, by have := h.2.2.2.1; omega⟩

/-- **A pointer cell of the view holds a pointer the real one relates to.** -/
theorem MRel.ptrCellAt_of_view (h : MRel K M V) {b : BlockId} {off al : Nat} {q : Ptr}
    (hv : ptrCellAt V b off al = some q) : ∃ q', ptrCellAt M b off al = some q' ∧ PRel K M q' q := by
  unfold ptrCellAt at hv ⊢
  rcases h.blocks b with ⟨-, hvb⟩ | ⟨blk, blkv, hm, hvb, cs, rfl, -, hw⟩
  · simp [hvb] at hv
  · simp only [hvb] at hv; simp only [hm]
    by_cases hr : ReadOK blk off 8 al
    · have hr' : ReadOK { blk with contents := cs } off 8 al := hr
      simp only [hr', ↓reduceIte] at hv; simp only [hr, ↓reduceIte]
      rcases hw off (ReadOK.readableW hr) with ⟨-, e⟩ | ⟨p, pv, e₁, e₂, hp⟩
      · rw [e] at hv; cases hv
      · rw [e₂] at hv; cases hv; exact ⟨p, e₁, hp⟩
    · have hr' : ¬ ReadOK { blk with contents := cs } off 8 al := hr
      simp [hr'] at hv

/-- **A real pointer cell holds a pointer the view's relates to.** -/
theorem MRel.ptrCellAt_to_view (h : MRel K M V) {b : BlockId} {off al : Nat} {q : Ptr}
    (hm : ptrCellAt M b off al = some q) : ∃ qv, ptrCellAt V b off al = some qv ∧ PRel K M q qv := by
  unfold ptrCellAt at hm ⊢
  rcases h.blocks b with ⟨hmb, -⟩ | ⟨blk, blkv, hmb, hvb, cs, rfl, -, hw⟩
  · simp [hmb] at hm
  · simp only [hmb] at hm; simp only [hvb]
    by_cases hr : ReadOK blk off 8 al
    · have hr' : ReadOK { blk with contents := cs } off 8 al := hr
      simp only [hr, ↓reduceIte] at hm; simp only [hr', ↓reduceIte]
      rcases hw off (ReadOK.readableW hr) with ⟨e, -⟩ | ⟨p, pv, e₁, e₂, hp⟩
      · rw [e] at hm; cases hm
      · rw [e₁] at hm; cases hm; exact ⟨pv, e₂, hp⟩
    · simp [hr] at hm

/-- What `q` points to as memory reads it: offset `off` of block `b`, or,
at offset 0, an unchosen ambiguity of upper candidate `b` (a mirror of
LvccNautyProofs' `Spec.PtrTo`). -/
def PtrToM (m : Mem) (q : Ptr) (b : BlockId) (off : Nat) : Prop :=
  m.norm q = .blk b off .whole ∨ (off = 0 ∧ ∃ b₁ i, b₁ ≠ b ∧ q = .amb b₁ b i .whole ∧ m.choiceOf i = none)

/-- Memory reads a pointer of no class of `K` alike in the view. -/
theorem MRel.norm_eq (h : MRel K M V) {q : Ptr} (hn : NotK K M q) : V.norm q = M.norm q := by
  cases q with
  | amb b₁ b₂ i s =>
    simp only [Mem.norm]
    rw [h.choice i (hn _ _ _ _ rfl), h.aliveB, h.aliveB, h.blockSize]
  | _ => rfl

/-- **What a view's pointer points to, the real related one does.** -/
theorem MRel.ptrToM_of_view (h : MRel K M V) {q' q : Ptr} (hp : PRel K M q' q) {b : BlockId} {off : Nat}
    (ht : PtrToM V q b off) : PtrToM M q' b off := by
  rcases hp with ⟨rfl, hn, -⟩ | ⟨b₁, b₂, i, s, rfl, -, hi, hadj, hq⟩
  · rcases ht with e | ⟨ho, b₁, i, hne, rfl, hc⟩
    · exact .inl ((h.norm_eq hn).symm.trans e)
    · refine .inr ⟨ho, b₁, i, hne, rfl, ?_⟩
      rw [← h.choice i (hn _ _ _ _ rfl)]; exact hc
  · have hvc := (h.choiceK i hi).1
    -- the view reads the pointer as the start of `b₂`
    have hv : V.norm q = .blk b₂ 0 s := by
      rcases hq with rfl | rfl
      · rfl
      · simp only [Mem.norm, hvc]
    have e : b = b₂ ∧ off = 0 ∧ s = .whole := by
      rcases ht with e | ⟨-, b₁', i', -, rfl, hc⟩
      · rw [hv] at e; cases e; exact ⟨rfl, rfl, rfl⟩
      · rcases hq with e | e
        · cases e
        · cases e; rw [hvc] at hc; cases hc
    obtain ⟨rfl, rfl, rfl⟩ := e
    have hmc := (h.choiceK i hi).2
    cases hc : M.choiceOf i with
    | none => exact .inr ⟨rfl, b₁, i, hadj.1, rfl, hc⟩
    | some c =>
      cases c with
      | false => exact absurd hc hmc
      | true => exact .inl (by simp only [Mem.norm, hc])

/-! ### The returned value -/

/-- **A view's returned value that is no pointer and no aggregate is the
real one.** -/
theorem RVRel.eq_of_view {v vv : Val} (h : RVRel K M v vv) (hp : ∀ p, vv ≠ .ptr p) (ha : ∀ bs, vv ≠ .agg bs) :
    v = vv := by
  rcases h with (⟨rfl, -⟩ | ⟨p, pv, -, rfl, -⟩) | ⟨bs, bsv, -, rfl, -⟩
  · rfl
  · exact absurd rfl (hp pv)
  · exact absurd rfl (ha bsv)

/-- A view's returned integer is the real one. -/
theorem RVRel.int_of_view {v : Val} {n : Int} (h : RVRel K M v (.int n)) : v = .int n :=
  h.eq_of_view (fun _ e => by cases e) (fun _ e => by cases e)

/-- A view's returned pointer: the real one is a related pointer. -/
theorem RVRel.ptr_of_view {v : Val} {q : Ptr} (h : RVRel K M v (.ptr q)) : ∃ q', v = .ptr q' ∧ PRel K M q' q := by
  rcases h with (⟨rfl, hn⟩ | ⟨p, pv, rfl, e, hp⟩) | ⟨bs, bsv, -, e, -⟩
  · exact absurd rfl (hn.1 q)
  · cases e; exact ⟨p, rfl, hp⟩
  · cases e

end

/-! ### A real return, from `SimR` -/

/-- **At a return, `SimR` relates the memories and the returned values.** -/
theorem SimR.ret {F : VerifiedCC.Proof.Progress.Flags} {L : Linked} {v : Val} {k : Cont} {a : Act} {stk : List Frame} {M : Mem}
    {t : List Event} {sv : State × List Event} (h : SimR F L (.ret v k a stk M, t) sv) :
    ∃ K vv stkv V, sv = (.ret vv k a stkv V, t) ∧ MRel K M V ∧ RVRel K M v vv := by
  obtain ⟨K, ⟨ht, hst⟩, -⟩ := h
  obtain ⟨sv₁, tv⟩ := sv
  simp only at ht hst
  subst ht
  cases hst with
  | ret hM hv => exact ⟨K, _, _, _, rfl, hM, hv⟩

/-! ### The view's entry memory -/

theorem intsOf_map_congr {f g : Nat → AByte} :
    ∀ (l : List Nat), (∀ j ∈ l, ∀ x, f j = .int x ↔ g j = .int x) → intsOf (l.map f) = intsOf (l.map g)
  | [], _ => rfl
  | j :: l, h => by
    have ih := intsOf_map_congr l (fun j' hj' => h j' (List.mem_cons_of_mem _ hj'))
    have hj := h j List.mem_cons_self
    simp only [List.map_cons]
    cases hf : f j with
    | int x =>
      rw [(hj x).mp hf]
      simp only [intsOf, ih]
    | _ =>
      cases hg : g j with
      | int x => have := (hj x).mpr hg; rw [hf] at this; cases this
      | _ => rfl

section
variable {Kc : List Nat} {m : Mem}

theorem viewMem_blocks (b : BlockId) : (viewMem Kc m).blocks b = (m.blocks b).map (litBlk Kc m) := rfl

theorem litAt_int {blk : Block} {j : Nat} {x : BitVec 8} : litAt Kc m blk j = .int x ↔ blk.contents j = .int x := by
  rcases litAt_cases (Kc := Kc) (m := m) blk j with e | ⟨p, k, e₁, e₂, -⟩
  · rw [e]
  · rw [e₁, e₂]; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩

/-- **The view's entry memory holds the same integer cells.** -/
theorem cellValAt_viewMem (b : BlockId) (off n : Nat) (s : Bool) (al : Nat) :
    cellValAt (viewMem Kc m) b off n s al = cellValAt m b off n s al := by
  unfold cellValAt
  rw [viewMem_blocks]
  cases m.blocks b with
  | none => rfl
  | some blk =>
    simp only [Option.map_some]
    have e : intsOf (getBytes (litBlk Kc m blk) off n) = intsOf (getBytes blk off n) :=
      intsOf_map_congr _ fun j _ x => litAt_int
    show (if ReadOK blk off n al then _ else _) = _
    rw [e]

/-- **The view's entry memory holds the pointer cells made literal.** -/
theorem ptrCellAt_viewMem (b : BlockId) (off al : Nat) :
    ptrCellAt (viewMem Kc m) b off al = (ptrCellAt m b off al).map (litPtr Kc m) := by
  unfold ptrCellAt
  rw [viewMem_blocks]
  cases m.blocks b with
  | none => rfl
  | some blk =>
    simp only [Option.map_some]
    by_cases hr : ReadOK blk off 8 al
    · have hr' : ReadOK (litBlk Kc m blk) off 8 al := hr
      simp only [hr, hr', ↓reduceIte]
      cases e : wholePtr (getBytes blk off 8) with
      | none => exact wholePtr_litBlk_none e
      | some p =>
        rw [getBytes_litBlk_whole (ReadOK.readableW hr) e, wholePtr_frags]; rfl
    · have hr' : ¬ ReadOK (litBlk Kc m blk) off 8 al := hr
      simp only [hr, hr', ↓reduceIte, Option.map_none]

end

/-! ### Blocks the view leaves as they were -/

theorem cellValAt_congr_blocks {m₁ m : Mem} {b : BlockId} (e : m₁.blocks b = m.blocks b) (off n : Nat) (s : Bool)
    (al : Nat) : cellValAt m₁ b off n s al = cellValAt m b off n s al := by
  unfold cellValAt; rw [e]

theorem ptrCellAt_congr_blocks {m₁ m : Mem} {b : BlockId} (e : m₁.blocks b = m.blocks b) (off al : Nat) :
    ptrCellAt m₁ b off al = ptrCellAt m b off al := by
  unfold ptrCellAt; rw [e]

section
variable {K : KG} {Kc : List Nat} {M₀ M₁ V₁ : Mem}

/-- **A block the view leaves as it was at entry**: the real block keeps
its attributes, its bytes related to the literal entry block's. -/
theorem MRel.block_kept (h₁ : MRel K M₁ V₁) {b : BlockId} (hv : V₁.blocks b = (viewMem Kc M₀).blocks b) :
    (M₀.blocks b = none → M₁.blocks b = none) ∧
      ∀ blk₀, M₀.blocks b = some blk₀ → ∃ c, M₁.blocks b = some { blk₀ with contents := c } ∧
        ∀ j, ByteRelAt K M₁ { blk₀ with contents := c } (litAt Kc M₀ blk₀) j := by
  rw [viewMem_blocks] at hv
  rcases h₁.blocks b with ⟨hm, hvb⟩ | ⟨blk, blkv, hm, hvb, cs, rfl, hc, -⟩
  · refine ⟨fun _ => hm, fun blk₀ h0 => ?_⟩
    rw [hvb, h0] at hv; cases hv
  · rw [hvb] at hv
    refine ⟨fun h0 => (by rw [h0] at hv; cases hv), fun blk₀ h0 => ?_⟩
    rw [h0] at hv
    have e := Option.some.inj hv
    -- `blk` is `blk₀` but for its bytes, its view bytes the literal ones
    have e' : cs = litAt Kc M₀ blk₀ := congrArg Block.contents e
    have hblk : blk = { blk₀ with contents := blk.contents } := by
      have := congrArg (fun B : Block => { B with contents := blk.contents }) e
      exact this
    refine ⟨blk.contents, hm.trans (congrArg some hblk), fun j => ?_⟩
    rw [← hblk, ← e']; exact hc j

/-- **A byte that was no pointer fragment is kept**, in a block the view
leaves as it was. -/
theorem MRel.byte_kept (h₁ : MRel K M₁ V₁) {b : BlockId} (hv : V₁.blocks b = (viewMem Kc M₀).blocks b)
    {blk₀ blk₁ : Block} (h₀ : M₀.blocks b = some blk₀) (hb₁ : M₁.blocks b = some blk₁) {j : Nat}
    (hn : ∀ p k, blk₀.contents j ≠ .frag p k) : blk₁.contents j = blk₀.contents j := by
  obtain ⟨c, hc, hr⟩ := (h₁.block_kept hv).2 blk₀ h₀
  rw [hc] at hb₁; cases hb₁
  have hl : litAt Kc M₀ blk₀ j = blk₀.contents j := by
    rcases litAt_cases (Kc := Kc) (m := M₀) blk₀ j with e | ⟨p, k, e, -⟩
    · exact e
    · exact absurd e (hn p k)
  rcases hr j with (⟨e, -⟩ | ⟨p, pv, k, -, e, -⟩) | ⟨-, e⟩
  · exact e.trans hl
  · rw [hl] at e; exact absurd e (hn pv k)
  · exact e.trans hl

/-- **An integer cell of a block the view leaves as it was is kept.** -/
theorem MRel.cellValAt_kept (h₁ : MRel K M₁ V₁) {b : BlockId} (hv : V₁.blocks b = (viewMem Kc M₀).blocks b)
    {off n : Nat} {s : Bool} {al : Nat} {v : Int} (h₀ : cellValAt M₀ b off n s al = some v) :
    cellValAt M₁ b off n s al = some v :=
  h₁.cellValAt_of_view ((cellValAt_congr_blocks hv off n s al).trans ((cellValAt_viewMem b off n s al).trans h₀))

/-- **A pointer cell of a block the view leaves as it was** holds a pointer
related to the literal form of the one it held. -/
theorem MRel.ptrCellAt_kept (h₁ : MRel K M₁ V₁) {b : BlockId} (hv : V₁.blocks b = (viewMem Kc M₀).blocks b)
    {off al : Nat} {q : Ptr} (h₀ : ptrCellAt M₀ b off al = some q) :
    ∃ q', ptrCellAt M₁ b off al = some q' ∧ PRel K M₁ q' (litPtr Kc M₀ q) :=
  h₁.ptrCellAt_of_view ((ptrCellAt_congr_blocks hv off al).trans (by rw [ptrCellAt_viewMem, h₀]; rfl))

end

end VerifiedCC.Logic.VCG
