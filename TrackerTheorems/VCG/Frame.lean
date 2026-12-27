/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Chain
import TrackerTheorems.Logic.Bits
import TrackerTheorems.Logic.CastCall

/-!
# The symbolic frame of a call

`Fr0B heap L m₀ sc A σ M`: in the memory `M` of a call from the caller's memory
`m₀`, with the activation `A`, the open scopes `sc` (`Chain`), the
locals and parameters named in the slots `σ` hold their values. A slot
is a name, its block, its layout (`Lay`: an integer
cell of `n` bytes, signed if `sg`, aligned to `al`, or a pointer cell)
and its value (`SV`: an integer, a pointer, or none known). The memory
is sound (`MemOK`). A read or write at a type checks the type has the
slot's layout (`LayOK`).

* The value of a read of a slot's variable is the slot's (`Fr0.pureVal`
  through `Fr0.readVal` for an integer, `Fr0.ptrVal` through `readPtr`
  and `ptrCellAt` for a pointer).
* An assignment to an integer slot: `Fr0.asg` gives the assignment's
  premises (`Asg`) in the memory before it, and `Fr0.store` the frame
  after it with the slot updated; a declaration with no initialiser
  (`Fr0.reset`) updates the slot.
* Writes to the caller's objects have no statement rule: a proof that
  updates the caller's memory and the current one alike gets the
  frame's chain by `Chain.setMem_lt`, and must itself show `MemOK` of the
  new memory and that the tracked slots are kept.
* Entering a block (`Fr0.alloc`) opens a scope with a slot per object;
  its end (`Fr0.pop`) closes it and drops them. With no scope left the
  caller's memory is kept (`Fr0.close`); the scopes a `return` frees are
  `scopesOf`, so `Fr0.ret` gives `Keeps` and `MemOK` of the returned
  memory.
* The entry of a function (`Fr0.entry`) opens the parameters' scope.

The caller's memory `m₀` is the one the call keeps: a write through a
pointer to one of the caller's blocks is made on both (`Chain.setMem_lt`).

The public frame is `FrB heap L m₀ A S M`: `S` the open scopes, innermost
first, each `⟨c, k, σ⟩` its first block `c`, its number of blocks `k`
and its slots `σ`. Its operations are those of `Fr0` over `flat S`
(the slots) and `bounds S` (the scopes, outermost first): `Fr.alloc`
pushes a scope, `Fr.pop` frees the innermost one, `Fr.ret` needs the
continuation's scopes to be `scopes S`, and `Fr.entry` gives the
parameters' scope. A rule's continuation takes any memory with the frame
(`∀ M', Fr .. M' → ..`), so the memory stays opaque.
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- A slot's layout: an integer cell of `n` bytes, signed if `sg`,
aligned to `al`, a pointer cell (8 bytes, aligned to 8), or an object
of `n` bytes aligned to `al` (`obj`: a structure or array local, or any
local whose bytes the frame does not track), whose contents are cell
facts on the memory, not the slot's value. -/
inductive Lay where
  | int (n : Nat) (sg : Bool) (al : Nat)
  | ptr
  | obj (n : Nat) (al : Nat)
  deriving DecidableEq, Repr

/-- A slot's value: an integer, a pointer, or not known (indeterminate,
or not tracked). -/
inductive SV where
  | int (z : Int)
  | ptr (q : Ptr)
  | undef

/-- **A slot**: a local or parameter `x` at block `b`, of layout `lay`,
holding `v`. A read or write of `x` at a type checks the type has the
layout (`LayOK`). -/
structure Slot where
  x : String
  b : BlockId
  lay : Lay
  v : SV

/-- The layout of a scalar lvalue of type `ty`, the access of a whole
slot's read or write. No such access names an object slot (`obj`) as a
whole: its bytes are written through its members and elements
(`reach_vcg_assignObj`), and its size and alignment come from the
declaration (`DeclsOK`, `LocalObj`). -/
def LayOK (L : Linked) (A : Act) (ty : QualType) : Lay → Prop
  | .int n sg al => intTy ty = true ∧ accessOf L.target (L.enums A.unit) ty = some (.int n sg, al)
  | .ptr => ptrTy ty = true ∧ accessOf L.target (L.enums A.unit) ty = some (.ptr, 8)
  | .obj _ _ => False

/-- What the cell holds. -/
def SVOK (M : Mem) (b : BlockId) : Lay → SV → Prop
  | .int n sg al, .int z => CellAt M b n al ∧ cellVal M b n sg al = some z
  | .int n _ al, .undef => CellAt M b n al
  | .ptr, .ptr q => ptrCellAt M b 0 8 = some q ∧ SlotAt M b 0 8 8
  | .ptr, .undef => SlotAt M b 0 8 8
  | .obj n al, .undef => CellAt M b n al
  | _, _ => False

/-- **A slot holds in `M`.** -/
structure SlotOK (L : Linked) (A : Act) (M : Mem) (s : Slot) : Prop where
  loc : A.locals s.x = some s.b
  vol : declVol ⟨L, A⟩ (.local s.x) = false
  val : SVOK M s.b s.lay s.v

/-- **The symbolic frame over a flat list of slots**, the scopes `sc`
outermost first (`Fr` is the frame of the module documentation). -/
structure Fr0B (heap : Bool) (L : Linked) (m₀ : Mem) (sc : List (BlockId × Nat)) (A : Act) (σ : List Slot) (M : Mem) :
    Prop where
  ok : MemOK M
  chain : ChainB heap m₀ sc M
  slots : ∀ s ∈ σ, SlotOK L A M s
  live : ∀ s ∈ σ, ∃ c k, (c, k) ∈ sc ∧ c ≤ s.b ∧ s.b < c + k
  nodup : (σ.map Slot.b).Nodup

/-- **The symbolic frame of a run with no heap or external call**: its
chain's links `Keeps`, so a return keeps the caller's memory
(`Fr0B.ret` gives `Keeps`). A run that may call `malloc`, `free` or the
environment's output has `Fr0B true`, whose links are `KeepsH`. -/
abbrev Fr0 (L : Linked) (m₀ : Mem) (sc : List (BlockId × Nat)) (A : Act) (σ : List Slot) (M : Mem) : Prop :=
  Fr0B false L m₀ sc A σ M

/-! ### Slot lists -/

/-- The slot named `x`. -/
def lookL (σ : List Slot) (x : String) : Option Slot := σ.find? (·.x == x)

/-- The slots named `x` given the value `v` (every one; in a valid frame's
list there is at most one). -/
def updL (σ : List Slot) (x : String) (v : SV) : List Slot :=
  σ.map fun s => if s.x = x then { s with v := v } else s

theorem lookL_mem {σ : List Slot} {x : String} {s : Slot} (h : lookL σ x = some s) : s ∈ σ ∧ s.x = x := by
  unfold lookL at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem updL_map_b (σ : List Slot) (x : String) (v : SV) : (updL σ x v).map Slot.b = σ.map Slot.b := by
  unfold updL; induction σ with
  | nil => rfl
  | cons s σ ih => simp only [List.map_cons, List.map_map] at ih ⊢; split <;> simp_all

theorem mem_updL {σ : List Slot} {x : String} {v : SV} {s' : Slot} (h : s' ∈ updL σ x v) :
    ∃ s ∈ σ, s'.b = s.b ∧ s'.x = s.x ∧ s'.lay = s.lay ∧ (s'.v = s.v ∨ (s.x = x ∧ s'.v = v)) := by
  unfold updL at h
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp h
  refine ⟨s, hs, ?_⟩
  split <;> simp_all

/-- Two slots of a frame at one block are one. -/
theorem slot_eq_of_b {σ : List Slot} (hn : (σ.map Slot.b).Nodup) {s t : Slot} (hs : s ∈ σ) (ht : t ∈ σ)
    (hb : s.b = t.b) : s = t := by
  induction σ with
  | nil => cases hs
  | cons u σ ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hn
    rcases List.mem_cons.mp hs with h1 | hs' <;> rcases List.mem_cons.mp ht with h2 | ht'
    · rw [h1, h2]
    · subst h1; exact absurd ⟨t, ht', hb.symm⟩ hn.1
    · subst h2; exact absurd ⟨s, hs', hb⟩ hn.1
    · exact ih hn.2 hs' ht'

/-! ### Cells kept -/

theorem slotAt_eqB {M M' : Mem} {b : BlockId} {off n al : Nat} (he : M'.blocks b = M.blocks b)
    (h : SlotAt M b off n al) : SlotAt M' b off n al := by
  obtain ⟨blk, hb, h1, h2⟩ := h; exact ⟨blk, he.trans hb, h1, h2⟩

/-- A pointer slot's cell is a writable slot. -/
theorem SVOK.slotAt {M : Mem} {b : BlockId} {v : SV} (h : SVOK M b .ptr v) : SlotAt M b 0 8 8 := by
  cases v <;> simp only [SVOK] at h
  all_goals first | exact h.2 | exact h | exact h.elim

theorem SVOK.of_blocks {M M' : Mem} {b : BlockId} {l : Lay} {v : SV} (h : SVOK M b l v)
    (he : M'.blocks b = M.blocks b) : SVOK M' b l v := by
  cases l <;> cases v <;> simp only [SVOK] at h ⊢
  all_goals first
    | exact ⟨cellAt_eqB he h.1, by rw [cellVal_eqB he]; exact h.2⟩
    | exact ⟨by rw [ptrCellAt_eqB he]; exact h.1, slotAt_eqB he h.2⟩
    | exact cellAt_eqB he h
    | exact slotAt_eqB he h
    | exact h.elim

/-- An object slot's block is a cell of its size and alignment. -/
theorem SVOK.objCell {M : Mem} {b : BlockId} {n al : Nat} {v : SV} (h : SVOK M b (.obj n al) v) : CellAt M b n al := by
  cases v <;> simp only [SVOK] at h; exact h

theorem SVOK.cellAt {M : Mem} {b : BlockId} {n : Nat} {sg : Bool} {al : Nat} {v : SV}
    (h : SVOK M b (.int n sg al) v) : CellAt M b n al := by
  cases v <;> simp only [SVOK] at h
  all_goals first | exact h.1 | exact h

section
variable {heap : Bool} {L : Linked} {m₀ : Mem} {sc : List (BlockId × Nat)} {A : Act} {σ : List Slot} {M : Mem}

/-- A write into the block of slot `s` alone, the slot's new contents
`v`: the frame with the slot updated. -/
theorem Fr0B.setMem (hF : Fr0B heap L m₀ sc A σ M) {s : Slot} (hs : s ∈ σ) (off : Nat) (bs : List AByte) {v : SV}
    (hv : SVOK (VerifiedCC.Logic.setMem M s.b off bs) s.b s.lay v) (hbs : AmbJoin M (BytesAmb bs) := by amb_none) :
    Fr0B heap L m₀ sc A (updL σ s.x v) (VerifiedCC.Logic.setMem M s.b off bs) := by
  obtain ⟨c, k, hck, h1, h2⟩ := hF.live s hs
  refine ⟨hF.ok.setMem (hF.chain.live hck h1 h2).2 off bs hbs, hF.chain.setMem hck h1 h2 off bs, ?_, ?_, ?_⟩
  · intro s' hs'
    obtain ⟨t, ht, eb, ex, el, ev⟩ := mem_updL hs'
    have hOK := hF.slots t ht
    refine ⟨eb ▸ ex ▸ hOK.loc, ex ▸ hOK.vol, ?_⟩
    by_cases hst : t.b = s.b
    · have e := slot_eq_of_b hF.nodup ht hs hst
      subst e
      rcases ev with ev | ⟨-, ev⟩
      · -- the slot named `s.x` is `s` itself, so `updL` set it
        have : s'.v = v := by
          unfold updL at hs'
          obtain ⟨u, hu, hu'⟩ := List.mem_map.mp hs'
          have hub : u.b = t.b := by rw [← eb, ← hu']; split <;> rfl
          have := slot_eq_of_b hF.nodup hu ht hub
          subst this; rw [← hu']; simp
        rw [eb, el, this]; exact hv
      · rw [eb, el, ev]; exact hv
    · rcases ev with ev | ⟨ex', -⟩
      · rw [eb, el, ev]; exact hOK.val.of_blocks (setMem_blocks_ne hst)
      · exfalso
        have := hF.slots s hs
        have h1 := hOK.loc; rw [ex', this.loc] at h1; exact hst (Option.some.inj h1).symm
  · intro s' hs'
    obtain ⟨t, ht, eb, -⟩ := mem_updL hs'
    rw [eb]; exact hF.live t ht
  · rw [updL_map_b]; exact hF.nodup

/-- **A call that kept the memory** (`Keeps M M'`, the memory after
it sound): the frame holds in its memory. -/
theorem Fr0B.keeps (hF : Fr0B heap L m₀ sc A σ M) {M' : Mem} (hk : Keeps M M') (hok : MemOK M') : Fr0B heap L m₀ sc A σ M' :=
  ⟨hok, hF.chain.keepsEnd hk, fun s hs => by
    have h := hF.slots s hs
    exact ⟨h.loc, h.vol, h.val.of_blocks (hk.old _ (by
      obtain ⟨c, k, hck, h1, h2⟩ := hF.live s hs
      have := (hF.chain.bounds c k hck).2; bomega))⟩, hF.live, hF.nodup⟩

/-! ### Reads -/

/-- **The value of an integer slot's variable.** -/
theorem Fr0B.readVal (hF : Fr0B heap L m₀ sc A σ M) {x : String} {s : Slot} (hl : lookL σ x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType}
    (hlo : LayOK L A t (.int n sg al)) :
    VerifiedCC.Logic.readVal ⟨L, A⟩ M (.local x) t = some z := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have h := hF.slots s hs
  have hva := h.val
  rw [hlay] at hva; rw [hv] at hva
  rw [readVal_eq hlo.1 h.vol h.loc hlo.2]; exact hva.2

/-- **A read of an integer slot's variable**, `x` as an rvalue. -/
theorem Fr0B.pureVal (hF : Fr0B heap L m₀ sc A σ M) {x : String} {s : Slot} (hl : lookL σ x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t t' : QualType}
    (hlo : LayOK L A t (.int n sg al)) {l₁ l₂ : SrcPos} {f₁ f₂ : Bool} {rp : List ConvKind} {c : ValueCat} :
    VerifiedCC.Logic.pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) f₁ f₂ rp) t' c l₂) =
      some z := by
  simp only [VerifiedCC.Logic.pureVal]; exact hF.readVal hl hlay hv hlo

/-- **A read of a pointer slot's variable.** -/
theorem Fr0B.ptrVal (hF : Fr0B heap L m₀ sc A σ M) {x : String} {s : Slot} (hl : lookL σ x = some s) (hlay : s.lay = .ptr)
    {q : Ptr} (hv : s.v = .ptr q) {t t' : QualType} (hlo : LayOK L A t .ptr) {l₁ l₂ : SrcPos} {f₁ f₂ : Bool}
    {rp : List ConvKind} {c : ValueCat} :
    VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) f₁ f₂ rp) t' c l₂) =
      some q := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have h := hF.slots s hs
  have hva := h.val
  rw [hlay] at hva; rw [hv] at hva
  have hq : ptrCellAt M s.b 0 8 = some q := hva.1
  simp [VerifiedCC.Logic.ptrVal, readPtr, hlo.1, h.vol, refBlock, h.loc, hlo.2, hq]

/-! ### Writes -/

/-- **An assignment to an integer slot's variable**: the premises of
`exec_assignStmt` from the slot. -/
theorem Fr0B.asg (hF : Fr0B heap L m₀ sc A σ M) {x : String} {s : Slot} (hl : lookL σ x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType} (hlo : LayOK L A t (.int n sg al)) {l : SrcPos}
    {rhs : Ast.Expr} {v : Int}
    (hv : VerifiedCC.Logic.pureVal ⟨L, A⟩ M rhs = some v) :
    Asg ⟨L, A⟩ M (.mk (.var (.local x)) t .lvalue l) rhs s.b n sg al v := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have h := hF.slots s hs
  have hva := h.val
  rw [hlay] at hva
  exact ⟨⟨_, _, _, rfl, h.loc, hlo.1, h.vol, hlo.2⟩, hva.cellAt, hv⟩

/-- **A store into an integer slot**: the slot holds the value stored,
wrapped to its cell. -/
theorem Fr0B.store (hF : Fr0B heap L m₀ sc A σ M) {x : String} {s : Slot} (hl : lookL σ x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) (v : Int) :
    Fr0B heap L m₀ sc A (updL σ x (.int (wrapInt sg n v))) (VerifiedCC.Logic.storeMem M s.b n v) := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hc : CellAt M s.b n al := by have := (hF.slots s hs).val; rw [hlay] at this; exact this.cellAt
  rw [storeMem_eq_setMem]
  refine hF.setMem hs 0 _ ?_
  rw [hlay, ← storeMem_eq_setMem]
  exact ⟨cellAt_storeMem hc, cellVal_storeMem' hc v⟩

/-- **A declaration with no initialiser** of a slot's object: the slot's
value is not known. -/
theorem Fr0B.reset (hF : Fr0B heap L m₀ sc A σ M) {x : String} {s : Slot} (hl : lookL σ x = some s) {n' : Nat} {M' : Mem}
    (hr : ResetOf M s.b n' M') : Fr0B heap L m₀ sc A (updL σ x .undef) M' := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hval := (hF.slots s hs).val
  have hcell : SVOK M' s.b s.lay .undef := by
    cases hlay : s.lay with
    | int n sg al => rw [hlay] at hval; exact resetOf_cellAt hr hval.cellAt
    | ptr => rw [hlay] at hval; exact slotAt_resetOf hval.slotAt hr
    | obj n al => rw [hlay] at hval; exact resetOf_cellAt hr hval.objCell
  rcases hr with rfl | ⟨blk, hb, -, -, rfl⟩
  · -- the bytes kept
    refine ⟨hF.ok, hF.chain, fun s' hs' => ?_, fun s' hs' => ?_, by rw [updL_map_b]; exact hF.nodup⟩
    · obtain ⟨t, ht, eb, ex, el, ev⟩ := mem_updL hs'
      have hOK := hF.slots t ht
      refine ⟨eb ▸ ex ▸ hOK.loc, ex ▸ hOK.vol, ?_⟩
      rcases ev with ev | ⟨ex', ev⟩
      · rw [eb, el, ev]; exact hOK.val
      · have h1 := hOK.loc; rw [ex', (hF.slots s hs).loc] at h1
        have := slot_eq_of_b hF.nodup ht hs (Option.some.inj h1).symm
        subst this
        rw [eb, el, ev]; exact hcell
    · obtain ⟨t, ht, eb, -⟩ := mem_updL hs'; rw [eb]; exact hF.live t ht
  · have e : M.update s.b (Mem.setBytes blk 0 (List.replicate n' .undef)) =
        VerifiedCC.Logic.setMem M s.b 0 (List.replicate n' .undef) := by
      simp [VerifiedCC.Logic.setMem, hb]
    rw [e] at hcell ⊢
    exact hF.setMem hs 0 _ hcell

/-! ### Scopes -/

/-- The size and alignment of a layout's object. -/
def Lay.size : Lay → Nat
  | .int n _ _ => n
  | .ptr => 8
  | .obj n _ => n

/-- The alignment of a layout's object. -/
def Lay.al : Lay → Nat
  | .int _ _ al => al
  | .ptr => 8
  | .obj _ al => al

/-- **The declarations of a block**, of layouts `ds`: each name a local
of the activation, an automatic object (`LocalObj`) of its layout's size
and alignment, not volatile. -/
def DeclsOK (L : Linked) (A : Act) : List String → List Lay → Prop
  | [], [] => True
  | x :: xs, l :: ds => (∃ lv, A.localVar x = some lv ∧
      LocalObj L.target (L.comps A.unit) (L.enums A.unit) lv l.size l.al) ∧
      declVol ⟨L, A⟩ (.local x) = false ∧ DeclsOK L A xs ds
  | _, _ => False

/-- The slots of a block's objects, from block `b`, of no value known. -/
def newSlots : List String → List Lay → BlockId → List Slot
  | x :: xs, l :: ds, b => ⟨x, b, l, .undef⟩ :: newSlots xs ds (b + 1)
  | _, _, _ => []

theorem DeclsOK.length {L : Linked} {A : Act} : ∀ {xs : List String} {ds : List Lay},
    DeclsOK L A xs ds → ds.length = xs.length
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by simp [h.2.2.length]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem DeclsOK.obj {L : Linked} {A : Act} : ∀ {xs : List String} {ds : List Lay},
    DeclsOK L A xs ds → ∀ x ∈ xs, ∃ lv n al, A.localVar x = some lv ∧ LocalObj L.target (L.comps A.unit) (L.enums A.unit) lv n al
  | [], [], _ => fun _ h => by cases h
  | y :: xs, l :: ds, h => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨lv, h1, h3⟩ := h.1; exact ⟨lv, _, _, h1, h3⟩
    · exact h.2.2.obj x hx
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- A slot of a block's objects. -/
theorem mem_newSlots {L : Linked} {A : Act} : ∀ {xs : List String} {ds : List Lay} {b : BlockId} {s : Slot},
    DeclsOK L A xs ds → s ∈ newSlots xs ds b → ∃ i, ∃ hi : i < xs.length, s.x = xs[i] ∧ s.b = b + i ∧ s.v = .undef ∧
      (∃ lv, A.localVar s.x = some lv ∧
        LocalObj L.target (L.comps A.unit) (L.enums A.unit) lv s.lay.size s.lay.al) ∧
      declVol ⟨L, A⟩ (.local s.x) = false
  | [], [], _, _, _, h => by cases h
  | y :: xs, l :: ds, b, s, h, hs => by
    simp only [newSlots] at hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨0, by simp, rfl, by simp, rfl, h.1, h.2.1⟩
    · obtain ⟨i, hi, h1, h2, h3, h4⟩ := mem_newSlots h.2.2 hs
      exact ⟨i + 1, by simp; omega, by simpa using h1, by rw [h2]; bomega, h3, h4⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem newSlots_map_b : ∀ (xs : List String) (ds : List Lay) (b : BlockId),
    ∀ c ∈ (newSlots xs ds b).map Slot.b, b ≤ c ∧ c < b + xs.length
  | [], _, _ => by simp [newSlots]
  | _ :: _, [], _ => by simp [newSlots]
  | y :: xs, l :: ds, b => by
    intro c hc
    simp only [newSlots, List.map_cons, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · have := newSlots_map_b xs ds (b + 1) c hc; simp; bomega

theorem newSlots_nodup : ∀ (xs : List String) (ds : List Lay) (b : BlockId),
    ((newSlots xs ds b).map Slot.b).Nodup
  | [], _, _ => by simp [newSlots]
  | _ :: _, [], _ => by simp [newSlots]
  | y :: xs, l :: ds, b => by
    simp only [newSlots, List.map_cons, List.nodup_cons]
    exact ⟨fun h => by have := newSlots_map_b xs ds (b + 1) b h; bomega, newSlots_nodup xs ds (b + 1)⟩

section
variable {heap : Bool} {L : Linked} {m₀ : Mem} {sc : List (BlockId × Nat)} {A : Act} {σ : List Slot} {M : Mem}

theorem Fr0B.slot_lt (hF : Fr0B heap L m₀ sc A σ M) {s : Slot} (hs : s ∈ σ) : s.b < M.next := by
  obtain ⟨c, k, hck, h1, h2⟩ := hF.live s hs
  have := (hF.chain.bounds c k hck).2; bomega

/-- **Entering a block**, its objects declared `ds` (`DeclsOK`), of
names not among the slots': the block's allocation (the premise of
`exec_block`) and the frame with a scope opened and a slot per object. -/
theorem Fr0B.alloc (hF : Fr0B heap L m₀ sc A σ M) {xs : List String} {ds : List Lay} (hd : DeclsOK L A xs ds)
    (hnd : xs.Nodup) (hnew : ∀ s ∈ σ, s.x ∉ xs) :
    ∃ M', AllocLocals L A M xs (bindFrom A xs M.next) M' (List.range' M.next xs.length) ∧
      Fr0B heap L m₀ (sc ++ [(M.next, xs.length)]) (bindFrom A xs M.next) (σ ++ newSlots xs ds M.next) M' := by
  obtain ⟨M', hal, hp, hc, hok⟩ := allocLocals_memOK hd.obj hF.ok
  have hvol : ∀ y, declVol ⟨L, bindFrom A xs M.next⟩ (.local y) = declVol ⟨L, A⟩ (.local y) := by
    intro y; simp [declVol]
  have hnewc : ∀ s ∈ newSlots xs ds M.next, CellAt M' s.b s.lay.size s.lay.al := by
    intro s hs
    obtain ⟨i, hi, hx, hb, -, ⟨lv, hlv, hobj⟩, -⟩ := mem_newSlots hd hs
    rw [hb]; exact hc i hi (hx ▸ hlv) hobj
  refine ⟨M', hal, hok, ChainB.push' hF.chain hp ?_ hok.fresh, ?_, ?_, ?_⟩
  · intro b h1 h2
    obtain ⟨i, rfl⟩ : ∃ i, b = M.next + i := ⟨b - M.next, by bomega⟩
    have hi : i < xs.length := by bomega
    obtain ⟨lv, n, al, hlv, hobj⟩ := hd.obj xs[i] (List.getElem_mem hi)
    obtain ⟨blk, hb, hok'⟩ := hc i hi hlv hobj
    exact ⟨blk, hb, hok'.2.1⟩
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · have h := hF.slots s hs
      have hlt := hF.slot_lt hs
      refine ⟨?_, by rw [hvol]; exact h.vol, h.val.of_blocks (hp.old _ hlt)⟩
      rw [bindFrom_locals_not _ (hnew s hs)]; exact h.loc
    · obtain ⟨i, hi, hx, hb, hv, -, hvl⟩ := mem_newSlots hd hs
      refine ⟨by rw [hx, hb]; exact bindFrom_locals _ i hi hnd, by rw [hvol]; exact hvl, ?_⟩
      have := hnewc s hs
      rw [hv]; cases hsl : s.lay with
      | int n sg al => rw [hsl] at this; exact this
      | ptr => rw [hsl] at this; exact slotAt_of_cellAt this
      | obj n al => rw [hsl] at this; exact this
  · intro s hs
    rcases List.mem_append.mp hs with hs | hs
    · obtain ⟨c, k, hck, h1, h2⟩ := hF.live s hs
      exact ⟨c, k, List.mem_append_left _ hck, h1, h2⟩
    · obtain ⟨i, hi, -, hb, -⟩ := mem_newSlots hd hs
      exact ⟨M.next, xs.length, by simp, by rw [hb]; bomega, by rw [hb]; bomega⟩
  · rw [List.map_append]
    refine List.nodup_append.mpr ⟨hF.nodup, newSlots_nodup xs ds M.next, ?_⟩
    intro a ha b hb e
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ha
    have := hF.slot_lt hs
    have := (newSlots_map_b xs ds M.next b hb).1
    bomega

/-- **The end of a block**: its scope closed, its objects' slots dropped. -/
theorem Fr0B.pop {c k : Nat} (hF : Fr0B heap L m₀ (sc ++ [(c, k)]) A σ M) :
    Fr0B heap L m₀ sc A (σ.filter (fun s => decide (s.b < c))) (M.freeAll (List.range' c k)) := by
  have hmem : (c, k) ∈ sc ++ [(c, k)] := by simp
  refine ⟨hF.ok.freeAll_alive List.nodup_range' fun b hb => ?_, hF.chain.pop, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hb
    exact (hF.chain.live hmem h1 h2).1
  · obtain ⟨hs, hlt⟩ := List.mem_filter.mp hs
    have h := hF.slots s hs
    have hn : s.b ∉ List.range' c k := fun h' => by
      have := (List.mem_range'_1.mp h').1; simp at hlt; bomega
    exact ⟨h.loc, h.vol, h.val.of_blocks (freeAll_blocks_notMem _ _ hn)⟩
  · obtain ⟨hs, hlt⟩ := List.mem_filter.mp hs
    obtain ⟨c', k', hck, h1, h2⟩ := hF.live s hs
    rcases List.mem_append.mp hck with hck | hck
    · exact ⟨c', k', hck, h1, h2⟩
    · simp at hck; obtain ⟨rfl, rfl⟩ := hck; simp at hlt; exact absurd h1 (by bomega)
  · exact (hF.nodup.sublist (List.filter_sublist.map _))

/-- The blocks a `return` frees, innermost scope first. -/
def scopesOf (sc : List (BlockId × Nat)) : List BlockId :=
  (sc.reverse.map fun ck => List.range' ck.1 ck.2).flatten

/-- **All scopes closed**: the caller's memory kept, and the memory
sound. -/
theorem Fr0B.close : ∀ (n : Nat) {sc : List (BlockId × Nat)} {σ : List Slot} {M : Mem}, sc.length = n →
    Fr0B heap L m₀ sc A σ M → KeepsB heap m₀ (M.freeAll (scopesOf sc)) ∧ MemOK (M.freeAll (scopesOf sc))
  | 0, sc, σ, M, hn, hF => by
    rw [List.length_eq_zero_iff.mp hn] at hF ⊢; exact ⟨hF.chain.keeps, hF.ok⟩
  | n + 1, sc, σ, M, hn, hF => by
    rcases List.eq_nil_or_concat sc with rfl | ⟨sc', ⟨c, k⟩, rfl⟩
    · simp at hn
    rw [List.concat_eq_append] at hF ⊢
    have e : scopesOf (sc' ++ [(c, k)]) = List.range' c k ++ scopesOf sc' := by simp [scopesOf]
    rw [e, freeAll_append]
    exact Fr0B.close n (by simpa using hn) hF.pop

/-- **A `return`**: when the continuation's scopes are the frame's, the
memory with them freed keeps the caller's and is sound. -/
theorem Fr0B.ret (hF : Fr0B heap L m₀ sc A σ M) {k : Cont} (hk : k.scopes = scopesOf sc) :
    KeepsB heap m₀ (M.freeAll k.scopes) ∧ MemOK (M.freeAll k.scopes) := by
  rw [hk]; exact Fr0B.close _ rfl hF

end

end

/-! ### The entry -/

/-- **The parameters of a function**, with the arguments `vs` and the
layouts `ls`: each an integer parameter (`IntParam`, its argument in
range) or a pointer parameter (`PtrParam`), of that layout, not
volatile in the activation `A`. -/
def ParamsOK (L : Linked) (A : Act) : List Param → List Val → List Lay → Prop
  | [], [], [] => True
  | p :: ps, .int x :: vs, l :: ls => (∃ n sg, l = .int n sg n ∧ IntParam L.target p n sg ∧ Fits sg n x) ∧
      declVol ⟨L, A⟩ (.local p.var.name) = false ∧ ParamsOK L A ps vs ls
  | p :: ps, .ptr _ :: vs, l :: ls => (l = .ptr ∧ PtrParam L.target p) ∧
      declVol ⟨L, A⟩ (.local p.var.name) = false ∧ ParamsOK L A ps vs ls
  | _, _, _ => False

/-- A value as a slot's. -/
def svOf : Val → SV
  | .int x => .int x
  | .ptr q => .ptr q
  | _ => .undef

/-- The parameters' slots, from block `b`. -/
def entrySlots : List Param → List Val → List Lay → BlockId → List Slot
  | p :: ps, v :: vs, l :: ls, b => ⟨p.var.name, b, l, svOf v⟩ :: entrySlots ps vs ls (b + 1)
  | _, _, _, _ => []

section
variable {heap : Bool} {L : Linked}

theorem ParamsOK.argsFit {A : Act} {ps : List Param} {vs : List Val} {ls : List Lay} (h : ParamsOK L A ps vs ls) :
    ArgsFit L.target ps vs := by
  induction ps generalizing vs ls with
  | nil => cases vs <;> cases ls <;> first | exact .nil | exact h.elim
  | cons p ps ih =>
    cases vs with
    | nil => cases ls <;> exact h.elim
    | cons v vs =>
      cases ls with
      | nil => cases v <;> exact h.elim
      | cons l ls =>
        cases v with
        | int x => obtain ⟨⟨n, sg, -, hp, hx⟩, -, hr⟩ := h; exact .int hp hx (ih hr)
        | ptr q => obtain ⟨⟨-, hp⟩, -, hr⟩ := h; exact .ptr hp (ih hr)
        | _ => exact h.elim

theorem entrySlots_b : ∀ (ps : List Param) (vs : List Val) (ls : List Lay) (b : BlockId),
    ∀ s ∈ entrySlots ps vs ls b, b ≤ s.b ∧ s.b < b + vs.length
  | p :: ps, v :: vs, l :: ls, b => by
    intro s hs
    simp only [entrySlots, List.mem_cons] at hs
    rcases hs with rfl | hs
    · simp
    · have := entrySlots_b ps vs ls (b + 1) s hs; simp; bomega
  | [], _, _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by simp [entrySlots]

theorem entrySlots_nodup : ∀ (ps : List Param) (vs : List Val) (ls : List Lay) (b : BlockId),
    ((entrySlots ps vs ls b).map Slot.b).Nodup
  | p :: ps, v :: vs, l :: ls, b => by
    simp only [entrySlots, List.map_cons, List.nodup_cons]
    refine ⟨fun h => ?_, entrySlots_nodup ps vs ls (b + 1)⟩
    obtain ⟨s, hs, e⟩ := List.mem_map.mp h
    have := (entrySlots_b ps vs ls (b + 1) s hs).1; bomega
  | [], _, _, _ | _ :: _, [], _, _ | _ :: _, _ :: _, [], _ => by simp [entrySlots]

theorem entrySlots_loc : ∀ {ps : List Param} {vs : List Val} {ls : List Lay} {A₀ : Act} {b : BlockId},
    (ps.map (·.var.name)).Nodup → ∀ s ∈ entrySlots ps vs ls b, (bindFrom A₀ (ps.map (·.var.name)) b).locals s.x = some s.b
  | p :: ps, v :: vs, l :: ls, A₀, b, hnd => by
    intro s hs
    simp only [List.map_cons, List.nodup_cons] at hnd
    simp only [entrySlots, List.mem_cons] at hs
    simp only [List.map_cons, bindFrom]
    rcases hs with rfl | hs
    · rw [bindFrom_locals_not _ hnd.1]; simp [Act.bind]
    · exact entrySlots_loc hnd.2 s hs
  | [], _, _, _, _, _ | _ :: _, [], _, _, _, _ | _ :: _, _ :: _, [], _, _, _ => by simp [entrySlots]

theorem entrySlots_ok {A : Act} {u : Nat} : ∀ {ps : List Param} {vs : List Val} {ls : List Lay},
    ParamsOK L A ps vs ls → ∀ (m : Mem), ∀ s ∈ entrySlots ps vs ls m.next,
      SVOK (pushArgs (L.declTy u) m ps vs) s.b s.lay s.v ∧ (pushArgs (L.declTy u) m ps vs).isAlive s.b ∧
      declVol ⟨L, A⟩ (.local s.x) = false
  | p :: ps, v :: vs, l :: ls, h, m => by
    have hf : ArgsFit L.target (p :: ps) (v :: vs) := h.argsFit
    intro s hs
    simp only [entrySlots, List.mem_cons] at hs
    cases v with
    | int x =>
      obtain ⟨⟨n, sg, rfl, hp, hx⟩, hv, hr⟩ := h
      rcases hs with rfl | hs
      · have hc := pushArgs_cell (dt := L.declTy u) hf m 0 (by simp) (x := x) rfl hp
        simp only [Nat.add_zero] at hc
        obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hc
        exact ⟨⟨⟨blk, hb, hok⟩, hc⟩, ⟨blk, hb, hok.2.1⟩, hv⟩
      · have e : (pushVal m p.var.align (L.declTy u p.var.type) (.int x)).next = m.next + 1 := by
          simp [pushVal, pushCell_next]
        have := entrySlots_ok (u := u) hr (pushVal m p.var.align (L.declTy u p.var.type) (.int x)) s (by rw [e]; exact hs)
        simpa [pushArgs] using this
    | ptr q =>
      obtain ⟨⟨rfl, hp⟩, hv, hr⟩ := h
      rcases hs with rfl | hs
      · obtain ⟨hq, blk, hb, hok, hw⟩ := pushArgs_ptr (dt := L.declTy u) hf m 0 (by simp) (q := q) rfl
        simp only [Nat.add_zero] at hq hb hok hw
        exact ⟨⟨hq, blk, hb, hok, hw⟩, ⟨blk, hb, hok.2.1⟩, hv⟩
      · have e : (pushVal m p.var.align (L.declTy u p.var.type) (.ptr q)).next = m.next + 1 := by
          simp [pushVal]
        have := entrySlots_ok (u := u) hr (pushVal m p.var.align (L.declTy u p.var.type) (.ptr q)) s (by rw [e]; exact hs)
        simpa [pushArgs] using this
    | _ => exact h.elim
  | [], _, _, _, _ | _ :: _, [], _, _, _ | _ :: _, _ :: _, [], _, _ => by simp [entrySlots]

/-- **A function's entry**: the parameters' cells pushed on the caller's
sound memory `m` hold the arguments (`ParamsOK`), named in turn in the
activation; the frame is one scope, the parameters'. -/
theorem Fr0B.entry {u : Nat} {A₀ : Act} {m : Mem} {ps : List Param} {vs : List Val} {ls : List Lay} (hok : MemOK m)
    (hp : ParamsOK L (bindFrom A₀ (ps.map (·.var.name)) m.next) ps vs ls) (hnd : (ps.map (·.var.name)).Nodup)
    (hv : AmbJoin m (ValsAmb vs) := by amb_none) :
    Fr0B heap L m [(m.next, vs.length)] (bindFrom A₀ (ps.map (·.var.name)) m.next) (entrySlots ps vs ls m.next)
      (pushArgs (L.declTy u) m ps vs) := by
  have hf := hp.argsFit
  have hok' := MemOK.pushArgs (dt := L.declTy u) hf hok hv
  have hpu := pushArgs_pushed (dt := L.declTy u) hf m
  refine ⟨hok', .push (KeepsB.refl hok.fresh) hpu (fun b h1 h2 => ?_) (.top (KeepsB.refl hok'.fresh)),
    fun s hs => ?_, fun s hs => ?_, entrySlots_nodup ps vs ls m.next⟩
  · -- every pushed block is a parameter's
    obtain ⟨i, rfl⟩ : ∃ i, b = m.next + i := ⟨b - m.next, by bomega⟩
    have hi : i < vs.length := by bomega
    have : ∀ (ps : List Param) (vs : List Val) (ls : List Lay) (m : Mem) (A : Act), ParamsOK L A ps vs ls →
        ∀ i, i < vs.length → ∃ s ∈ entrySlots ps vs ls m.next, s.b = m.next + i := by
      intro ps vs ls m A h
      induction ps generalizing vs ls m with
      | nil => cases vs <;> cases ls <;> simp_all [ParamsOK]
      | cons p ps ih =>
        cases vs with
        | nil => cases ls <;> exact h.elim
        | cons v vs =>
          cases ls with
          | nil => cases v <;> exact h.elim
          | cons l ls =>
            have hr : ParamsOK L A ps vs ls := by cases v <;> first | exact h.2.2 | exact h.elim
            intro i hi
            cases i with
            | zero => exact ⟨⟨p.var.name, m.next, l, svOf v⟩, List.Mem.head _, by simp⟩
            | succ i =>
              have hn : (pushVal m p.var.align (L.declTy u p.var.type) v).next = m.next + 1 := by
                cases v <;> first | (simp [pushVal, pushCell_next]; done) | exact h.elim
              obtain ⟨s, hs, hb⟩ := ih vs ls (pushVal m p.var.align (L.declTy u p.var.type) v) hr i (by simpa using hi)
              rw [hn] at hs hb
              exact ⟨s, by simp [entrySlots, hs], by rw [hb]; bomega⟩
    obtain ⟨s, hs, hb⟩ := this ps vs ls m _ hp i hi
    rw [← hb]; exact (entrySlots_ok (u := u) hp m s hs).2.1
  · obtain ⟨h1, -, h4⟩ := entrySlots_ok (u := u) hp m s hs
    exact ⟨entrySlots_loc hnd s hs, h4, h1⟩
  · exact ⟨m.next, vs.length, by simp, (entrySlots_b ps vs ls m.next s hs).1, (entrySlots_b ps vs ls m.next s hs).2⟩

end

/-! ### Scopes of slots -/

/-- **A scope**: its first block `c`, its `k` blocks, and the slots of
its objects. -/
structure Scope where
  c : BlockId
  k : Nat
  σ : List Slot

/-- The slots of the scopes, innermost first. -/
def flat (S : List Scope) : List Slot := S.flatMap (·.σ)

/-- The scopes' blocks, outermost first (`Chain`'s order). -/
def bounds (S : List Scope) : List (BlockId × Nat) := (S.map fun s => (s.c, s.k)).reverse

/-- The blocks a `return` frees, innermost scope first. -/
def scopes (S : List Scope) : List BlockId := (S.map fun s => List.range' s.c s.k).flatten

/-- **The symbolic frame** (module documentation): the scopes `S`,
innermost first, each with the slots it tracks (`Fr0B.entry` and
`Fr0B.alloc` give each object of the scope its slot). -/
structure FrB (heap : Bool) (L : Linked) (m₀ : Mem) (A : Act) (S : List Scope) (M : Mem) : Prop where
  base : Fr0B heap L m₀ (bounds S) A (flat S) M
  within : ∀ s ∈ S, ∀ x ∈ s.σ, s.c ≤ x.b ∧ x.b < s.c + s.k

/-- **The symbolic frame of a run with no heap or external call**: the
frame whose return keeps the caller's memory (`FrB.ret` gives `Keeps`,
the frame of a call of a function that allocates nothing it keeps and
calls no external function). `FrB true` is the frame of a run that may
call the environment's heap and output functions (`KeepsH`). -/
abbrev Fr (L : Linked) (m₀ : Mem) (A : Act) (S : List Scope) (M : Mem) : Prop := FrB false L m₀ A S M

/-- The slot named `x`, the innermost. -/
def look (S : List Scope) (x : String) : Option Slot := lookL (flat S) x

/-- `updL` in every scope: the slots named `x` given the value `v` (in a
valid frame, one slot). -/
def upd (S : List Scope) (x : String) (v : SV) : List Scope := S.map fun s => { s with σ := updL s.σ x v }

@[simp] theorem flat_nil : flat [] = [] := rfl
@[simp] theorem flat_cons (s : Scope) (S : List Scope) : flat (s :: S) = s.σ ++ flat S := by simp [flat]
@[simp] theorem bounds_cons (s : Scope) (S : List Scope) : bounds (s :: S) = bounds S ++ [(s.c, s.k)] := by
  simp [bounds]
@[simp] theorem scopes_cons (s : Scope) (S : List Scope) : scopes (s :: S) = List.range' s.c s.k ++ scopes S := by
  simp [scopes]

theorem flat_upd (S : List Scope) (x : String) (v : SV) : flat (upd S x v) = updL (flat S) x v := by
  induction S with
  | nil => rfl
  | cons s S ih => simp only [upd, List.map_cons] at ih ⊢; rw [flat_cons, flat_cons, ih]; simp [updL]

theorem bounds_upd (S : List Scope) (x : String) (v : SV) : bounds (upd S x v) = bounds S := by
  simp [bounds, upd, Function.comp_def]

theorem scopes_bounds (S : List Scope) : scopesOf (bounds S) = scopes S := by
  simp [scopesOf, bounds, scopes, Function.comp_def]

section
variable {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {σ σ' : List Slot} {sc : List (BlockId × Nat)} {M : Mem}

/-- The flat frame of a permutation of the slots. -/
theorem Fr0B.perm (hF : Fr0B heap L m₀ sc A σ M) (h : σ.Perm σ') : Fr0B heap L m₀ sc A σ' M :=
  ⟨hF.ok, hF.chain, fun s hs => hF.slots s (h.symm.mem_iff.mp hs), fun s hs => hF.live s (h.symm.mem_iff.mp hs),
    (h.map Slot.b).nodup_iff.mp hF.nodup⟩

end

section
variable {heap : Bool} {L : Linked} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

theorem FrB.within_upd (hF : FrB heap L m₀ A S M) (x : String) (v : SV) :
    ∀ s ∈ upd S x v, ∀ y ∈ s.σ, s.c ≤ y.b ∧ y.b < s.c + s.k := by
  intro s hs y hy
  obtain ⟨s₀, hs₀, rfl⟩ := List.mem_map.mp hs
  obtain ⟨t, ht, eb, -⟩ := mem_updL hy
  rw [eb]; exact hF.within s₀ hs₀ t ht

/-- A write into the block of slot `s` alone, the slot's new contents
`v`: the frame with the slot updated. -/
theorem FrB.setMem (hF : FrB heap L m₀ A S M) {s : Slot} (hs : look S s.x = some s) (off : Nat) (bs : List AByte) {v : SV}
    (hv : SVOK (VerifiedCC.Logic.setMem M s.b off bs) s.b s.lay v) (hbs : AmbJoin M (BytesAmb bs) := by amb_none) :
    FrB heap L m₀ A (upd S s.x v) (VerifiedCC.Logic.setMem M s.b off bs) := by
  have h := hF.base.setMem (lookL_mem hs).1 off bs hv hbs
  rw [← flat_upd, ← bounds_upd S s.x v] at h
  exact ⟨h, hF.within_upd _ _⟩

/-- **A call that kept the memory** (`Keeps M M'`, the memory after
it sound): the frame holds in its memory. -/
theorem FrB.keeps (hF : FrB heap L m₀ A S M) {M' : Mem} (hk : Keeps M M') (hok : MemOK M') : FrB heap L m₀ A S M' :=
  ⟨hF.base.keeps hk hok, hF.within⟩

/-- **A run that kept the memory in the frame's mode** (`KeepsB heap`:
`KeepsH` at the heap mode, an output-only call's): the frame holds in its
memory. -/
theorem FrB.keepsB (hF : FrB heap L m₀ A S M) {M' : Mem} (hk : KeepsB heap M M') (hok : MemOK M') :
    FrB heap L m₀ A S M' :=
  ⟨⟨hok, hF.base.chain.keepsEndB hk, fun s hs => by
    have h := hF.base.slots s hs
    exact ⟨h.loc, h.vol, h.val.of_blocks (hk.old _ (by
      obtain ⟨c, k, hck, h1, h2⟩ := hF.base.live s hs
      have := (hF.base.chain.bounds c k hck).2; bomega))⟩, hF.base.live, hF.base.nodup⟩, hF.within⟩

/-- **The value of an integer slot's variable.** -/
theorem FrB.readVal (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t : QualType}
    (hlo : LayOK L A t (.int n sg al)) :
    VerifiedCC.Logic.readVal ⟨L, A⟩ M (.local x) t = some z :=
  hF.base.readVal hl hlay hv hlo

/-- **A read of an integer slot's variable**, `x` as an rvalue. -/
theorem FrB.pureVal (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t t' : QualType}
    (hlo : LayOK L A t (.int n sg al)) {l₁ l₂ : SrcPos} {f₁ f₂ : Bool} {rp : List ConvKind} {c : ValueCat} :
    VerifiedCC.Logic.pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) f₁ f₂ rp) t' c l₂) =
      some z :=
  hF.base.pureVal hl hlay hv hlo

/-- **A read of a pointer slot's variable.** -/
theorem FrB.ptrVal (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr)
    {q : Ptr} (hv : s.v = .ptr q) {t t' : QualType} (hlo : LayOK L A t .ptr) {l₁ l₂ : SrcPos} {f₁ f₂ : Bool}
    {rp : List ConvKind} {c : ValueCat} :
    VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) f₁ f₂ rp) t' c l₂) =
      some q :=
  hF.base.ptrVal hl hlay hv hlo

/-- **A pointer slot's variable read as a function pointer**: `FrB.ptrVal`
for a pointer-typed variable whose type's access is chunk `.fnPtr` with
alignment 8, in place of `LayOK`'s `.ptr` chunk. -/
theorem FrB.fnPtrVal (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) (hlay : s.lay = .ptr)
    {q : Ptr} (hv : s.v = .ptr q) {t t' : QualType} (ht : ptrTy t = true)
    (hacc : accessOf L.target (L.enums A.unit) t = some (.fnPtr, 8)) {l₁ l₂ : SrcPos} {f₁ f₂ : Bool}
    {rp : List ConvKind} {c : ValueCat} :
    VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) f₁ f₂ rp) t' c l₂) =
      some q := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have h := hF.base.slots s (by simpa [flat] using hs)
  have hva := h.val
  rw [hlay] at hva; rw [hv] at hva
  have hq : ptrCellAt M s.b 0 8 = some q := hva.1
  simp [VerifiedCC.Logic.ptrVal, readPtr, ht, h.vol, refBlock, h.loc, hacc, hq]

/-- **An assignment to an integer slot's variable**: the premises of
`exec_assignStmt` from the slot. -/
theorem FrB.asg (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType} (hlo : LayOK L A t (.int n sg al)) {l : SrcPos}
    {rhs : Ast.Expr} {v : Int} (hv : VerifiedCC.Logic.pureVal ⟨L, A⟩ M rhs = some v) :
    Asg ⟨L, A⟩ M (.mk (.var (.local x)) t .lvalue l) rhs s.b n sg al v :=
  hF.base.asg hl hlay hlo hv

/-- **A store into an integer slot**: the slot holds the value stored,
wrapped to its cell. -/
theorem FrB.store (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) (v : Int) :
    FrB heap L m₀ A (upd S x (.int (wrapInt sg n v))) (VerifiedCC.Logic.storeMem M s.b n v) := by
  have h := hF.base.store hl hlay v
  rw [← flat_upd, ← bounds_upd S x (.int (wrapInt sg n v))] at h
  exact ⟨h, hF.within_upd _ _⟩

/-- **A declaration with no initialiser** of a slot's object: the slot's
value is not known. -/
theorem FrB.reset (hF : FrB heap L m₀ A S M) {x : String} {s : Slot} (hl : look S x = some s) {n' : Nat} {M' : Mem}
    (hr : ResetOf M s.b n' M') : FrB heap L m₀ A (upd S x .undef) M' := by
  have h := hF.base.reset hl hr
  rw [← flat_upd, ← bounds_upd S x .undef] at h
  exact ⟨h, hF.within_upd _ _⟩

/-- **Entering a block**, its objects of layouts `ds` (`DeclsOK`), of
names not among the slots': the block's allocation (the premise of
`exec_block`) and the frame with a scope opened, a slot per object. -/
theorem FrB.alloc (hF : FrB heap L m₀ A S M) {xs : List String} {ds : List Lay} (hd : DeclsOK L A xs ds)
    (hnd : xs.Nodup) (hnew : ∀ s ∈ flat S, s.x ∉ xs) :
    ∃ M', AllocLocals L A M xs (bindFrom A xs M.next) M' (List.range' M.next xs.length) ∧
      FrB heap L m₀ (bindFrom A xs M.next) (⟨M.next, xs.length, newSlots xs ds M.next⟩ :: S) M' := by
  obtain ⟨M', hal, h⟩ := hF.base.alloc hd hnd hnew
  refine ⟨M', hal, ⟨?_, ?_⟩⟩
  · rw [bounds_cons, flat_cons]; exact h.perm List.perm_append_comm
  · intro s hs y hy
    rcases List.mem_cons.mp hs with rfl | hs
    · have := newSlots_map_b xs ds M.next y.b (List.mem_map_of_mem hy); exact this
    · exact hF.within s hs y hy

/-- **The end of a block**: its scope closed, its objects' slots
dropped. -/
theorem FrB.pop {c k : Nat} {τ : List Slot} (hF : FrB heap L m₀ A (⟨c, k, τ⟩ :: S) M) :
    FrB heap L m₀ A S (M.freeAll (List.range' c k)) := by
  have hb : Fr0B heap L m₀ (bounds S ++ [(c, k)]) A (flat (⟨c, k, τ⟩ :: S)) M := by
    have := hF.base; rwa [bounds_cons] at this
  have h := hb.pop
  have hin := hb.chain
  have e : (flat (⟨c, k, τ⟩ :: S)).filter (fun s => decide (s.b < c)) = flat S := by
    rw [flat_cons, List.filter_append]
    have e1 : τ.filter (fun s => decide (s.b < c)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro y hy; have := (hF.within _ (List.mem_cons_self) y hy).1; simp; bomega
    have e2 : (flat S).filter (fun s => decide (s.b < c)) = flat S := by
      rw [List.filter_eq_self]
      intro y hy
      obtain ⟨s, hs, hy⟩ : ∃ s ∈ S, y ∈ s.σ := by simpa [flat] using hy
      have h1 := (hF.within s (List.mem_cons_of_mem _ hs) y hy).2
      have h2 := ChainB.ordered hin s.c s.k (by simp [bounds]; exact ⟨s, hs, rfl, rfl⟩)
      simp; bomega
    rw [e1, e2, List.nil_append]
  rw [e] at h
  exact ⟨h, fun s hs => hF.within s (List.mem_cons_of_mem _ hs)⟩

/-- **A `return`**: when the continuation's scopes are the frame's, the
memory with them freed keeps the caller's and is sound. -/
theorem FrB.ret (hF : FrB heap L m₀ A S M) {k : Cont} (hk : k.scopes = scopes S) :
    KeepsB heap m₀ (M.freeAll k.scopes) ∧ MemOK (M.freeAll k.scopes) :=
  hF.base.ret (by rw [hk, scopes_bounds])

/-- **A function's entry** (`Fr0.entry`): the frame is one scope, the
parameters'. -/
theorem FrB.entry {u : Nat} {A₀ : Act} {m : Mem} {ps : List Param} {vs : List Val} {ls : List Lay} (hok : MemOK m)
    (hp : ParamsOK L (bindFrom A₀ (ps.map (·.var.name)) m.next) ps vs ls) (hnd : (ps.map (·.var.name)).Nodup)
    (hv : AmbJoin m (ValsAmb vs) := by amb_none) :
    FrB heap L m (bindFrom A₀ (ps.map (·.var.name)) m.next) [⟨m.next, vs.length, entrySlots ps vs ls m.next⟩]
      (pushArgs (L.declTy u) m ps vs) := by
  refine ⟨?_, ?_⟩
  · have h := Fr0B.entry (heap := heap) (u := u) hok hp hnd hv
    simpa [bounds, flat] using h
  · intro s hs y hy
    simp only [List.mem_singleton] at hs; subst hs
    exact entrySlots_b ps vs ls m.next y hy

end

/-! ### Blocks a statement leaves alone -/

/-- **The continuation's memory is `M`**: an equation given a name, so that
`c_vcg` keeps it as it is (neither substituted nor read as a branch's
condition) while a proof can still use it (`AtMem.eq`). -/
def AtMem (M M' : Mem) : Prop := M' = M

theorem AtMem.eq {M M' : Mem} (h : AtMem M M') : M' = M := h


/-- A memory with its blocks, `next` and `clock` erased: what a
deterministic statement step (a store, a block's allocation, a scope's
close) leaves as it was. -/
def stepRest (M : Mem) : Mem := { M with blocks := fun _ => none, next := 0, clock := 0 }

theorem stepRest_update (M : Mem) (b : BlockId) (blk : Block) : stepRest (M.update b blk) = stepRest M := rfl

theorem stepRest_freeAll : ∀ (M : Mem) (bs : List BlockId), stepRest (M.freeAll bs) = stepRest M
  | _, [] => rfl
  | M, b :: bs => by
    simp only [Mem.freeAll]
    split
    · rw [stepRest_freeAll]; rfl
    · exact stepRest_freeAll M bs

theorem stepRest_storeMem (M : Mem) (b : BlockId) (n : Nat) (v : Int) :
    stepRest (VerifiedCC.Logic.storeMem M b n v) = stepRest M := by
  unfold VerifiedCC.Logic.storeMem; split <;> rfl

theorem stepRest_setMem (M : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    stepRest (VerifiedCC.Logic.setMem M b off bs) = stepRest M := by
  unfold VerifiedCC.Logic.setMem; split <;> rfl

/-- A call's entry memory (`pushArgs`) has every field but the blocks,
`next` and `clock` of the caller's: so `AtMem (pushArgs ..) M'` gives the
continuation the caller's counter and call record. -/
theorem stepRest_pushArgs (dt : QualType → DeclTy) : ∀ (m : Mem) (ps : List Param) (vs : List Val),
    stepRest (pushArgs dt m ps vs) = stepRest m
  | m, p :: ps, v :: vs => by
    rw [pushArgs, stepRest_pushArgs dt _ ps vs]
    cases v <;> simp only [pushVal, pushCell, pushPtr, storePtrMem, stepRest_storeMem, stepRest_setMem] <;> rfl
  | _, [], _ => rfl
  | _, _ :: _, [] => rfl

/-- **The blocks below `M.next` other than `X` are as they were in `M'`**:
what a statement rule's continuation knows of the memory beyond the
frame's slots, so facts about untracked bytes (a heap block's, an object
slot's) survive the statement, and every field of the memory but its
blocks, `next` and `clock` is as it was (`rest`: the ambiguity counter,
choices and constraints, the external-call record, the variadic areas),
so a later `malloc` or ambiguity draw still sees the counter it had. -/
structure KeptOut (X : List BlockId) (M M' : Mem) : Prop where
  blocks : ∀ b, b < M.next → b ∉ X → M'.blocks b = M.blocks b
  rest : stepRest M' = stepRest M

namespace KeptOut

theorem refl (X : List BlockId) (M : Mem) : KeptOut X M M := ⟨fun _ _ _ => rfl, rfl⟩

theorem of_ne {X : List BlockId} {M M' : Mem} (h : ∀ b, b ∉ X → M'.blocks b = M.blocks b)
    (hr : stepRest M' = stepRest M) : KeptOut X M M' :=
  ⟨fun b _ hb => h b hb, hr⟩

theorem mono {X Y : List BlockId} {M M' : Mem} (h : KeptOut X M M') (hXY : ∀ b ∈ X, b ∈ Y) : KeptOut Y M M' :=
  ⟨fun b hb hY => h.blocks b hb fun hX => hY (hXY b hX), h.rest⟩

theorem trans {X Y : List BlockId} {M M₁ M₂ : Mem} (h₁ : KeptOut X M M₁) (h₂ : KeptOut Y M₁ M₂)
    (hle : M.next ≤ M₁.next) : KeptOut (X ++ Y) M M₂ :=
  ⟨fun b hb hXY => by
    rw [h₂.blocks b (Nat.lt_of_lt_of_le hb hle) fun h => hXY (List.mem_append_right _ h),
      h₁.blocks b hb fun h => hXY (List.mem_append_left _ h)], h₂.rest.trans h₁.rest⟩

/-- An integer read of a block the statement left alone is as it was. -/
theorem cellValAt {X : List BlockId} {M M' : Mem} (h : KeptOut X M M') {b : BlockId} (hb : b < M.next) (hX : b ∉ X)
    (off n : Nat) (s : Bool) (al : Nat) : cellValAt M' b off n s al = cellValAt M b off n s al :=
  cellValAt_eqB (h.blocks b hb hX) off n s al

theorem ambNext {X : List BlockId} {M M' : Mem} (h : KeptOut X M M') : M'.ambNext = M.ambNext :=
  (congrArg Mem.ambNext h.rest : (stepRest M').ambNext = (stepRest M).ambNext)

theorem ambChoice {X : List BlockId} {M M' : Mem} (h : KeptOut X M M') : M'.ambChoice = M.ambChoice :=
  (congrArg Mem.ambChoice h.rest : (stepRest M').ambChoice = (stepRest M).ambChoice)

theorem ambRep {X : List BlockId} {M M' : Mem} (h : KeptOut X M M') : M'.ambRep = M.ambRep :=
  (congrArg Mem.ambRep h.rest : (stepRest M').ambRep = (stepRest M).ambRep)

theorem constraints {X : List BlockId} {M M' : Mem} (h : KeptOut X M M') : M'.constraints = M.constraints :=
  (congrArg Mem.constraints h.rest : (stepRest M').constraints = (stepRest M).constraints)

theorem extCalls {X : List BlockId} {M M' : Mem} (h : KeptOut X M M') : M'.extCalls = M.extCalls :=
  (congrArg Mem.extCalls h.rest : (stepRest M').extCalls = (stepRest M).extCalls)

theorem choiceOf {X : List BlockId} {M M' : Mem} (h : KeptOut X M M') (i : Nat) : M'.choiceOf i = M.choiceOf i := by
  simp only [Mem.choiceOf, h.ambChoice, h.ambRep]

end KeptOut

theorem keptOut_storeMem (M : Mem) (b : BlockId) (n : Nat) (v : Int) : KeptOut [b] M (storeMem M b n v) :=
  KeptOut.of_ne (fun _ hb => storeMem_blocks_ne (by simpa using hb)) (stepRest_storeMem _ _ _ _)

theorem keptOut_setMem (M : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    KeptOut [b] M (VerifiedCC.Logic.setMem M b off bs) :=
  KeptOut.of_ne (fun _ hb => setMem_blocks_ne (by simpa using hb)) (stepRest_setMem _ _ _ _)

theorem ResetOf.keptOut {M M' : Mem} {b : BlockId} {n : Nat} (h : ResetOf M b n M') : KeptOut [b] M M' :=
  KeptOut.of_ne (fun _ hb => resetOf_blocks_ne h (by simpa using hb))
    (by rcases h with rfl | ⟨_, -, -, -, rfl⟩ <;> rfl)

theorem keptOut_freeAll (M : Mem) (bs : List BlockId) : KeptOut bs M (M.freeAll bs) :=
  KeptOut.of_ne (fun _ hb => freeAll_blocks_notMem M bs hb) (stepRest_freeAll M bs)

/-- A block's objects allocated leave every older block alone. -/
theorem _root_.VerifiedCC.C.AllocLocals.keptOut {L : Linked} {a a' : Act} {m m' : Mem} {xs : List String} {bs : List BlockId}
    (h : AllocLocals L a m xs a' m' bs) : KeptOut [] m m' := by
  induction h with
  | nil => exact KeptOut.refl _ _
  | cons _ _ _ _ ih =>
    refine ⟨fun b hb _ => ?_, ?_⟩
    · rw [ih.blocks b (by rw [alloc_next]; bomega) (List.not_mem_nil), alloc_blocks_ne (by bomega)]
    · rw [ih.rest]; rfl

end VerifiedCC.Logic.VCG
