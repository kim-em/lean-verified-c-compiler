/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.Chain
import TrackerTheorems.Logic.Bits
import TrackerTheorems.Logic.CastCall

/-!
# The symbolic frame of a call

`Fr L m₀ sc A σ M`: in the memory `M` of a call from the caller's memory
`m₀`, with the activation `A`, the open scopes `sc` (`Chain`), the
locals and parameters named in the slots `σ` hold their values. A slot
is a name, its block, its declared type, its layout (`Lay`: an integer
cell of `n` bytes, signed if `sg`, aligned to `al`, or a pointer cell)
and its value (`SV`: an integer, a pointer, or none known). The memory
is sound (`MemOK`).

* The value of a read of a slot's variable is the slot's (`Fr.pureVal`,
  `Fr.ptrVal`, through `Fr.readVal`).
* An assignment to an integer slot (`Fr.asg`, `Fr.store`) and a
  declaration with no initialiser (`Fr.reset`) update the slot.
* Entering a block (`Fr.alloc`) opens a scope with a slot per object;
  its end (`Fr.pop`) closes it and drops them. With no scope left the
  caller's memory is kept (`Fr.done`); the scopes a `return` frees are
  `Fr.scopes`, so `Fr.ret` gives `Keeps` and `MemOK` of the returned
  memory.
* The entry of a function (`Fr.entry`) opens the parameters' scope.

The caller's memory `m₀` is the one the call keeps: a write through a
pointer to one of the caller's blocks is made on both (`Chain.setMem_lt`).
-/

namespace VerifiedCC.Logic.VCG

open VerifiedCC.C VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast

/-- A slot's layout: an integer cell of `n` bytes, signed if `sg`,
aligned to `al`, or a pointer cell (8 bytes, aligned to 8). -/
inductive Lay where
  | int (n : Nat) (sg : Bool) (al : Nat)
  | ptr
  deriving DecidableEq, Repr

/-- A slot's value: an integer, a pointer, or not known (indeterminate,
or not tracked). -/
inductive SV where
  | int (z : Int)
  | ptr (q : Ptr)
  | undef

/-- **A slot**: a local or parameter `x` at block `b`, of declared type
`ty` and layout `lay`, holding `v`. -/
structure Slot where
  x : String
  b : BlockId
  ty : QualType
  lay : Lay
  v : SV

/-- The layout of an lvalue of type `ty`. -/
def LayOK (L : Linked) (A : Act) (ty : QualType) : Lay → Prop
  | .int n sg al => intTy ty = true ∧ accessOf L.target (L.enums A.unit) ty = some (.int n sg, al)
  | .ptr => ptrTy ty = true ∧ accessOf L.target (L.enums A.unit) ty = some (.ptr, 8)

/-- What the cell holds. -/
def SVOK (M : Mem) (b : BlockId) : Lay → SV → Prop
  | .int n sg al, .int z => CellAt M b n al ∧ cellVal M b n sg al = some z
  | .int n _ al, .undef => CellAt M b n al
  | .ptr, .ptr q => ptrCellAt M b 0 8 = some q
  | .ptr, .undef => True
  | _, _ => False

/-- **A slot holds in `M`.** -/
structure SlotOK (L : Linked) (A : Act) (M : Mem) (s : Slot) : Prop where
  loc : A.locals s.x = some s.b
  vol : declVol ⟨L, A⟩ (.local s.x) = false
  lay : LayOK L A s.ty s.lay
  val : SVOK M s.b s.lay s.v

/-- **The symbolic frame** (module documentation). -/
structure Fr (L : Linked) (m₀ : Mem) (sc : List (BlockId × Nat)) (A : Act) (σ : List Slot) (M : Mem) : Prop where
  ok : MemOK M
  chain : Chain m₀ sc M
  slots : ∀ s ∈ σ, SlotOK L A M s
  live : ∀ s ∈ σ, ∃ c k, (c, k) ∈ sc ∧ c ≤ s.b ∧ s.b < c + k
  nodup : (σ.map Slot.b).Nodup

/-! ### Slot lists -/

/-- The slot named `x`. -/
def look (σ : List Slot) (x : String) : Option Slot := σ.find? (·.x == x)

/-- The slots with the one named `x` given the value `v`. -/
def upd (σ : List Slot) (x : String) (v : SV) : List Slot :=
  σ.map fun s => if s.x = x then { s with v := v } else s

theorem look_mem {σ : List Slot} {x : String} {s : Slot} (h : look σ x = some s) : s ∈ σ ∧ s.x = x := by
  unfold look at h
  exact ⟨List.mem_of_find?_eq_some h, by simpa using List.find?_some h⟩

theorem upd_map_b (σ : List Slot) (x : String) (v : SV) : (upd σ x v).map Slot.b = σ.map Slot.b := by
  unfold upd; induction σ with
  | nil => rfl
  | cons s σ ih => simp only [List.map_cons, List.map_map] at ih ⊢; split <;> simp_all

theorem mem_upd {σ : List Slot} {x : String} {v : SV} {s' : Slot} (h : s' ∈ upd σ x v) :
    ∃ s ∈ σ, s'.b = s.b ∧ s'.x = s.x ∧ s'.ty = s.ty ∧ s'.lay = s.lay ∧ (s'.v = s.v ∨ (s.x = x ∧ s'.v = v)) := by
  unfold upd at h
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

theorem SVOK.of_blocks {M M' : Mem} {b : BlockId} {l : Lay} {v : SV} (h : SVOK M b l v)
    (he : M'.blocks b = M.blocks b) : SVOK M' b l v := by
  cases l <;> cases v <;> simp only [SVOK] at h ⊢
  all_goals first
    | exact ⟨cellAt_eqB he h.1, by rw [cellVal_eqB he]; exact h.2⟩
    | (rw [ptrCellAt_eqB he]; exact h)
    | exact cellAt_eqB he h
    | exact h.elim
    | trivial

theorem SVOK.cellAt {M : Mem} {b : BlockId} {n : Nat} {sg : Bool} {al : Nat} {v : SV}
    (h : SVOK M b (.int n sg al) v) : CellAt M b n al := by
  cases v <;> simp only [SVOK] at h
  all_goals first | exact h.1 | exact h

section
variable {L : Linked} {m₀ : Mem} {sc : List (BlockId × Nat)} {A : Act} {σ : List Slot} {M : Mem}

/-- A write into the block of slot `s` alone, the slot's new contents
`v`: the frame with the slot updated. -/
theorem Fr.setMem (hF : Fr L m₀ sc A σ M) {s : Slot} (hs : s ∈ σ) (off : Nat) (bs : List AByte) {v : SV}
    (hv : SVOK (VerifiedCC.Logic.setMem M s.b off bs) s.b s.lay v) :
    Fr L m₀ sc A (upd σ s.x v) (VerifiedCC.Logic.setMem M s.b off bs) := by
  obtain ⟨c, k, hck, h1, h2⟩ := hF.live s hs
  refine ⟨hF.ok.setMem (hF.chain.live hck h1 h2).2 off bs, hF.chain.setMem hck h1 h2 off bs, ?_, ?_, ?_⟩
  · intro s' hs'
    obtain ⟨t, ht, eb, ex, ety, el, ev⟩ := mem_upd hs'
    have hOK := hF.slots t ht
    refine ⟨eb ▸ ex ▸ hOK.loc, ex ▸ hOK.vol, ety ▸ el ▸ hOK.lay, ?_⟩
    by_cases hst : t.b = s.b
    · have e := slot_eq_of_b hF.nodup ht hs hst
      subst e
      rcases ev with ev | ⟨-, ev⟩
      · -- the slot named `s.x` is `s` itself, so `upd` set it
        have : s'.v = v := by
          unfold upd at hs'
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
    obtain ⟨t, ht, eb, -⟩ := mem_upd hs'
    rw [eb]; exact hF.live t ht
  · rw [upd_map_b]; exact hF.nodup

/-- **A call that kept the memory** (`Keeps M M'`, the memory after
it sound): the frame holds in its memory. -/
theorem Fr.keeps (hF : Fr L m₀ sc A σ M) {M' : Mem} (hk : Keeps M M') (hok : MemOK M') : Fr L m₀ sc A σ M' :=
  ⟨hok, hF.chain.keepsEnd hk, fun s hs => by
    have h := hF.slots s hs
    exact ⟨h.loc, h.vol, h.lay, h.val.of_blocks (hk.old _ (by
      obtain ⟨c, k, hck, h1, h2⟩ := hF.live s hs
      have := (hF.chain.bounds c k hck).2; bomega))⟩, hF.live, hF.nodup⟩

/-! ### Reads -/

/-- **The value of an integer slot's variable.** -/
theorem Fr.readVal (hF : Fr L m₀ sc A σ M) {x : String} {s : Slot} (hl : look σ x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) :
    VerifiedCC.Logic.readVal ⟨L, A⟩ M (.local x) s.ty = some z := by
  obtain ⟨hs, rfl⟩ := look_mem hl
  have h := hF.slots s hs
  have hlo := h.lay; have hva := h.val
  rw [hlay] at hlo hva; rw [hv] at hva
  rw [readVal_eq hlo.1 h.vol h.loc hlo.2]; exact hva.2

/-- **A read of an integer slot's variable**, `x` as an rvalue. -/
theorem Fr.pureVal (hF : Fr L m₀ sc A σ M) {x : String} {s : Slot} (hl : look σ x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {z : Int} (hv : s.v = .int z) {t t' : QualType} (ht : t = s.ty)
    {l₁ l₂ : SrcPos} {f₁ f₂ : Bool} {rp : List ConvKind} {c : ValueCat} :
    VerifiedCC.Logic.pureVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) f₁ f₂ rp) t' c l₂) =
      some z := by
  subst ht; simp only [VerifiedCC.Logic.pureVal]; exact hF.readVal hl hlay hv

/-- **A read of a pointer slot's variable.** -/
theorem Fr.ptrVal (hF : Fr L m₀ sc A σ M) {x : String} {s : Slot} (hl : look σ x = some s) (hlay : s.lay = .ptr)
    {q : Ptr} (hv : s.v = .ptr q) {t t' : QualType} (ht : t = s.ty) {l₁ l₂ : SrcPos} {f₁ f₂ : Bool}
    {rp : List ConvKind} {c : ValueCat} :
    VerifiedCC.Logic.ptrVal ⟨L, A⟩ M (.mk (.conv .lvalue (.mk (.var (.local x)) t .lvalue l₁) f₁ f₂ rp) t' c l₂) =
      some q := by
  obtain ⟨hs, rfl⟩ := look_mem hl
  subst ht
  have h := hF.slots s hs
  have hlo := h.lay; have hva := h.val
  rw [hlay] at hlo hva; rw [hv] at hva
  have hq : ptrCellAt M s.b 0 8 = some q := hva
  simp [VerifiedCC.Logic.ptrVal, readPtr, hlo.1, h.vol, refBlock, h.loc, hlo.2, hq]

/-! ### Writes -/

/-- **An assignment to an integer slot's variable**: the premises of
`exec_assignStmt` from the slot. -/
theorem Fr.asg (hF : Fr L m₀ sc A σ M) {x : String} {s : Slot} (hl : look σ x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) {t : QualType} (ht : t = s.ty) {l : SrcPos} {rhs : Ast.Expr} {v : Int}
    (hv : VerifiedCC.Logic.pureVal ⟨L, A⟩ M rhs = some v) :
    Asg ⟨L, A⟩ M (.mk (.var (.local x)) t .lvalue l) rhs s.b n sg al v := by
  obtain ⟨hs, rfl⟩ := look_mem hl
  subst ht
  have h := hF.slots s hs
  have hlo := h.lay; have hva := h.val
  rw [hlay] at hlo hva
  exact ⟨⟨_, _, _, rfl, h.loc, hlo.1, h.vol, hlo.2⟩, hva.cellAt, hv⟩

/-- **A store into an integer slot**: the slot holds the value stored,
wrapped to its cell. -/
theorem Fr.store (hF : Fr L m₀ sc A σ M) {x : String} {s : Slot} (hl : look σ x = some s) {n : Nat} {sg : Bool}
    {al : Nat} (hlay : s.lay = .int n sg al) (v : Int) :
    Fr L m₀ sc A (upd σ x (.int (wrapInt sg n v))) (VerifiedCC.Logic.storeMem M s.b n v) := by
  obtain ⟨hs, rfl⟩ := look_mem hl
  have hc : CellAt M s.b n al := by have := (hF.slots s hs).val; rw [hlay] at this; exact this.cellAt
  rw [storeMem_eq_setMem]
  refine hF.setMem hs 0 _ ?_
  rw [hlay, ← storeMem_eq_setMem]
  exact ⟨cellAt_storeMem hc, cellVal_storeMem' hc v⟩

/-- **A declaration with no initialiser** of a slot's object: the slot's
value is not known. -/
theorem Fr.reset (hF : Fr L m₀ sc A σ M) {x : String} {s : Slot} (hl : look σ x = some s) {n' : Nat} {M' : Mem}
    (hr : ResetOf M s.b n' M') : Fr L m₀ sc A (upd σ x .undef) M' := by
  obtain ⟨hs, rfl⟩ := look_mem hl
  have hval := (hF.slots s hs).val
  have hcell : SVOK M' s.b s.lay .undef := by
    cases hlay : s.lay with
    | int n sg al => rw [hlay] at hval; exact resetOf_cellAt hr hval.cellAt
    | ptr => trivial
  rcases hr with rfl | ⟨blk, hb, -, -, rfl⟩
  · -- the bytes kept
    refine ⟨hF.ok, hF.chain, fun s' hs' => ?_, fun s' hs' => ?_, by rw [upd_map_b]; exact hF.nodup⟩
    · obtain ⟨t, ht, eb, ex, ety, el, ev⟩ := mem_upd hs'
      have hOK := hF.slots t ht
      refine ⟨eb ▸ ex ▸ hOK.loc, ex ▸ hOK.vol, ety ▸ el ▸ hOK.lay, ?_⟩
      rcases ev with ev | ⟨ex', ev⟩
      · rw [eb, el, ev]; exact hOK.val
      · have h1 := hOK.loc; rw [ex', (hF.slots s hs).loc] at h1
        have := slot_eq_of_b hF.nodup ht hs (Option.some.inj h1).symm
        subst this
        rw [eb, el, ev]; exact hcell
    · obtain ⟨t, ht, eb, -⟩ := mem_upd hs'; rw [eb]; exact hF.live t ht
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

/-- The alignment of a layout's object. -/
def Lay.al : Lay → Nat
  | .int _ _ al => al
  | .ptr => 8

/-- **The declarations of a block**: each name a local of the activation
whose declared type is `ty`, an automatic object (`LocalObj`) of the
layout's size and alignment, of that layout, not volatile. -/
def DeclsOK (L : Linked) (A : Act) : List String → List (QualType × Lay) → Prop
  | [], [] => True
  | x :: xs, (ty, l) :: ds => (∃ lv, A.localVar x = some lv ∧ lv.type = ty ∧
      LocalObj L.target (L.comps A.unit) (L.enums A.unit) lv l.size l.al) ∧ LayOK L A ty l ∧
      declVol ⟨L, A⟩ (.local x) = false ∧ DeclsOK L A xs ds
  | _, _ => False

/-- The slots of a block's objects, from block `b`, of no value known. -/
def newSlots : List String → List (QualType × Lay) → BlockId → List Slot
  | x :: xs, (ty, l) :: ds, b => ⟨x, b, ty, l, .undef⟩ :: newSlots xs ds (b + 1)
  | _, _, _ => []

theorem DeclsOK.length {L : Linked} {A : Act} : ∀ {xs : List String} {ds : List (QualType × Lay)},
    DeclsOK L A xs ds → ds.length = xs.length
  | [], [], _ => rfl
  | _ :: _, (_, _) :: _, h => by simp [h.2.2.2.length]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

theorem DeclsOK.obj {L : Linked} {A : Act} : ∀ {xs : List String} {ds : List (QualType × Lay)},
    DeclsOK L A xs ds → ∀ x ∈ xs, ∃ lv n al, A.localVar x = some lv ∧ LocalObj L.target (L.comps A.unit) (L.enums A.unit) lv n al
  | [], [], _ => fun _ h => by cases h
  | y :: xs, (_, l) :: ds, h => fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · obtain ⟨lv, h1, -, h3⟩ := h.1; exact ⟨lv, _, _, h1, h3⟩
    · exact h.2.2.2.obj x hx
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- A slot of a block's objects. -/
theorem mem_newSlots {L : Linked} {A : Act} : ∀ {xs : List String} {ds : List (QualType × Lay)} {b : BlockId} {s : Slot},
    DeclsOK L A xs ds → s ∈ newSlots xs ds b → ∃ i, ∃ hi : i < xs.length, s.x = xs[i] ∧ s.b = b + i ∧ s.v = .undef ∧
      (∃ lv, A.localVar s.x = some lv ∧ lv.type = s.ty ∧
        LocalObj L.target (L.comps A.unit) (L.enums A.unit) lv s.lay.size s.lay.al) ∧ LayOK L A s.ty s.lay ∧
      declVol ⟨L, A⟩ (.local s.x) = false
  | [], [], _, _, _, h => by cases h
  | y :: xs, (ty, l) :: ds, b, s, h, hs => by
    simp only [newSlots] at hs
    rcases List.mem_cons.mp hs with rfl | hs
    · exact ⟨0, by simp, rfl, by simp, rfl, h.1, h.2.1, h.2.2.1⟩
    · obtain ⟨i, hi, h1, h2, h3, h4⟩ := mem_newSlots h.2.2.2 hs
      exact ⟨i + 1, by simp; omega, by simpa using h1, by rw [h2]; bomega, h3, h4⟩
  | [], _ :: _, _, _, h, _ => h.elim
  | _ :: _, [], _, _, h, _ => h.elim

theorem newSlots_map_b : ∀ (xs : List String) (ds : List (QualType × Lay)) (b : BlockId),
    ∀ c ∈ (newSlots xs ds b).map Slot.b, b ≤ c ∧ c < b + xs.length
  | [], _, _ => by simp [newSlots]
  | _ :: _, [], _ => by simp [newSlots]
  | y :: xs, (ty, l) :: ds, b => by
    intro c hc
    simp only [newSlots, List.map_cons, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp
    · have := newSlots_map_b xs ds (b + 1) c hc; simp; bomega

theorem newSlots_nodup : ∀ (xs : List String) (ds : List (QualType × Lay)) (b : BlockId),
    ((newSlots xs ds b).map Slot.b).Nodup
  | [], _, _ => by simp [newSlots]
  | _ :: _, [], _ => by simp [newSlots]
  | y :: xs, (ty, l) :: ds, b => by
    simp only [newSlots, List.map_cons, List.nodup_cons]
    exact ⟨fun h => by have := newSlots_map_b xs ds (b + 1) b h; bomega, newSlots_nodup xs ds (b + 1)⟩

section
variable {L : Linked} {m₀ : Mem} {sc : List (BlockId × Nat)} {A : Act} {σ : List Slot} {M : Mem}

theorem Fr.slot_lt (hF : Fr L m₀ sc A σ M) {s : Slot} (hs : s ∈ σ) : s.b < M.next := by
  obtain ⟨c, k, hck, h1, h2⟩ := hF.live s hs
  have := (hF.chain.bounds c k hck).2; bomega

/-- **Entering a block**, its objects declared `ds` (`DeclsOK`), of
names not among the slots': the block's allocation (the premise of
`exec_block`) and the frame with a scope opened and a slot per object. -/
theorem Fr.alloc (hF : Fr L m₀ sc A σ M) {xs : List String} {ds : List (QualType × Lay)} (hd : DeclsOK L A xs ds)
    (hnd : xs.Nodup) (hnew : ∀ s ∈ σ, s.x ∉ xs) :
    ∃ M', AllocLocals L A M xs (bindFrom A xs M.next) M' (List.range' M.next xs.length) ∧
      Fr L m₀ (sc ++ [(M.next, xs.length)]) (bindFrom A xs M.next) (σ ++ newSlots xs ds M.next) M' := by
  obtain ⟨M', hal, hp, hc, hok⟩ := allocLocals_memOK hd.obj hF.ok
  have hvol : ∀ y, declVol ⟨L, bindFrom A xs M.next⟩ (.local y) = declVol ⟨L, A⟩ (.local y) := by
    intro y; simp [declVol]
  have hlay : ∀ ty l, LayOK L (bindFrom A xs M.next) ty l ↔ LayOK L A ty l := by
    intro ty l; cases l <;> simp [LayOK]
  have hnewc : ∀ s ∈ newSlots xs ds M.next, CellAt M' s.b s.lay.size s.lay.al := by
    intro s hs
    obtain ⟨i, hi, hx, hb, -, ⟨lv, hlv, -, hobj⟩, -⟩ := mem_newSlots hd hs
    rw [hb]; exact hc i hi (hx ▸ hlv) hobj
  refine ⟨M', hal, hok, Chain.push' hF.chain hp ?_ hok.fresh, ?_, ?_, ?_⟩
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
      refine ⟨?_, by rw [hvol]; exact h.vol, (hlay _ _).2 h.lay, h.val.of_blocks (hp.old _ hlt)⟩
      rw [bindFrom_locals_not _ (hnew s hs)]; exact h.loc
    · obtain ⟨i, hi, hx, hb, hv, -, hl, hvl⟩ := mem_newSlots hd hs
      refine ⟨by rw [hx, hb]; exact bindFrom_locals _ i hi hnd, by rw [hvol]; exact hvl, (hlay _ _).2 hl, ?_⟩
      have := hnewc s hs
      rw [hv]; cases hsl : s.lay with
      | int n sg al => rw [hsl] at this; exact this
      | ptr => trivial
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
theorem Fr.pop {c k : Nat} (hF : Fr L m₀ (sc ++ [(c, k)]) A σ M) :
    Fr L m₀ sc A (σ.filter (fun s => decide (s.b < c))) (M.freeAll (List.range' c k)) := by
  have hmem : (c, k) ∈ sc ++ [(c, k)] := by simp
  refine ⟨hF.ok.freeAll_alive List.nodup_range' fun b hb => ?_, hF.chain.pop, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := List.mem_range'_1.mp hb
    exact (hF.chain.live hmem h1 h2).1
  · obtain ⟨hs, hlt⟩ := List.mem_filter.mp hs
    have h := hF.slots s hs
    have hn : s.b ∉ List.range' c k := fun h' => by
      have := (List.mem_range'_1.mp h').1; simp at hlt; bomega
    exact ⟨h.loc, h.vol, h.lay, h.val.of_blocks (freeAll_blocks_notMem _ _ hn)⟩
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
theorem Fr.close : ∀ (n : Nat) {sc : List (BlockId × Nat)} {σ : List Slot} {M : Mem}, sc.length = n →
    Fr L m₀ sc A σ M → Keeps m₀ (M.freeAll (scopesOf sc)) ∧ MemOK (M.freeAll (scopesOf sc))
  | 0, sc, σ, M, hn, hF => by
    rw [List.length_eq_zero_iff.mp hn] at hF ⊢; exact ⟨hF.chain.keeps, hF.ok⟩
  | n + 1, sc, σ, M, hn, hF => by
    rcases List.eq_nil_or_concat sc with rfl | ⟨sc', ⟨c, k⟩, rfl⟩
    · simp at hn
    rw [List.concat_eq_append] at hF ⊢
    have e : scopesOf (sc' ++ [(c, k)]) = List.range' c k ++ scopesOf sc' := by simp [scopesOf]
    rw [e, freeAll_append]
    exact Fr.close n (by simpa using hn) hF.pop

/-- **A `return`**: when the continuation's scopes are the frame's, the
memory with them freed keeps the caller's and is sound. -/
theorem Fr.ret (hF : Fr L m₀ sc A σ M) {k : Cont} (hk : k.scopes = scopesOf sc) :
    Keeps m₀ (M.freeAll k.scopes) ∧ MemOK (M.freeAll k.scopes) := by
  rw [hk]; exact Fr.close _ rfl hF

end

end

/-! ### The entry -/

/-- **The parameters of a function**, with the arguments `vs` and the
layouts `ls`: each an integer parameter (`IntParam`, its argument in
range) or a pointer parameter (`PtrParam`), of that layout, not
volatile, in the activation `A`. -/
def ParamsOK (L : Linked) (A : Act) : List Param → List Val → List Lay → Prop
  | [], [], [] => True
  | p :: ps, .int x :: vs, l :: ls => (∃ n sg, l = .int n sg n ∧ IntParam L.target p n sg ∧ Fits sg n x) ∧
      LayOK L A p.var.type l ∧ declVol ⟨L, A⟩ (.local p.var.name) = false ∧ ParamsOK L A ps vs ls
  | p :: ps, .ptr _ :: vs, l :: ls => (l = .ptr ∧ PtrParam L.target p) ∧
      LayOK L A p.var.type l ∧ declVol ⟨L, A⟩ (.local p.var.name) = false ∧ ParamsOK L A ps vs ls
  | _, _, _ => False

/-- A value as a slot's. -/
def svOf : Val → SV
  | .int x => .int x
  | .ptr q => .ptr q
  | _ => .undef

/-- The parameters' slots, from block `b`. -/
def entrySlots : List Param → List Val → List Lay → BlockId → List Slot
  | p :: ps, v :: vs, l :: ls, b => ⟨p.var.name, b, p.var.type, l, svOf v⟩ :: entrySlots ps vs ls (b + 1)
  | _, _, _, _ => []

section
variable {L : Linked}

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
        | int x => obtain ⟨⟨n, sg, -, hp, hx⟩, -, -, hr⟩ := h; exact .int hp hx (ih hr)
        | ptr q => obtain ⟨⟨-, hp⟩, -, -, hr⟩ := h; exact .ptr hp (ih hr)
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
      LayOK L A s.ty s.lay ∧ declVol ⟨L, A⟩ (.local s.x) = false
  | p :: ps, v :: vs, l :: ls, h, m => by
    have hf : ArgsFit L.target (p :: ps) (v :: vs) := h.argsFit
    intro s hs
    simp only [entrySlots, List.mem_cons] at hs
    cases v with
    | int x =>
      obtain ⟨⟨n, sg, rfl, hp, hx⟩, hl, hv, hr⟩ := h
      rcases hs with rfl | hs
      · have hc := pushArgs_cell (dt := L.declTy u) hf m 0 (by simp) (x := x) rfl hp
        simp only [Nat.add_zero] at hc
        obtain ⟨blk, hb, hok⟩ := cellAt_of_cellVal hc
        exact ⟨⟨⟨blk, hb, hok⟩, hc⟩, ⟨blk, hb, hok.2.1⟩, hl, hv⟩
      · have e : (pushVal m p.var.align (L.declTy u p.var.type) (.int x)).next = m.next + 1 := by
          simp [pushVal, pushCell_next]
        have := entrySlots_ok (u := u) hr (pushVal m p.var.align (L.declTy u p.var.type) (.int x)) s (by rw [e]; exact hs)
        simpa [pushArgs] using this
    | ptr q =>
      obtain ⟨⟨rfl, hp⟩, hl, hv, hr⟩ := h
      rcases hs with rfl | hs
      · obtain ⟨hq, blk, hb, hok, -⟩ := pushArgs_ptr (dt := L.declTy u) hf m 0 (by simp) (q := q) rfl
        simp only [Nat.add_zero] at hq hb
        exact ⟨hq, ⟨blk, hb, hok.2.1⟩, hl, hv⟩
      · have e : (pushVal m p.var.align (L.declTy u p.var.type) (.ptr q)).next = m.next + 1 := by
          simp [pushVal, pushPtr_next]
        have := entrySlots_ok (u := u) hr (pushVal m p.var.align (L.declTy u p.var.type) (.ptr q)) s (by rw [e]; exact hs)
        simpa [pushArgs] using this
    | _ => exact h.elim
  | [], _, _, _, _ | _ :: _, [], _, _, _ | _ :: _, _ :: _, [], _, _ => by simp [entrySlots]

/-- **A function's entry**: the parameters' cells pushed on the caller's
sound memory `m` hold the arguments (`ParamsOK`), named in turn in the
activation; the frame is one scope, the parameters'. -/
theorem Fr.entry {u : Nat} {A₀ : Act} {m : Mem} {ps : List Param} {vs : List Val} {ls : List Lay} (hok : MemOK m)
    (hp : ParamsOK L (bindFrom A₀ (ps.map (·.var.name)) m.next) ps vs ls) (hnd : (ps.map (·.var.name)).Nodup) :
    Fr L m [(m.next, vs.length)] (bindFrom A₀ (ps.map (·.var.name)) m.next) (entrySlots ps vs ls m.next)
      (pushArgs (L.declTy u) m ps vs) := by
  have hf := hp.argsFit
  have hok' := MemOK.pushArgs (dt := L.declTy u) hf hok
  have hpu := pushArgs_pushed (dt := L.declTy u) hf m
  refine ⟨hok', .push (Keeps.refl hok.fresh) hpu (fun b h1 h2 => ?_) (.top (Keeps.refl hok'.fresh)),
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
            have hr : ParamsOK L A ps vs ls := by cases v <;> first | exact h.2.2.2 | exact h.elim
            intro i hi
            cases i with
            | zero => exact ⟨⟨p.var.name, m.next, p.var.type, l, svOf v⟩, List.Mem.head _, by simp⟩
            | succ i =>
              have hn : (pushVal m p.var.align (L.declTy u p.var.type) v).next = m.next + 1 := by
                cases v <;> first | (simp [pushVal, pushCell_next, pushPtr_next]; done) | exact h.elim
              obtain ⟨s, hs, hb⟩ := ih vs ls (pushVal m p.var.align (L.declTy u p.var.type) v) hr i (by simpa using hi)
              rw [hn] at hs hb
              exact ⟨s, by simp [entrySlots, hs], by rw [hb]; bomega⟩
    obtain ⟨s, hs, hb⟩ := this ps vs ls m _ hp i hi
    rw [← hb]; exact (entrySlots_ok (u := u) hp m s hs).2.1
  · obtain ⟨h1, -, h3, h4⟩ := entrySlots_ok (u := u) hp m s hs
    exact ⟨entrySlots_loc hnd s hs, h4, h3, h1⟩
  · exact ⟨m.next, vs.length, by simp, (entrySlots_b ps vs ls m.next s hs).1, (entrySlots_b ps vs ls m.next s hs).2⟩

end

end VerifiedCC.Logic.VCG
