/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapWrap

/-!
# Heap stores through an index or a pointer step: regressions

For `VCG/HeapWrap.lean`. After a successful `DYNALLOC1`, nauty's static
points to a block of the environment's heap. A call that grows the
block allocates it at or past the frame's entry memory's `next`; a call
whose request fits keeps the old block, which is below the `next` of
the entry memory of any frame entered after its allocation. The fixture
`hM` is the memory at that point, the block allocated and its first
word initialised.

* **Both cases are real.** `hM` is a concrete memory holding one live
  block of the environment's heap (block 0). `grow_witness` gives the
  heap mode's frame from the empty entry memory, with the block at or
  past the entry memory's `next`. `reuse_witness` gives it with `hM` as
  the entry memory, the block below its `next`. So the premises the
  rules take of the frame and the block (`FrB true`, `HeapBlock`) hold
  together in each case. On both concrete frames,
  `reach_vcg_compoundHeap` stores into block 0's first word, which reads
  0 before the store (`hM_cell`) and the stored value after it.
* **Each rule applies in each case.** Given its evaluation premises
  (`IAS.OK`, through `IAS.OK.asgH`, `CpdL`, `PAS.OK`), each of
  `reach_vcg_asgIncHeap`, `reach_vcg_compoundHeap` and
  `reach_vcg_asgPIncHeap` applies on the heap mode's frame with the block
  on either side of the entry memory's `next`. The continuation gets the
  frame after the stores, at the written memory itself.
* **Through an ambiguous `bucket`.** `reach_vcg_asgIncHeap` at the shapes
  of naugraph.c:283–284, `bucket[--bmin] = 0;` with `bucket`'s class
  committed and the index possibly 0, and `bucket[++bmax] = 0;` with the
  class uncommitted, the pointer addition recording its choice.
-/

namespace VerifiedCC.Logic.VCG.Examples.HeapWrapEx

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

/-! ### A concrete heap block, on either side of the entry memory's `next` -/

/-- A live 16-byte block of the environment's heap at address 4096,
every byte the integer byte 0 (a word of a set, emptied). -/
def hblk : Block where
  size := 16
  align := 16
  contents := fun _ => .int 0
  alive := true
  addr := some 4096
  exposed := true
  born := 0
  died := none
  shared := true
  kind := .object true
  owner := .envHeap
  ty := .unknown
  regLike := false

/-- The memory with `hblk` as block 0 and nothing else. -/
def hM : Mem := { Mem.empty with blocks := fun b => if b = 0 then some hblk else none, next := 1, clock := 1 }

theorem hM_blocks {b : BlockId} {blk : Block} (h : hM.blocks b = some blk) : b = 0 ∧ blk = hblk := by
  simp only [hM] at h
  split at h
  · cases h; exact ⟨by assumption, rfl⟩
  · cases h

theorem hM_fresh : Mem.Fresh hM := fun b hb => by
  simp only [hM]
  split
  · simp_all [hM]
  · rfl

theorem hM_noAmb (b₁ b₂ j : Nat) : ¬ hM.AmbAt b₁ b₂ j := by
  rintro (⟨b, blk, i, s, k, h, -, -, -, hc⟩ | ⟨c, hc, -⟩ | ⟨f, h, cs, hf, -⟩)
  · obtain ⟨-, rfl⟩ := hM_blocks h; cases hc
  · cases hc
  · cases hf

theorem hM_ok : MemOK hM := by
  constructor
  · refine ⟨hM_fresh, fun b blk h _ => by obtain ⟨-, rfl⟩ := hM_blocks h; rfl, fun _ => 4096, ?_, ?_, ?_⟩
    · intro b blk h
      obtain ⟨-, rfl⟩ := hM_blocks h
      exact ⟨show 4096 % 16 = 0 by decide, show 0 < 4096 by decide, by decide, fun a ha => by cases ha; rfl⟩
    · intro b b' blk blk' hne h h'
      obtain ⟨rfl, -⟩ := hM_blocks h
      obtain ⟨rfl, -⟩ := hM_blocks h'
      exact absurd rfl hne
    · intro c hc; cases hc
  · intro b blk d h hd; obtain ⟨-, rfl⟩ := hM_blocks h; cases hd
  · intro c hc; cases hc
  · intro b blk h _; obtain ⟨-, rfl⟩ := hM_blocks h; rfl
  · intro b blk i p h _ _ hw
    obtain ⟨-, rfl⟩ := hM_blocks h
    simp only [Mem.getBytes, Mem.wholePtr, hblk, show List.range 8 = [0, 1, 2, 3, 4, 5, 6, 7] from rfl,
      List.map_cons, List.map_nil] at hw
    cases hw
  · intro b blk i p k h _ _ _ hc
    obtain ⟨-, rfl⟩ := hM_blocks h; cases hc
  · exact ⟨fun k _ j hj => hj, fun b₁ b₂ j h => (hM_noAmb _ _ _ h).elim,
      fun b₁ b₂ j _ _ _ h => (hM_noAmb _ _ _ h).elim⟩
  · intro b₁ b₂ j h; exact (hM_noAmb _ _ _ h).elim

theorem hM_heap : HeapBlock hM 0 := ⟨hblk, rfl, rfl, rfl, rfl⟩

/-- The growth case's chain link: `hM` keeps the empty memory, its one
block of the environment's heap new (a synthetic witness, not built by
the allocator's `envAlloc`). -/
theorem keepsH_grow : KeepsH Mem.empty hM where
  next_le := by decide
  old := fun b hb => absurd hb (Nat.not_lt_zero _)
  dead := fun b blk _ h => by obtain ⟨-, rfl⟩ := hM_blocks h; exact .inl ⟨rfl, rfl, rfl⟩
  priv := fun b blk _ h => by obtain ⟨-, rfl⟩ := hM_blocks h; exact .inl ⟨rfl, rfl, rfl⟩
  fresh := hM_fresh
  clock_le := by decide
  ambNext_le := Nat.le_refl _
  rest := rfl

section
variable {L : Linked} {A : Act}

/-- **The growth case is not vacuous**: the heap mode's frame from the
empty entry memory, with the heap block at or past its `next`. -/
theorem grow_witness : FrB true L Mem.empty A [] hM ∧ HeapBlock hM 0 ∧ Mem.empty.next ≤ 0 :=
  ⟨⟨⟨hM_ok, .top keepsH_grow, fun s hs => by simp [flat] at hs, fun s hs => by simp [flat] at hs,
    by simp [flat]⟩, fun s hs => by cases hs⟩, hM_heap, Nat.le_refl _⟩

/-- **The reuse case is not vacuous**: the heap mode's frame with `hM`
as the entry memory, the heap block below its `next`. -/
theorem reuse_witness : FrB true L hM A [] hM ∧ HeapBlock hM 0 ∧ 0 < hM.next :=
  ⟨⟨⟨hM_ok, .top (KeepsB.refl hM_fresh), fun s hs => by simp [flat] at hs, fun s hs => by simp [flat] at hs,
    by simp [flat]⟩, fun s hs => by cases hs⟩, hM_heap, by decide⟩

end

/-- Block 0's first word is a writable 8-byte slot. -/
theorem hM_slot : SlotAt hM 0 0 8 8 :=
  ⟨hblk, rfl, by decide, rfl, fun _ _ _ _ _ h => by simp [Block.ConstAt, hblk] at h⟩

/-- Block 0's first word reads as the integer 0. -/
theorem hM_cell : cellValAt hM 0 0 8 false 8 = some 0 := by decide

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {A : Act} {k : Cont} {stk : List Frame}
  {lhs rhs : Ast.Expr} {o : ArithOp} {kd : ArithKind} {ct : QualType} {tc fc : ConvKind}
  {y z : Int} {kl : IntKind} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- **`ADDELEMENT` on the growth witness's frame**: an integer compound
assignment `lhs op= rhs` meeting `CpdL`'s premises (`|=` is
`ADDELEMENT`'s) on block 0's first word, which reads 0. The lvalue's syntax and
the arithmetic are premises; the word read is `hM`'s. The continuation
gets the written memory itself, the word reading back the stored value,
and the frame from the empty entry memory (on which the write is a
no-op: the block is not there). -/
example (hIK : IKeep I K) (hloc : locVal ⟨L, A⟩ hM lhs = some (.blk 0 0 .whole))
    (hvol : volFree ⟨L, A⟩ lhs = true) (hity : intTy lhs.ty = true) (hkind : lhs.ty.ty = .int kl)
    (hacc : accessOf L.target (L.enums A.unit) lhs.ty = some (.int 8 false, 8))
    (hval : pureVal ⟨L, A⟩ hM rhs = some y) (hconv : intConvKind tc = true ∧ intConvKind fc = true)
    (harith : ∃ kc sg w, ct.ty = .int kc ∧ arithIntOf kd = some (sg, w) ∧
      intArith o sg w (convInt L.target kc 0) y = some z)
    (hKb : ¬ K 0) (hK : ∀ b, K b → b < Mem.empty.next)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k A stk hM, log))
    (hk : ∀ M', M' = VerifiedCC.Logic.setMem hM 0 0 (cpdLBytes 8 (convInt L.target kl z)) →
      cellValAt M' 0 0 8 false 8 = some (wrapInt false 8 (convInt L.target kl z)) →
      FrB true L (VerifiedCC.Logic.setMem Mem.empty 0 0 (cpdLBytes 8 (convInt L.target kl z))) A [] M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k A stk hM, log) :=
  reach_vcg_compoundHeap hIK (grow_witness (L := L) (A := A)).1
    ⟨hloc, hvol, hity, hkind, hacc, hM_slot, hM_cell, hval, hconv, harith⟩ hM_heap hKb hK hI
    fun hF' _ hI' => hk _ rfl (cellValAt_setMem_self hM_slot.readAt _) hF' hI'

/-- **`ADDELEMENT` on the reuse witness's frame**: the same integer
compound assignment, meeting `CpdL`'s premises, with the entry memory
`hM` written too. -/
example (hIK : IKeep I K) (hloc : locVal ⟨L, A⟩ hM lhs = some (.blk 0 0 .whole))
    (hvol : volFree ⟨L, A⟩ lhs = true) (hity : intTy lhs.ty = true) (hkind : lhs.ty.ty = .int kl)
    (hacc : accessOf L.target (L.enums A.unit) lhs.ty = some (.int 8 false, 8))
    (hval : pureVal ⟨L, A⟩ hM rhs = some y) (hconv : intConvKind tc = true ∧ intConvKind fc = true)
    (harith : ∃ kc sg w, ct.ty = .int kc ∧ arithIntOf kd = some (sg, w) ∧
      intArith o sg w (convInt L.target kc 0) y = some z)
    (hKb : ¬ K 0) (hK : ∀ b, K b → b < hM.next)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k A stk hM, log))
    (hk : ∀ M', M' = VerifiedCC.Logic.setMem hM 0 0 (cpdLBytes 8 (convInt L.target kl z)) →
      cellValAt M' 0 0 8 false 8 = some (wrapInt false 8 (convInt L.target kl z)) →
      FrB true L (VerifiedCC.Logic.setMem hM 0 0 (cpdLBytes 8 (convInt L.target kl z))) A [] M' →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k A stk hM, log) :=
  reach_vcg_compoundHeap hIK (reuse_witness (L := L) (A := A)).1
    ⟨hloc, hvol, hity, hkind, hacc, hM_slot, hM_cell, hval, hconv, harith⟩ hM_heap hKb hK hI
    fun hF' _ hI' => hk _ rfl (cellValAt_setMem_self hM_slot.readAt _) hF' hI'

end

/-! ### Each rule, with the block on either side of `next` -/

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- `workperm[nnt++] = i;` on the heap mode's frame, the element's block
allocated at or past the entry memory's `next` (a growing `DYNALLOC1`). -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A Sc M) {S : IAS} (hS : S.OK L A M) {x : String} {s : Slot}
    (hl : look Sc x = some s) (hlay : s.lay = .int S.n S.s S.al) (hbx : S.bx = s.b) (hh : HeapBlock M S.bo)
    (_hgrow : m₀.next ≤ S.bo) (hst : StoreOK (S.mS L.target M) S.bo S.bs)
    (hKo : ¬ K S.bo) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr S.A) k A stk M, log))
    (hk : ∀ M', FrB true L (VerifiedCC.Logic.setMem m₀ S.bo S.off S.bs) A
        (upd Sc x (.int (wrapInt S.s S.n (S.wI L.target)))) M' →
      M' = VerifiedCC.Logic.setMem (S.mS L.target M) S.bo S.off S.bs →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k A stk M, log) :=
  reach_vcg_asgIncHeap hIK hF hS.asgH (E := []) (.inr rfl) hl hlay hbx (.inl hh) (.inl ⟨hh, hst⟩) hKo hK hI
    fun m₀' M₁ hM₁ _ hm₀' hF' _ _ hI' => by
      have e : m₀' = m₀ := by rw [hm₀', hM₁, show (M.commit (.blk S.bo S.o0 .whole) true).ambChoice = m₀.ambChoice from hF.choice.1]
      rw [e, hM₁] at hF'; rw [hM₁] at hI' ⊢
      exact hk _ hF' rfl hI'

/-- `workperm[nnt++] = i;`, the element's block below the entry
memory's `next` (a `DYNALLOC1` that keeps its block). -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A Sc M) {S : IAS} (hS : S.OK L A M) {x : String} {s : Slot}
    (hl : look Sc x = some s) (hlay : s.lay = .int S.n S.s S.al) (hbx : S.bx = s.b) (hh : HeapBlock M S.bo)
    (_hreuse : S.bo < m₀.next) (hst : StoreOK (S.mS L.target M) S.bo S.bs)
    (hKo : ¬ K S.bo) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr S.A) k A stk M, log))
    (hk : ∀ M', FrB true L (VerifiedCC.Logic.setMem m₀ S.bo S.off S.bs) A
        (upd Sc x (.int (wrapInt S.s S.n (S.wI L.target)))) M' →
      M' = VerifiedCC.Logic.setMem (S.mS L.target M) S.bo S.off S.bs →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k A stk M, log) :=
  reach_vcg_asgIncHeap hIK hF hS.asgH (E := []) (.inr rfl) hl hlay hbx (.inl hh) (.inl ⟨hh, hst⟩) hKo hK hI
    fun m₀' M₁ hM₁ _ hm₀' hF' _ _ hI' => by
      have e : m₀' = m₀ := by rw [hm₀', hM₁, show (M.commit (.blk S.bo S.o0 .whole) true).ambChoice = m₀.ambChoice from hF.choice.1]
      rw [e, hM₁] at hF'; rw [hM₁] at hI' ⊢
      exact hk _ hF' rfl hI'

variable {lhs rhs : Ast.Expr} {o : ArithOp} {kd : ArithKind} {ct : QualType} {tc fc : ConvKind} {b off n : Nat}
  {s : Bool} {al : Nat} {x y z : Int} {kl : IntKind} {fe : Bool} {ty : QualType} {cat : ValueCat} {loc : SrcPos}

/-- `ADDELEMENT` into a heap block at or past the entry memory's `next`: the
continuation runs at the written memory. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A Sc M) (ha : CpdL ⟨L, A⟩ M lhs rhs o kd ct tc fc b off n s al x y z kl)
    (hh : HeapBlock M b) (_hgrow : m₀.next ≤ b) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k A stk M, log))
    (hk : ∀ M', FrB true L (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl z))) A Sc M' →
      M' = VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl z)) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k A stk M, log) :=
  reach_vcg_compoundHeap hIK hF ha hh hKb hK hI fun hF' _ hI' => hk _ hF' rfl hI'

/-- `ADDELEMENT` into a heap block below the entry memory's `next`. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A Sc M) (ha : CpdL ⟨L, A⟩ M lhs rhs o kd ct tc fc b off n s al x y z kl)
    (hh : HeapBlock M b) (_hreuse : b < m₀.next) (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k A stk M, log))
    (hk : ∀ M', FrB true L (VerifiedCC.Logic.setMem m₀ b off (cpdLBytes n (convInt L.target kl z))) A Sc M' →
      M' = VerifiedCC.Logic.setMem M b off (cpdLBytes n (convInt L.target kl z)) →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr (.mk (.compoundAssign o kd lhs rhs ct tc fc fe) ty cat loc)) k A stk M, log) :=
  reach_vcg_compoundHeap hIK hF ha hh hKb hK hI fun hF' _ hI' => hk _ hF' rfl hI'

end

section
variable {L : Linked} {E : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- `*--es_ = 0;` (`EMPTYSET0`) into a heap block at or past the entry
memory's `next`: `es_`'s slot takes the moved pointer. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A Sc M) {S : PAS} (hS : S.OK L A M) {x : String} {s : Slot}
    (hl : look Sc x = some s) (hlay : s.lay = .ptr) (hbx : S.bx = s.b)
    (hh : HeapBlock M S.bo) (_hgrow : m₀.next ≤ S.bo)
    (hst : StoreOK (S.mS M) S.bo S.bs) (hKo : ¬ K S.bo)
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (.expr S.A) k A stk M, log))
    (hk : ∀ M', FrB true L (VerifiedCC.Logic.setMem m₀ S.bo S.off S.bs) A (upd Sc x (.ptr S.q')) M' →
      M' = VerifiedCC.Logic.setMem (S.mS M) S.bo S.off S.bs →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k A stk M, log) :=
  reach_vcg_asgPIncHeap hIK hF hS hl hlay hbx hh hst hKo hK hI fun hF' _ hI' => hk _ hF' rfl hI'

/-- `*--es_ = 0;` into a heap block below the entry memory's `next`. -/
example (hIK : IKeep I K) (hF : FrB true L m₀ A Sc M) {S : PAS} (hS : S.OK L A M) {x : String} {s : Slot}
    (hl : look Sc x = some s) (hlay : s.lay = .ptr) (hbx : S.bx = s.b)
    (hh : HeapBlock M S.bo) (_hreuse : S.bo < m₀.next)
    (hst : StoreOK (S.mS M) S.bo S.bs) (hKo : ¬ K S.bo)
    (hK : ∀ b, K b → b < m₀.next) (hI : I (.stmt (.expr S.A) k A stk M, log))
    (hk : ∀ M', FrB true L (VerifiedCC.Logic.setMem m₀ S.bo S.off S.bs) A (upd Sc x (.ptr S.q')) M' →
      M' = VerifiedCC.Logic.setMem (S.mS M) S.bo S.off S.bs →
      I (.stmt .null k A stk M', log) → Reach (openLTS L E) I W Q (.stmt .null k A stk M', log)) :
    Reach (openLTS L E) I W Q (.stmt (.expr S.A) k A stk M, log) :=
  reach_vcg_asgPIncHeap hIK hF hS hl hlay hbx hh hst hKo hK hI fun hF' _ hI' => hk _ hF' rfl hI'

end

/-! ### `bucket[--bmin] = 0;` and `bucket[++bmax] = 0;` through an ambiguous `bucket`

naugraph.c:283–284 store through `bucket`, a static `int *` that
`DYNALLOC1` points to a `malloc` result, which may be ambiguous
(`.amb b₁ bo j`). `reach_vcg_asgIncHeap` takes them through the possibly
ambiguous pointer. In the first, `bucket`'s class already has its choice
(`BucketCommitted`) and the element's block is a reused one, below the
entry memory's `next`; the index `--bmin` may be 0, the choice table is
unchanged, and the final memory is `M` with `bmin`'s store and the
element's bytes written. The second is an isolated test of the commit,
`bucket`'s class with no choice (in nauty the class has its choice by
then, as in the first): the element's block is a heap block, the index
`++bmax` positive, the pointer addition records `j`'s choice, and the
continuation gets that choice, the entry memory given the same choices,
and both writes. -/

section Bucket
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {Sc : List Scope} {M : Mem} {kk : Cont} {stk : List Frame}

/-- `int`. -/
abbrev tI : QualType := .mk (.int .int) {} none
/-- `int *`. -/
abbrev tPI : QualType := .mk (.pointer tI) {} none

/-- `bucket` read, the global `int *`. -/
abbrev rdB (p : SrcPos) : Ast.Expr :=
  .mk (.conv .lvalue (.mk (.var (.global "bucket")) tPI .lvalue p) false false []) tPI .rvalue p

/-- `bucket[--x] = 0` (`inc` false) or `bucket[++x] = 0` (`inc` true),
`x` a local `int`. -/
abbrev bucketAsg (inc : Bool) (x : String) (p : SrcPos) : Ast.Expr :=
  .mk (.assign (.mk (.deref (.mk (.ptrAdd (rdB p)
    (.mk (.incDec true inc (.mk (.var (.local x)) tI .lvalue p) (.signed 32) tI false) tI .rvalue p) 4 false)
    tPI .rvalue p) true) tI .lvalue p) (.mk (.intConst 0) tI .rvalue p)) tI .rvalue p

/-- The bytes of the `int` 0. -/
abbrev zB : List AByte := (bytesOfInt 4 0).map .int

/-- `bucketAsg`'s premises' data: `x`'s block `bx`, value `z` and new
value `r`, the element at index `k` of `bo`. -/
def bucketS (inc : Bool) (x : String) (p : SrcPos) (bx : BlockId) (z r : Int) (bo : BlockId) (k : Nat) : IAS :=
  { O := rdB p, R := .mk (.intConst 0) tI .rvalue p, lv := .mk (.var (.local x)) tI .lvalue p, pre := true,
    inc := inc, k := .signed 32, ct := tI, fe := false, tyI := tI, catI := .rvalue, locI := p, sz := 4,
    sub := false, tP := tPI, catP := .rvalue, locP := p, sb := true, tL := tI, lL := p, ty := tI, cat := .rvalue,
    loc := p, bx := bx, n := 4, s := true, al := 4, x := z, r := r, kl := .int, bo := bo, o0 := 0,
    off := 4 * k, c := .int 4 true, alA := 4, w := .int 0, bs := zB }

/-- **`bucketAsg`'s premises** (`IAS.AsgH`), `bucket` holding `q`, which
points to the start of `bo`, and the index `k` either positive or, at
any index, `q`'s commit a no-op and `q` normalizing to the start of `bo`
(a block pointer, or an ambiguity whose class has its choice). -/
theorem bucket_asgH (hF : FrB heap L m₀ A Sc M) {x : String} {s : Slot} (hl : look Sc x = some s)
    (hlay : s.lay = .int 4 true 4) {z : Int} (hv : s.v = .int z) (hlo : LayOK L A tI (.int 4 true 4))
    {inc : Bool} {r : Int} (har : intArith (if inc then .add else .sub) true 32 (convInt L.target .int z) 1 = some r)
    {p : SrcPos} {q : Ptr} (hO : ptrVal ⟨L, A⟩ M (rdB p) = some q) {bo : BlockId} (hq : PtrTo M q bo 0)
    {blk : Block} (hb : M.blocks bo = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true)
    {k : Nat} (hk : convInt L.target .int r = k) (hsz : 4 * k ≤ blk.size)
    (hfix : 0 < k ∨ (M.commit q true = M ∧ M.norm q = .blk bo 0 .whole)) (hne : bo ≠ s.b)
    (hslot : SlotAt M bo (4 * k) 4 4) (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4))
    (hvol : volFree ⟨L, A⟩ (bucketS inc x p s.b z r bo k).Lx = true)
    (hagO : ∀ e₀, Sub e₀ (rdB p) → ValsAgree ⟨L, A⟩ (storeMem M s.b 4 (convInt L.target .int r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b (rdB p)) :
    (bucketS inc x p s.b z r bo k).AsgH L A M q := by
  obtain ⟨hs, rfl⟩ := lookL_mem hl
  have hok := hF.base.slots s (by simpa [flat] using hs)
  have hva := hok.val; rw [hlay, hv] at hva
  have hkk : (bucketS inc s.x p s.b z r bo k).kk L.target = ((4 * k : Nat) : Int) := by
    show (if false then -incVal L.target true .int z r else incVal L.target true .int z r) * ((4 : Nat) : Int) = _
    simp only [Bool.false_eq_true, ↓reduceIte, incVal]; rw [hk]; push_cast; rw [Int.mul_comm]
  exact
    { ptr :=
        { inc := ⟨⟨.local s.x, tI, p, rfl, hok.loc, hlo.1, hok.vol, hlo.2, rfl⟩, hva.2, .int, true, 32, rfl, rfl, har⟩
          ptr := hO, pto := hq, blk := ⟨blk, hb, hal, hobj, Nat.zero_le _, hsz⟩
          add := by rw [hkk]; show ((0 : Nat) : Int) + ((4 * k : Nat) : Int) = ((4 * k : Nat) : Int); omega
          fix := hfix.imp (fun h => by rw [hkk]; omega) id
          ne := hne, vol := hvol, agO := hagO, avO := havO, blO := .inr ChoiceBlind.varRd }
      acc := hacc, slot := hslot, enc := rfl
      val := .inl ⟨4, true, 0, rfl, rfl, rfl, rfl⟩
      agR := fun e₀ hs => by
        cases hs with
        | refl => exact ⟨rfl, rfl, rfl⟩
        | kid _ hk => cases hk
      avR := fun _ _ _ _ _ _ _ hs => by
        cases hs with
        | kid _ hk => cases hk
      blR := .inr ChoiceBlind.intConst }

/-- **`bucket`'s class has its choice at naugraph.c:283.** Line 273,
`bucket[cnt] = 1;`, runs before the loops of lines 283–284 on each cell, so
the class of `bucket`'s ambiguous pointer (`.amb b₁ bo j`) is committed by
then: at `cnt > 0` by the pointer addition, at `cnt = 0` by the store
through it. -/
def BucketCommitted (M : Mem) (j : Nat) : Prop := M.choiceOf j = some true

/-- **naugraph.c:283, `bucket[--bmin] = 0;`**, `bucket` holding
`.amb b₁ bo j` with its class committed (`BucketCommitted`), the
element's block reused, below the entry memory's `next`. The index may
be 0 (`bmin > cnt ≥ 0`). The choice table is unchanged: the final
memory is `M` with `bmin`'s store and the element's bytes written, and
the entry memory `m₀` with the element's bytes written. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M) {s : Slot} (hl : look Sc "bmin" = some s)
    (hlay : s.lay = .int 4 true 4) {z : Int} (hv : s.v = .int z) (hlo : LayOK L A tI (.int 4 true 4)) {r : Int}
    (har : intArith .sub true 32 (convInt L.target .int z) 1 = some r) {p : SrcPos} {b₁ bo : BlockId} {j : Nat}
    (hO : ptrVal ⟨L, A⟩ M (rdB p) = some (.amb b₁ bo j .whole)) (hch : BucketCommitted M j)
    {blk : Block} (hb : M.blocks bo = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true)
    {k : Nat} (hk : convInt L.target .int r = k) (hsz : 4 * k ≤ blk.size) (hne : bo ≠ s.b)
    (hslot : SlotAt M bo (4 * k) 4 4) (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4))
    (hvol : volFree ⟨L, A⟩ (bucketS false "bmin" p s.b z r bo k).Lx = true)
    (hagO : ∀ e₀, Sub e₀ (rdB p) → ValsAgree ⟨L, A⟩ (storeMem M s.b 4 (convInt L.target .int r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b (rdB p)) (hbo : bo < m₀.next) (hKo : ¬ K bo) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (bucketAsg false "bmin" p)) kk A stk M, log))
    (h : ∀ M', FrB heap L (VerifiedCC.Logic.setMem m₀ bo (4 * k) zB) A
        (upd Sc "bmin" (.int (wrapInt true 4 (convInt L.target .int r)))) M' →
      M' = VerifiedCC.Logic.setMem (storeMem M s.b 4 (convInt L.target .int r)) bo (4 * k) zB →
      I (.stmt .null kk A stk M', log) → Reach (openLTS L E') I W Q (.stmt .null kk A stk M', log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (bucketAsg false "bmin" p)) kk A stk M, log) := by
  have hch' : M.choiceOf j = some true := hch
  have hn : M.norm (.amb b₁ bo j .whole) = .blk bo 0 .whole := by simp [Mem.norm, hch']
  have hc : M.commit (.amb b₁ bo j .whole) true = M := by simp [Mem.commit, hch']
  have hS := bucket_asgH (inc := false) hF hl hlay hv hlo har hO (.inl hn) hb hal hobj hk hsz (.inr ⟨hc, hn⟩) hne
    hslot hacc hvol hagO havO
  exact reach_vcg_asgIncHeap (E := []) hIK hF hS (.inr hc) hl hlay rfl (.inr hbo) (.inr ⟨_, rfl⟩) hKo hK hI
    fun m₀' M₁ hM₁ _ hm₀' hF' _ _ hI' => by
      have e : m₀' = m₀ := by rw [hm₀', hM₁, hc, hF.choice.1]
      rw [e, hM₁, hc] at hF'; rw [hM₁, hc] at hI' ⊢
      exact h _ hF' rfl hI'

/-- **naugraph.c:284's shape, `bucket[++bmax] = 0;`, `bucket`'s class
with no choice** (an isolated test of the commit): the singleton list
(any block `gb`, offset 0) names `bucket`'s pointer for `HInv`; the
element's block is a heap block, the index positive. The continuation
gets `M₁`, `M` with `j`'s choice recorded (`HInv`), the entry memory
given the same choices, and both writes made on top of `M₁`. -/
example (hIK : IKeep I K) (hF : FrB heap L m₀ A Sc M) {s : Slot} (hl : look Sc "bmax" = some s)
    (hlay : s.lay = .int 4 true 4) {z : Int} (hv : s.v = .int z) (hlo : LayOK L A tI (.int 4 true 4)) {r : Int}
    (har : intArith .add true 32 (convInt L.target .int z) 1 = some r) {p : SrcPos} {gb b₁ bo : BlockId}
    {j : Nat} (hO : ptrVal ⟨L, A⟩ M (rdB p) = some (.amb b₁ bo j .whole)) (hb₁ : b₁ ≠ bo)
    (hch : M.choiceOf j = none)
    {blk : Block} (hb : M.blocks bo = some blk) (hal : blk.alive = true) (hobj : blk.isObject = true)
    (hh : HeapBlock M bo) {k : Nat} (hk : convInt L.target .int r = k) (hpos : 0 < k) (hsz : 4 * k ≤ blk.size)
    (hne : bo ≠ s.b) (hslot : SlotAt M bo (4 * k) 4 4)
    (hacc : accessOf L.target (L.enums A.unit) tI = some (.int 4 true, 4))
    (hvol : volFree ⟨L, A⟩ (bucketS true "bmax" p s.b z r bo k).Lx = true)
    (hagO : ∀ e₀, Sub e₀ (rdB p) → ValsAgree ⟨L, A⟩ (storeMem M s.b 4 (convInt L.target .int r)) M e₀)
    (havO : LoadsAvoid ⟨L, A⟩ M s.b (rdB p)) (hKo : ¬ K bo) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (bucketAsg true "bmax" p)) kk A stk M, log))
    (h : ∀ m₀' M₁, HInv M [⟨gb, 0, .amb b₁ bo j .whole, bo, 0⟩] M₁ → M₁.choiceOf j = some true →
      m₀'.ambChoice = M₁.ambChoice →
      FrB heap L (VerifiedCC.Logic.setMem m₀' bo (4 * k) zB) A
        (upd Sc "bmax" (.int (wrapInt true 4 (convInt L.target .int r))))
        (VerifiedCC.Logic.setMem (storeMem M₁ s.b 4 (convInt L.target .int r)) bo (4 * k) zB) →
      I (.stmt .null kk A stk (VerifiedCC.Logic.setMem (storeMem M₁ s.b 4 (convInt L.target .int r)) bo (4 * k) zB),
        log) →
      Reach (openLTS L E') I W Q
        (.stmt .null kk A stk (VerifiedCC.Logic.setMem (storeMem M₁ s.b 4 (convInt L.target .int r)) bo (4 * k) zB),
          log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (bucketAsg true "bmax" p)) kk A stk M, log) := by
  have hS := bucket_asgH (inc := true) hF hl hlay hv hlo har hO (.inr ⟨rfl, b₁, j, hb₁, rfl, hch⟩) hb hal hobj hk
    hsz (.inl hpos) hne hslot hacc hvol hagO havO
  refine reach_vcg_asgIncHeap (E := [⟨gb, 0, .amb b₁ bo j .whole, bo, 0⟩]) hIK hF hS (.inl ⟨_, .head _, rfl⟩) hl
    hlay rfl (.inl hh) (.inr ⟨_, rfl⟩) hKo hK hI fun m₀' M₁ hM₁ hHI hm₀' hF' _ _ hI' => ?_
  have hc : M.ambChoice (M.ambRep j) = none := hch
  refine h m₀' M₁ hHI ?_ (by rw [hm₀']) hF' hI'
  rw [hM₁]; simp [Mem.commit, Mem.choiceOf, hc]

end Bucket

end VerifiedCC.Logic.VCG.Examples.HeapWrapEx
