/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapAssign
import TrackerTheorems.VCG.Changes

/-!
# Destinations of heap stores: a heap block, or a block below the entry `next`

A store of integer bytes through a heap pointer writes either a block of
the environment's heap (`HeapBlock`: a block whose metadata marks it
the environment's, `EnvHeap`, such as one `malloc` returned) or a block below the frame's entry memory's `next` (`DYNALLOC1`'s reuse
case: an array an earlier call allocated, known from the specification
only as live, `LiveAt`, and pointed to by a static, `PtrToAt`, not as
the environment's). `HeapDest m₀ M b` is either. The frame holds after
the write on both sides in both cases (`FrB.setMemDest`): a heap block is
no slot's (`FrB.setMem_heap`), and a block below the entry `next` is no
slot of this frame's (`FrB.setMemS_lt`); integer bytes keep the memory
sound in a shared block (`StoreOK.ints`). The bound is on the entry
memory `m₀`, not on `M`: a block in `[m₀.next, M.next)` may be one of
the frame's own slots.

* `HeapDest`, `HeapDest.of_reuse`: the destination, and its introduction
  from the facts the reuse case delivers.
* `FrB.setMemDest`: the frame after the write.
* `FrB.commit_choices`: a commit made at both ends of the frame changes only
  the choices, one new table on both sides keeping the entry memory's
  recorded choices (the choices-only fact of `reach_vcg_incLAmb` and
  `reach_vcg_incLAmb0`, which store into a `HeapDest` block).
* `HeapDest.setMem`, `HeapDest.congr`, `HeapDest.heapInv`: kept by a
  write (to any block), by a memory with the same blocks and an entry
  memory with the same `next`, and so across a heap condition or
  assignment (`HInv`, `FrB.heapInv`): a loop's invariant can carry it.
* `reach_vcg_assignHDestInt`: `lhs = e;` storing an integer through the
  view's location into a `HeapDest` block (`reach_assignHStmt`, the core
  of `reach_vcg_assignHHeapInt`), the frame carried with the
  destination, and the cells after the write when the block holds none.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG

/-- **The destination of a heap store**: a block of the environment's
heap in `M`, or a block below the frame's entry memory's `next`. -/
def HeapDest (m₀ M : Mem) (b : BlockId) : Prop := HeapBlock M b ∨ b < m₀.next

/-- **`DYNALLOC1`'s reuse case**: a live block below the entry memory's
`next` that a static points to is a destination (only the bound is
needed). -/
theorem HeapDest.of_reuse {m₀ M : Mem} {b : BlockId} (hb : b < m₀.next) {sz al : Nat} (_hl : LiveAt M b sz al)
    {slot : BlockId} {o off : Nat} (_hp : PtrToAt M slot o b off) : HeapDest m₀ M b := .inr hb

/-- A heap block stays one after any write (the block's owner and flags
are kept). -/
theorem HeapBlock.setMem {M : Mem} {b : BlockId} (hh : HeapBlock M b) (b' : BlockId) (off : Nat)
    (bs : List AByte) : HeapBlock (VerifiedCC.Logic.setMem M b' off bs) b := by
  by_cases e : b = b'
  · subst e
    obtain ⟨blk, hb, hk⟩ := hh
    exact ⟨Mem.setBytes blk off bs, by rw [setMem_blocks]; simp [hb], hk⟩
  · rwa [HeapBlock, setMem_blocks_ne e]

theorem HeapDest.setMem {m₀ M : Mem} {b : BlockId} (h : HeapDest m₀ M b) (b' : BlockId) (off : Nat)
    (bs : List AByte) :
    HeapDest (VerifiedCC.Logic.setMem m₀ b' off bs) (VerifiedCC.Logic.setMem M b' off bs) b := by
  rcases h with hh | hb
  · exact .inl (hh.setMem b' off bs)
  · exact .inr (by simpa using hb)

theorem HeapDest.congr {m₀ M m₀' M' : Mem} {b : BlockId} (h : HeapDest m₀ M b) (hbl : M'.blocks = M.blocks)
    (hn : m₀'.next = m₀.next) : HeapDest m₀' M' b := by
  rcases h with ⟨blk, hb, hk⟩ | hb
  · exact .inl ⟨blk, by rw [hbl]; exact hb, hk⟩
  · exact .inr (by rw [hn]; exact hb)

theorem HeapDest.heapInv {m₀ M m₀' M₁ : Mem} {E : List HCell} {b : BlockId} (h : HeapDest m₀ M b)
    (hI : HInv M E M₁) (hn : m₀'.next = m₀.next) : HeapDest m₀' M₁ b :=
  h.congr hI.blocks hn

section
variable {L : Linked} {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem}

/-- **A write of integer bytes into a destination**, keeping the frame,
the entry memory written too. -/
theorem FrB.setMemDest (hF : FrB heap L m₀ A S M) {b : BlockId} (hd : HeapDest m₀ M b) (xs : List (BitVec 8))
    (off : Nat) :
    FrB heap L (VerifiedCC.Logic.setMem m₀ b off (xs.map AByte.int)) A S
      (VerifiedCC.Logic.setMem M b off (xs.map AByte.int)) := by
  rcases hd with hh | hb
  · exact hF.setMem_heap hh StoreOK.ints off
  · exact hF.setMemS_lt hb StoreOK.ints off

/-- **A commit made at both ends of the frame changes only the choices**,
the same new table `f` on both sides, keeping every recorded entry of the
entry memory's (a commit records a choice only where there was none): the
choices-only fact of `reach_vcg_assignHDestInt`'s continuation, with the
entry memory's recorded entries kept, for a memory that commits. -/
theorem FrB.commit_choices (hF : FrB heap L m₀ A S M) (q : Ptr) (s : Bool) :
    ∃ f, M.commit q s = { M with ambChoice := f } ∧ m₀.commit q s = { m₀ with ambChoice := f } ∧
      ∀ i v, m₀.ambChoice i = some v → f i = some v := by
  obtain ⟨hc, hr⟩ := hF.choice
  have hq : (M.commit q s).ambChoice = (m₀.commit q s).ambChoice := by
    cases q
    all_goals try simp only [Mem.commit, Mem.choiceOf, hc, hr]
    all_goals first | exact hc | (simp only [apply_ite Mem.ambChoice]; split <;> simp_all)
  refine ⟨(M.commit q s).ambChoice, commit_eq M q s, by rw [hq]; exact commit_eq m₀ q s, fun i v hv => ?_⟩
  rw [hq]
  cases q with
  | amb b₁ b₂ k ps =>
    simp only [Mem.commit]
    split
    · rename_i hn
      simp only
      split
      · rename_i e
        subst e
        simp [Mem.choiceOf, hv] at hn
      · exact hv
    · exact hv
  | _ => exact hv

end

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`lhs = e;` into a destination block, `lhs` and `e` of the fragment
reading through the heap pointer cells `E`** (fmperm's `workperm[i] = 0;`
through a static holding an ambiguous `malloc` result, its block a heap
block or, reused, below the entry memory's `next`): as
`reach_vcg_assignHHeapInt`, the view locating `lhs` at offset `off` of
`b` and evaluating `e` to an integer `v`, for a block `b` that is a
`HeapDest`. `M₁` is the memory just before the byte write, a real memory
of the run (`HInv`; not the choice made), equal to `M` but for its
choices, as the entry memory `m₀'` is to `m₀` with the same choices; the
continuation runs at `setMem M₁ b off …`, the memory after the write,
with the frame written on both sides, the protected blocks' bound, the
destination kept for the written memories, and the cells in the written
memory when `b` holds none of them. -/
theorem reach_vcg_assignHDestInt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs rhs : Ast.Expr}
    {E : List HCell} (hE : HCells M E) (hl : HFrag lhs) {pv : Ptr} (hloc : locVal ⟨L, A⟩ (hview M E) lhs = some pv)
    {b : BlockId} {off : Nat} (hlit : litC (hview M E) pv = .blk b off .whole) (hvol : volFree ⟨L, A⟩ lhs = true)
    {n : Nat} {sg : Bool} {al : Nat} (hacc : accessOf L.target (L.enums A.unit) lhs.ty = some (.int n sg, al))
    (hit : intTy lhs.ty = true) (hs : SlotAt M b off n al) (hd : HeapDest m₀ M b) (hf : HFrag rhs) {v : Int}
    (hv : pureVal ⟨L, A⟩ (hview M E) rhs = some v) {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : ∀ m₀' M₁, FrB heap L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      (∃ f, M₁ = { M with ambChoice := f } ∧ m₀' = { m₀ with ambChoice := f }) →
      FrB heap L (setMem m₀' b off ((bytesOfInt n v).map AByte.int)) A S
        (setMem M₁ b off ((bytesOfInt n v).map AByte.int)) →
      (∀ b', K b' → b' < (setMem m₀' b off ((bytesOfInt n v).map AByte.int)).next) →
      HeapDest (setMem m₀' b off ((bytesOfInt n v).map AByte.int)) (setMem M₁ b off ((bytesOfInt n v).map AByte.int))
        b →
      ((∀ c ∈ E, c.sb ≠ b) → HCells (setMem M₁ b off ((bytesOfInt n v).map AByte.int)) E) →
      I (.stmt .null k A stk (setMem M₁ b off ((bytesOfInt n v).map AByte.int)), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (setMem M₁ b off ((bytesOfInt n v).map AByte.int)), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) := by
  have ha : AsgH ⟨L, A⟩ M E lhs rhs b off (.int n sg) al (.int v) :=
    ⟨hl, ⟨pv, hloc, hlit⟩, hvol, hacc, by simpa [Chunk.size] using hs, hE, hf, .inl ⟨n, sg, v, rfl, rfl, hit, hv⟩⟩
  refine reach_assignHStmt hIK ha hKb hI fun M₁ w bs hI₁ hwr he hI' => ?_
  rw [hwr.int, encode_int] at he; cases he
  obtain ⟨m₀', hF', hm, hn, hq⟩ := hF.heapInv hI₁
  have hd₁ : HeapDest m₀' M₁ b := hd.heapInv hI₁ hn
  exact h m₀' M₁ hF' hm hn hI₁ hq (hF'.setMemDest hd₁ _ off) (by simpa [hn] using hK) (hd₁.setMem b off _)
    (fun hne => (hI₁.cells hE).setMem hne) hI'

end

end VerifiedCC.Logic.VCG
