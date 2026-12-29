/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.VCG.HeapAssign
import TrackerTheorems.VCG.CallLibc

/-!
# A pointer stored through the view's location

`lhs = e;` for `lhs` accessed with the data-pointer chunk `.ptr` (an
object pointer type, `void *` included; not a function pointer, whose
chunk is `.fnPtr`) and a pointer-valued `e`, both of the fragment reading
through the heap pointer cells `E` (nauty.c:580,
`tcnode_parent->next = tcnode_this;`, and :581,
`tcnode_this->next = NULL;`).

* `reach_vcg_assignHPtrAt`: into a block that is no slot of the frame
  but an object slot's, the view locating `lhs` at offset `off` of it.
  The real run stores a pointer `q` related to the view's value of `e`
  (`LeafRel`).
* `reach_vcg_assignHHeapPtr`: the same into a block of the
  environment's heap (`HeapBlock`).
* `StoreOK.of_blocks`: `StoreOK` depends only on the blocks, so it holds
  at every real memory of the run (`HInv`) once it holds at the view's
  base memory.
-/

open VerifiedCC VerifiedCC.C VerifiedCC.C.Mem VerifiedCC.Sem VerifiedCC.Logic LeanCFrontend LeanCFrontend.Ast
  TrackerTheorems.Run

namespace VerifiedCC.Logic.VCG

/-- `StoreOK` reads only the blocks. -/
theorem StoreOK.of_blocks {M M' : Mem} (h : M'.blocks = M.blocks) {b : BlockId} {bs : List AByte}
    (hs : StoreOK M b bs) : StoreOK M' b bs := by
  simpa only [StoreOK, ShareableBytes, h] using hs

/-! ### Blocks a shared block's pointer may name -/

/-- **Block `b` is shared and has an address**: the condition on the
blocks a pointer's fragments name that `ShareableBytes` and
`MemOK.frags` put on the bytes of a shared object. A store itself may
write any pointer into a shared block (`Mem.Store`); one naming another
block leaves a memory that is not `MemOK`. -/
def SharedPlaced (M : Mem) (b : BlockId) : Prop :=
  ∃ blk, M.blocks b = some blk ∧ blk.shared = true ∧ blk.addr.isSome = true

/-- **`StoreOK` of a pointer's bytes, for any destination block id**,
when each block the pointer names is shared and has an address. (Whether
the destination is live, writable and in bounds is the store's own
premise, not `StoreOK`'s.) -/
theorem StoreOK.ptr_of_placed {M : Mem} {b : BlockId} {q : Ptr} (h : ∀ b₀, PtrBlock q b₀ → SharedPlaced M b₀) :
    StoreOK M b (ptrFrags q) :=
  StoreOK.encode_ptr (VerifiedCC.Logic.encode_ptr q) h

/-- **`hst` of `reach_vcg_assignHPtrAt` from the blocks**: every pointer
related to the view's `pv` names shared blocks with an address when `pv`
does and every cell whose literal `pv` is holds such a pointer. -/
theorem LeafRel.storeOK {M : Mem} {E : List HCell} {pv : Ptr} {b : BlockId}
    (hpv : ∀ b₀, PtrBlock pv b₀ → SharedPlaced M b₀)
    (hc : ∀ c ∈ E, pv = c.lit → ∀ b₀, PtrBlock c.q b₀ → SharedPlaced M b₀) :
    ∀ q, LeafRel E q pv → StoreOK M b (ptrFrags q) := by
  rintro q (rfl | ⟨c, hcE, rfl, e⟩)
  · exact StoreOK.ptr_of_placed hpv
  · exact StoreOK.ptr_of_placed (hc c hcE e)

/-- **Shared, placed blocks stay so**: from `m` to `m'`, a block shared
with an address is still one. The semantics never clears a block's
`shared` flag or its address: a write changes contents (`setMem`), the
run's choices change no block (`HInv`), and an allocation adds a block
(`MallocRet`). -/
def KeepsPlaced (m m' : Mem) : Prop := ∀ b, SharedPlaced m b → SharedPlaced m' b

theorem KeepsPlaced.refl (m : Mem) : KeepsPlaced m m := fun _ h => h

theorem KeepsPlaced.trans {m₁ m₂ m₃ : Mem} (h₁ : KeepsPlaced m₁ m₂) (h₂ : KeepsPlaced m₂ m₃) :
    KeepsPlaced m₁ m₃ := fun b h => h₂ b (h₁ b h)

theorem KeepsPlaced.of_blocks {m m' : Mem} (h : m'.blocks = m.blocks) : KeepsPlaced m m' := by
  intro b ⟨blk, hb, hs, ha⟩; exact ⟨blk, by rw [h]; exact hb, hs, ha⟩

/-- A real memory of the run (`HInv`) has the base memory's blocks. -/
theorem KeepsPlaced.hInv {m₀ m : Mem} {E : List HCell} (h : HInv m₀ E m) : KeepsPlaced m₀ m :=
  KeepsPlaced.of_blocks h.blocks

/-- A write of bytes changes only contents. -/
theorem KeepsPlaced.setMem (m : Mem) (b : BlockId) (off : Nat) (bs : List AByte) :
    KeepsPlaced m (VerifiedCC.Logic.setMem m b off bs) := by
  intro b' ⟨blk, hb, hs, ha⟩
  unfold VerifiedCC.Logic.setMem
  split
  · next blk₀ hblk =>
    by_cases e : b' = b
    · subst e; rw [hblk] at hb; cases hb
      exact ⟨Mem.setBytes blk off bs, by simp [Mem.update], by simpa [Mem.setBytes] using hs,
        by simpa [Mem.setBytes] using ha⟩
    · exact ⟨blk, by simp [Mem.update, e, hb], hs, ha⟩
  · exact ⟨blk, hb, hs, ha⟩

/-- **`malloc` keeps every block of the call's memory** (`MallocRet`):
the arm of `malloc(0)` keeps the block map; the arm of `n ≠ 0` changes
only block `m₀.next`, where the fresh `m₀` has none. -/
theorem KeepsPlaced.mallocRet {m₀ M : Mem} {hh : Nat} {c : ExtCall} {n p : BitVec 64} {v : Val}
    (hf : Mem.Fresh m₀) (h : MallocRet m₀ hh c n p v M) : KeepsPlaced m₀ M := by
  intro b ⟨blk, hb, hs, ha⟩
  have hne : b ≠ m₀.next := fun e => by subst e; rw [hf _ (Nat.le_refl _)] at hb; cases hb
  rcases h with ⟨-, -, -, hbl, -⟩ | ⟨-, -, -, -, -, hold, -⟩
  · exact ⟨blk, by rw [hbl]; exact hb, hs, ha⟩
  · exact ⟨blk, by rw [hold b hne]; exact hb, hs, ha⟩

/-- **The blocks `malloc`'s result names are shared and have an
address** in the memory after the call: the new block is the
environment's heap (`HeapBlk`, exposed and shared at `p`), and the other
block of an ambiguous result is an exposed candidate of the conversion
of `p` (`Mem.IntToPtr.two`, `Mem.Cand`), so shared in a sound memory
(`MemOK.exposed`). The null pointer of `MallocRet`'s `malloc(0)` arm
names no block. -/
theorem MallocRet.shareable {m₀ M : Mem} {hh : Nat} {c : ExtCall} {n p : BitVec 64} {q : Ptr}
    (hok : MemOK M) (h : MallocRet m₀ hh c n p (.ptr q) M) : ∀ b₀, PtrBlock q b₀ → SharedPlaced M b₀ := by
  rcases h with ⟨-, -, hq, -⟩ | ⟨-, -, -, ⟨q', hq, -, hitp, hform⟩, ⟨⟨blk, hb, -, -, -, -, ha, -, hsh, -⟩, -⟩, hold, -⟩
  · cases hq; rintro b₀ (⟨_, _, h⟩ | ⟨_, _, _, _, h, -⟩) <;> cases h
  cases hq
  have hnew : SharedPlaced M m₀.next := ⟨blk, hb, hsh, by simp [ha]⟩
  rcases hform with rfl | ⟨b₁, hne, rfl⟩
  · rintro b₀ (⟨_, _, h⟩ | ⟨_, _, _, _, h, -⟩) <;> cases h
    exact hnew
  · rintro b₀ (⟨_, _, h⟩ | ⟨_, _, _, _, h, e⟩)
    · cases h
    cases h
    rcases e with rfl | rfl
    · cases hitp with
      | two _ hc₁ _ _ _ =>
        obtain ⟨hb₁, -, -, hex, ha₁, -⟩ := hc₁
        have e : M.blocks b₀ = (envAlloc ((m₀.recordExt "malloc" hh c).pushView) n.toNat p.toNat).blocks b₀ := by
          rw [hold b₀ hne]
          simp [envAlloc, Mem.alloc, Mem.update, Mem.recordExt, Mem.pushView, hne]
        rw [hb₁] at e
        exact ⟨_, e, hok.exposed _ _ e hex, by simp [ha₁]⟩
    · exact hnew

section
variable {L : Linked} {E' : EnvSpec} {I W Q : State × List Event → Prop} {K : BlockId → Prop} {log : List Event}
  {heap : Bool} {m₀ : Mem} {A : Act} {S : List Scope} {M : Mem} {k : Cont} {stk : List Frame}

/-- **`lhs = e;` storing a data pointer (chunk `.ptr`) through the view's
location**, into a
block `b` that is no slot of the frame but an object slot's (a static, a
caller's object, the environment's heap): the view locates `lhs` at a
pointer whose literal is offset `off` of `b`, and `e` has the pointer
value `pv` there. The real run stores a pointer `q` related to `pv`
(`LeafRel E q pv`: `pv` itself, or a cell's pointer whose literal `pv`
is). The store shares nothing (`Mem.Store`), so the frame's memory
invariant (`MemOK.frags`, `FragsShared`: each in-bounds pointer
fragment of a shared object names shared blocks with an address) needs `StoreOK` of each such `q`'s bytes: `b`
is not shared, or `q`'s blocks are shared and have an address (`hst`).
The frame is carried at a real memory of the run, written on both sides,
as for `reach_vcg_assignHHeapInt`. -/
theorem reach_vcg_assignHPtrAt (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs rhs : Ast.Expr}
    {E : List HCell} (hE : HCells M E) (hl : HFrag lhs) {lp : Ptr} (hloc : locVal ⟨L, A⟩ (hview M E) lhs = some lp)
    {b : BlockId} {off : Nat} (hlit : litC (hview M E) lp = .blk b off .whole) (hvol : volFree ⟨L, A⟩ lhs = true)
    {al : Nat} (hacc : accessOf L.target (L.enums A.unit) lhs.ty = some (.ptr, al)) (hpt : ptrTy lhs.ty = true)
    (hs : SlotAt M b off 8 al) (hns : ∀ s ∈ flat S, s.b = b → ∃ n al, s.lay = .obj n al) (hf : HFrag rhs)
    {pv : Ptr} (hv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E) rhs = some pv)
    (hst : ∀ q, LeafRel E q pv → StoreOK M b (ptrFrags q)) {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : ∀ m₀' M₁ q, FrB heap L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      LeafRel E q pv →
      FrB heap L (setMem m₀' b off (ptrFrags q)) A S (setMem M₁ b off (ptrFrags q)) →
      (∀ b', K b' → b' < (setMem m₀' b off (ptrFrags q)).next) →
      I (.stmt .null k A stk (setMem M₁ b off (ptrFrags q)), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (setMem M₁ b off (ptrFrags q)), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) := by
  have ha : AsgH ⟨L, A⟩ M E lhs rhs b off .ptr al (.ptr pv) :=
    ⟨⟨hl, ⟨lp, hloc, hlit⟩, hvol, hacc, by simpa [Chunk.size] using hs, hE⟩, hf, .inr ⟨pv, .inl rfl, rfl, hpt, hv⟩⟩
  refine reach_assignHStmt hIK ha hKb hI fun M₁ w bs hI₁ hwr he hI' => ?_
  obtain ⟨q, rfl, hq⟩ := hwr.ptr
  rw [encode_ptr] at he; cases he
  obtain ⟨m₀', hF', hm, hn, -⟩ := hF.heapInv hI₁
  exact h m₀' M₁ q hF' hm hn hI₁ hq
    (hF'.setMemAt (StoreOK.of_blocks hI₁.blocks (hst q hq)) hns off
      (hF'.base.ok.ambJoin_ptr (leafRel_held hE hv hI₁ hq)))
    (by simpa [hn] using hK) hI'

/-- **`lhs = e;` storing a data pointer (chunk `.ptr`) into a block of
the environment's heap** (`tcnode_parent->next = tcnode_this;` with `tcnode_parent` a
`malloc` result): `reach_vcg_assignHPtrAt`, no slot's block being a heap
block. A heap block is shared (`EnvHeap`), so `hst` is that each
related pointer's blocks are shared and have an address. -/
theorem reach_vcg_assignHHeapPtr (hIK : IKeep I K) (hF : FrB heap L m₀ A S M) {lhs rhs : Ast.Expr}
    {E : List HCell} (hE : HCells M E) (hl : HFrag lhs) {lp : Ptr} (hloc : locVal ⟨L, A⟩ (hview M E) lhs = some lp)
    {b : BlockId} {off : Nat} (hlit : litC (hview M E) lp = .blk b off .whole) (hvol : volFree ⟨L, A⟩ lhs = true)
    {al : Nat} (hacc : accessOf L.target (L.enums A.unit) lhs.ty = some (.ptr, al)) (hpt : ptrTy lhs.ty = true)
    (hs : SlotAt M b off 8 al) (hh : HeapBlock M b) (hf : HFrag rhs)
    {pv : Ptr} (hv : VerifiedCC.Logic.ptrVal ⟨L, A⟩ (hview M E) rhs = some pv)
    (hst : ∀ q, LeafRel E q pv → StoreOK M b (ptrFrags q)) {ty : QualType} {cat : ValueCat} {loc : SrcPos}
    (hKb : ¬ K b) (hK : ∀ b, K b → b < m₀.next)
    (hI : I (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log))
    (h : ∀ m₀' M₁ q, FrB heap L m₀' A S M₁ → HeapFrame m₀ m₀' [] → m₀'.next = m₀.next → HInv M E M₁ →
      LeafRel E q pv →
      FrB heap L (setMem m₀' b off (ptrFrags q)) A S (setMem M₁ b off (ptrFrags q)) →
      (∀ b', K b' → b' < (setMem m₀' b off (ptrFrags q)).next) →
      I (.stmt .null k A stk (setMem M₁ b off (ptrFrags q)), log) →
      Reach (openLTS L E') I W Q (.stmt .null k A stk (setMem M₁ b off (ptrFrags q)), log)) :
    Reach (openLTS L E') I W Q (.stmt (.expr (.mk (.assign lhs rhs) ty cat loc)) k A stk M, log) :=
  reach_vcg_assignHPtrAt hIK hF hE hl hloc hlit hvol hacc hpt hs (hF.heap_notSlot hh) hf hv hst hKb hK hI h

end

end VerifiedCC.Logic.VCG
