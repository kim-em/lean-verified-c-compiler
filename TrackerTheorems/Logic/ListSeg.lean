/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import TrackerTheorems.Logic.Keeps
import TrackerTheorems.Logic.MemOK
import TrackerTheorems.Logic.Stack

/-!
# Linked lists over heap blocks

The memory predicates of a singly linked list whose nodes are structures
such as listsort.c's `struct node { unsigned long key; struct node
*next; }` (TRACKER-THEOREMS.md, sections 1.1 and 7), each node a block of
its own. Nothing here names an allocator: a node is any live, writable
object block, with no volatile and no `const` bit in its declared type,
of the node's size whose recorded alignment is
a multiple of the node's (`NodeBlk`), shared with the environment or
not. That last condition is the logic's: its reads (`ReadOK`) take an
access's alignment from the block's recorded one. A block `malloc` makes
(`EnvOps.alloc`) records alignment 1, so its nodes meet `NodeBlk` only
once the logic reads by address alignment, as the semantics does
(TRACKER-THEOREMS.md, section 4.7; an open issue).

* `NodeShape`: a node's layout (its size and alignment, its key's offset
  and access, its `next` pointer's offset), with the facts the lemmas
  need of it (`NodeShape.WF`); `listNode` is `struct node`'s on x86-64.
* `LSeg N m p ns q`: from `p`, the nodes `ns` (each a block and its key,
  in order), linked by their `next` pointers, the last one's `next`
  being `q`. `ListAt N m p ns` is the null-terminated list
  (`q = .addr 0`, C17 6.3.2.3p3).
* `WrAt bs m m'`: `m'` is `m` with writes into the blocks `bs` only, as a
  callee that relinks the nodes it is passed makes them (`WrIn` for a
  set of blocks).

A segment reads only its nodes' blocks (`LSeg.of_blocks`), so it
survives a write to any other block (`LSeg.setMem_not_mem`), a callee's
frame (`LSeg.keepsP`), and writes elsewhere (`LSeg.wrAt`); a store of a
node's `next` changes that node's link only (`nextAt_setNext`,
`keyAt_setNext`), linking it in front of a segment (`LSeg.cons_setNext`).
-/

namespace VerifiedCC.Logic

open VerifiedCC.C VerifiedCC.C.Mem

/-- **The layout of a list node**: the structure's size and alignment,
its key's offset, size, signedness and alignment, and the offset of its
`next` pointer (an 8-byte object pointer). -/
structure NodeShape where
  size : Nat
  align : Nat
  keyOff : Nat
  keyBytes : Nat
  keySigned : Bool
  keyAlign : Nat
  nextOff : Nat

/-- The facts of a layout the lemmas use: the key and the pointer within
the structure and apart, each aligned at its offset and by the
structure's alignment. -/
structure NodeShape.WF (N : NodeShape) : Prop where
  key_pos : 0 < N.keyBytes
  key_le : N.keyOff + N.keyBytes ≤ N.size
  next_le : N.nextOff + 8 ≤ N.size
  apart : N.keyOff + N.keyBytes ≤ N.nextOff ∨ N.nextOff + 8 ≤ N.keyOff
  keyAl_pos : 0 < N.keyAlign
  keyAl_off : N.keyAlign ∣ N.keyOff
  keyAl : N.keyAlign ∣ N.align
  nextAl_off : 8 ∣ N.nextOff
  nextAl : 8 ∣ N.align

/-- `struct node { unsigned long key; struct node *next; }` on x86-64:
16 bytes, aligned to 8, the key at 0 (C17 6.7.2.1p15), `next` at 8 (the
x86-64 System V psABI's alignment of a pointer). -/
def listNode : NodeShape := ⟨16, 8, 0, 8, false, 8, 8⟩

theorem listNode_wf : listNode.WF := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> decide

/-- **A node's block**: live, a writable object, with no volatile and no
`const` bit in its declared type, of at least the node's size, its
recorded alignment a multiple of the node's (module documentation). -/
def NodeBlk (N : NodeShape) (m : Mem) (b : BlockId) : Prop :=
  ∃ blk, m.blocks b = some blk ∧ blk.alive = true ∧ blk.kind = .object true ∧ N.size ≤ blk.size ∧
    N.align ∣ blk.align ∧ blockVolFree blk = true ∧ blockConstFree blk = true

/-- A node's key. -/
def keyAt (N : NodeShape) (m : Mem) (b : BlockId) : Option Int :=
  cellValAt m b N.keyOff N.keyBytes N.keySigned N.keyAlign

/-- A node's `next` pointer. -/
def nextAt (N : NodeShape) (m : Mem) (b : BlockId) : Option Ptr := ptrCellAt m b N.nextOff 8

/-- **A list segment** (module documentation): from `p`, the nodes `ns`,
each its block and key, the last one's `next` being `q`. -/
def LSeg (N : NodeShape) (m : Mem) : Ptr → List (BlockId × Int) → Ptr → Prop
  | p, [], q => p = q
  | p, (b, k) :: ns, q => p = .blk b 0 .whole ∧ NodeBlk N m b ∧ keyAt N m b = some k ∧
      ∃ p', nextAt N m b = some p' ∧ LSeg N m p' ns q

/-- **A null-terminated list** from `p` of the nodes `ns`. -/
abbrev ListAt (N : NodeShape) (m : Mem) (p : Ptr) (ns : List (BlockId × Int)) : Prop := LSeg N m p ns (.addr 0)

/-- The blocks of a list's nodes. -/
abbrev cellsOf (ns : List (BlockId × Int)) : List BlockId := ns.map Prod.fst

/-- The keys of a list's nodes. -/
abbrev keysOf (ns : List (BlockId × Int)) : List Int := ns.map Prod.snd

section
variable {N : NodeShape} {m m' : Mem}

theorem NodeBlk.of_blocks {b : BlockId} (h : NodeBlk N m b) (e : m'.blocks b = m.blocks b) : NodeBlk N m' b := by
  obtain ⟨blk, hb, hr⟩ := h; exact ⟨blk, e.trans hb, hr⟩

theorem keyAt_of_blocks {b : BlockId} (e : m'.blocks b = m.blocks b) : keyAt N m' b = keyAt N m b := by
  simp [keyAt, cellValAt, e]

theorem nextAt_of_blocks {b : BlockId} (e : m'.blocks b = m.blocks b) : nextAt N m' b = nextAt N m b := by
  simp [nextAt, ptrCellAt, e]

/-- **A segment reads only its nodes' blocks.** -/
theorem LSeg.of_blocks {p q : Ptr} {ns : List (BlockId × Int)} (h : LSeg N m p ns q)
    (e : ∀ b ∈ cellsOf ns, m'.blocks b = m.blocks b) : LSeg N m' p ns q := by
  induction ns generalizing p with
  | nil => exact h
  | cons n ns ih =>
    obtain ⟨b, k⟩ := n
    obtain ⟨rfl, hn, hk, p', hp', hs⟩ := h
    have eb := e b (by simp)
    exact ⟨rfl, hn.of_blocks eb, by rw [keyAt_of_blocks eb]; exact hk, p', by rw [nextAt_of_blocks eb]; exact hp',
      ih hs fun b' hb' => e b' (by simp [hb'])⟩

theorem LSeg.nodeBlk {p q : Ptr} {ns : List (BlockId × Int)} (h : LSeg N m p ns q) : ∀ b ∈ cellsOf ns, NodeBlk N m b := by
  induction ns generalizing p with
  | nil => simp
  | cons n ns ih =>
    obtain ⟨b, k⟩ := n
    obtain ⟨-, hn, -, p', -, hs⟩ := h
    intro b' hb'
    simp only [List.map_cons, List.mem_cons] at hb'
    rcases hb' with rfl | hb'
    · exact hn
    · exact ih hs b' hb'

/-- Segments compose. -/
theorem LSeg.append {p q r : Ptr} {ns ns' : List (BlockId × Int)} (h : LSeg N m p ns q) (h' : LSeg N m q ns' r) :
    LSeg N m p (ns ++ ns') r := by
  induction ns generalizing p with
  | nil => cases h; exact h'
  | cons n ns ih =>
    obtain ⟨b, k⟩ := n
    obtain ⟨rfl, hn, hk, p', hp', hs⟩ := h
    exact ⟨rfl, hn, hk, p', hp', ih hs⟩

/-- **A list's head**: null exactly when the list is empty, else its
first node's start. -/
theorem ListAt.head {p : Ptr} {ns : List (BlockId × Int)} (h : ListAt N m p ns) :
    (ns = [] ∧ p = .addr 0) ∨ ∃ b k ns', ns = (b, k) :: ns' ∧ p = .blk b 0 .whole := by
  cases ns with
  | nil => exact .inl ⟨rfl, h⟩
  | cons n ns => obtain ⟨b, k⟩ := n; exact .inr ⟨b, k, ns, rfl, h.1⟩

/-- **A list is determined by its head** (and the memory). -/
theorem ListAt.unique {p : Ptr} {ns ns' : List (BlockId × Int)} (h : ListAt N m p ns) (h' : ListAt N m p ns') :
    ns = ns' := by
  induction ns generalizing p ns' with
  | nil =>
    cases ns' with
    | nil => rfl
    | cons n ns' => obtain ⟨b, k⟩ := n; obtain ⟨rfl, -⟩ := h'; cases h
  | cons n ns ih =>
    obtain ⟨b, k⟩ := n
    obtain ⟨rfl, -, hk, p₁, hp₁, hs⟩ := h
    cases ns' with
    | nil => cases h'
    | cons n' ns' =>
      obtain ⟨b', k'⟩ := n'
      obtain ⟨he, -, hk', p₂, hp₂, hs'⟩ := h'
      cases he
      rw [hk] at hk'; cases hk'
      rw [hp₁] at hp₂; cases hp₂
      rw [ih hs hs']

/-! ### Frames -/

/-- A write to a block outside the segment leaves it. -/
theorem LSeg.setMem_not_mem {p q : Ptr} {ns : List (BlockId × Int)} (h : LSeg N m p ns q) {b : BlockId}
    (hb : b ∉ cellsOf ns) (off : Nat) (bs : List AByte) : LSeg N (setMem m b off bs) p ns q :=
  h.of_blocks fun _ hb' => setMem_blocks_ne (fun e => hb (by rw [← e]; exact hb'))

/-- A memory that keeps a fresh `m` up to constraints (a callee's frame,
`KeepsP`) has its segments. -/
theorem LSeg.keepsP {p q : Ptr} {ns : List (BlockId × Int)} (h : LSeg N m p ns q) (hf : Mem.Fresh m) {M : Mem}
    (hk : KeepsP m M) : LSeg N M p ns q := by
  refine h.of_blocks fun b hb => hk.old ?_
  obtain ⟨blk, hblk, -⟩ := h.nodeBlk b hb
  refine Nat.lt_of_not_le fun hle => ?_
  rw [hf b hle] at hblk; cases hblk

/-! ### Writes into a set of blocks -/

/-- **`m'` is `m` with writes into the blocks `bs`** (module documentation). -/
inductive WrAt (bs : List BlockId) (m : Mem) : Mem → Prop
  | refl : WrAt bs m m
  | set {m' b off bytes} : WrAt bs m m' → b ∈ bs → WrAt bs m (setMem m' b off bytes)

namespace WrAt

variable {bs : List BlockId}

theorem trans {m'' : Mem} (h₁ : WrAt bs m m') (h₂ : WrAt bs m' m'') : WrAt bs m m'' := by
  induction h₂ with
  | refl => exact h₁
  | set _ hb ih => exact .set ih hb

theorem next (h : WrAt bs m m') : m'.next = m.next := by
  induction h with
  | refl => rfl
  | set _ _ ih => rw [setMem_next, ih]

theorem clock (h : WrAt bs m m') : m'.clock = m.clock := by
  induction h with
  | refl => rfl
  | set _ _ ih => rw [setMem_clock, ih]

theorem extCalls (h : WrAt bs m m') : m'.extCalls = m.extCalls := by
  induction h with
  | refl => rfl
  | set _ _ ih => rw [setMem_extCalls, ih]

theorem blocks_not_mem (h : WrAt bs m m') {b : BlockId} (hb : b ∉ bs) : m'.blocks b = m.blocks b := by
  induction h with
  | refl => rfl
  | set _ hb' ih => rw [setMem_blocks_ne (fun e => hb (by rw [e]; exact hb')), ih]

theorem fresh (h : WrAt bs m m') (hf : Mem.Fresh m) : Mem.Fresh m' := by
  induction h with
  | refl => exact hf
  | set _ _ ih => exact fresh_setMem ih _ _ _

/-- The writes change only the blocks' bytes. -/
theorem flags (h : WrAt bs m m') {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    ∃ blk', m'.blocks b = some blk' ∧ { blk' with contents := blk.contents } = blk := by
  induction h with
  | refl => exact ⟨blk, hb, rfl⟩
  | @set m'' b' off bytes _ _ ih =>
    obtain ⟨blk', hb', he⟩ := ih
    by_cases e : b = b'
    · subst e; refine ⟨_, setMem_blocks_self hb', ?_⟩; rw [← he]; rfl
    · exact ⟨blk', by rw [setMem_blocks_ne e]; exact hb', he⟩

theorem none_of (h : WrAt bs m m') {b : BlockId} (hm : m.blocks b = none) : m'.blocks b = none := by
  induction h with
  | refl => exact hm
  | set _ _ ih => exact setMem_none ih

/-- The blocks stay private. -/
theorem shared (h : WrAt bs m m') (hs : ∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.shared = false) :
    ∀ b ∈ bs, ∀ blk, m'.blocks b = some blk → blk.shared = false := by
  intro b hbm blk hb
  cases hm : m.blocks b with
  | none => rw [h.none_of hm] at hb; cases hb
  | some blk₀ =>
    obtain ⟨blk', hb', he⟩ := h.flags hm
    rw [hb] at hb'; cases hb'
    have := hs b hbm blk₀ hm
    rw [← he] at this; exact this

/-- **The writes keep soundness**, the blocks private. -/
theorem memOK (h : WrAt bs m m') (hok : MemOK m) (hs : ∀ b ∈ bs, ∀ blk, m.blocks b = some blk → blk.shared = false) :
    MemOK m' := by
  induction h with
  | refl => exact hok
  | @set m'' b off bytes h' hb ih => exact ih.setMem (h'.shared hs b hb) off bytes

/-- A node stays one. -/
theorem nodeBlk (h : WrAt bs m m') {b : BlockId} (hn : NodeBlk N m b) : NodeBlk N m' b := by
  obtain ⟨blk, hb, ha, hk, hs, hal, hv, hc⟩ := hn
  obtain ⟨blk', hb', he⟩ := h.flags hb
  rw [← he] at ha hk hs hal hv hc
  exact ⟨blk', hb', ha, hk, hs, hal, hv, hc⟩

/-- Writes elsewhere leave a segment. -/
theorem lseg (h : WrAt bs m m') {p q : Ptr} {ns : List (BlockId × Int)} (hl : LSeg N m p ns q)
    (hd : ∀ b ∈ cellsOf ns, b ∉ bs) : LSeg N m' p ns q :=
  hl.of_blocks fun b hb => h.blocks_not_mem (hd b hb)

end WrAt

/-! ### Relinking a node -/

section
variable {b : BlockId}

theorem NodeBlk.readAt_next (hw : N.WF) (h : NodeBlk N m b) : ReadAt m b N.nextOff 8 8 := by
  obtain ⟨blk, hb, ha, hk, hs, hal, hv, -⟩ := h
  exact ⟨blk, hb, by decide, ha, by simp [Block.isObject, hk], by have := hw.next_le; omega,
    .inl (Nat.dvd_trans hw.nextAl hal), hw.nextAl_off, by decide, hv⟩

theorem NodeBlk.slotAt_next (hw : N.WF) (h : NodeBlk N m b) : SlotAt m b N.nextOff 8 8 := by
  obtain ⟨blk, hb, hok⟩ := h.readAt_next hw
  obtain ⟨blk', hb', -, hk, -, -, -, hc⟩ := h
  rw [hb] at hb'; cases hb'
  exact ⟨blk, hb, hok, writableBytes_of_blockConstFree (by simp [Block.isWritable, hk]) hc _ _⟩

theorem NodeBlk.slotAt_key (hw : N.WF) (h : NodeBlk N m b) : SlotAt m b N.keyOff N.keyBytes N.keyAlign := by
  obtain ⟨blk, hb, ha, hk, hs, hal, hv, hc⟩ := h
  exact ⟨blk, hb, ⟨hw.key_pos, ha, by simp [Block.isObject, hk], by have := hw.key_le; omega,
    .inl (Nat.dvd_trans hw.keyAl hal), hw.keyAl_off, hw.keyAl_pos, hv⟩,
    writableBytes_of_blockConstFree (by simp [Block.isWritable, hk]) hc _ _⟩

/-- **Storing a node's `next`** sets that link. -/
theorem nextAt_setNext (hw : N.WF) (h : NodeBlk N m b) (q : Ptr) : nextAt N (storePtrMem m b N.nextOff q) b = some q :=
  ptrCellAt_storePtrMem (h.readAt_next hw) q

/-- ... and leaves the node's key. -/
theorem keyAt_setNext (hw : N.WF) (q : Ptr) : keyAt N (storePtrMem m b N.nextOff q) b = keyAt N m b := by
  unfold keyAt storePtrMem
  exact cellValAt_setMem_disjoint (by rw [ptrFrags_length]; exact hw.apart)

/-- ... and its being a node. -/
theorem NodeBlk.setMem {b' : BlockId} (h : NodeBlk N m b) (off : Nat) (bs : List AByte) :
    NodeBlk N (setMem m b' off bs) b := by
  by_cases e : b = b'
  · subst e
    obtain ⟨blk, hb, hr⟩ := h
    exact ⟨_, setMem_blocks_self hb, by simpa [Mem.setBytes, blockVolFree, blockConstFree] using hr⟩
  · exact h.of_blocks (setMem_blocks_ne e)

/-- **Linking a node in front of a segment** by storing its `next`: the
node, with its key, then the segment, which does not contain it. -/
theorem LSeg.cons_setNext (hw : N.WF) (hn : NodeBlk N m b) {k : Int} (hk : keyAt N m b = some k)
    {r q : Ptr} {ns : List (BlockId × Int)} (hb : b ∉ cellsOf ns) (hl : LSeg N m r ns q) :
    LSeg N (storePtrMem m b N.nextOff r) (.blk b 0 .whole) ((b, k) :: ns) q :=
  ⟨rfl, hn.setMem _ _, by rw [keyAt_setNext hw]; exact hk, r, nextAt_setNext hw hn r, hl.setMem_not_mem hb _ _⟩

end

end

end VerifiedCC.Logic
