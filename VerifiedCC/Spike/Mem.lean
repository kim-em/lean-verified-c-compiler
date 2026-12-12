/-
Copyright (c) 2026 the lean-verified-c-compiler contributors.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/

/-!
# The spike's memory model

The memory-bridge spike (PLAN.md, *The memory bridge*) fixes the memory
model before `docs/C-SEMANTICS.md` is frozen. This is the model under
trial. Its design, in brief:

* **Blocks with provenance.** Every object is a block: a size, byte
  contents, a lifetime, and two flags. Pointer values carry provenance
  (ISO/IEC TS 6010, PNVI-ae-udi): a block identifier and an offset, or no
  provenance and a bare address, or (for the "user-disambiguation" case)
  a pair of adjacent blocks with an ambiguity identifier; memory records
  which block the first use that tells them apart picked.
* **Addresses are revealed lazily.** Every object has an address in TS
  6010. Here the address is chosen only when it is first needed: when the
  pointer is converted to an integer, its representation bytes are read as
  integers, or it is passed to the environment. The choice is
  nondeterministic, aligned, does not wrap (one past the end is
  representable), and is disjoint from every other revealed block whose
  lifetime overlaps. Comparing pointers into different blocks reveals
  nothing, but an outcome left unspecified is recorded (`constraints`), and
  later comparisons and revelations must agree with one placement of all
  blocks (`Consistent`). An address that is never revealed never constrains
  the layout, which is what lets the compiler move, merge and remove
  allocations whose address is never observed.
* **Exposure** (TS 6010) is separate from revelation: converting a pointer
  to an integer exposes its block, and only exposed blocks can be found by
  integer-to-pointer conversion.
* **Sharing** with the environment: a block is shared once the
  environment can reach it, which is decided when control passes to the
  environment (`Lang.lean`, `Mem.ExposeClosure`): every exposed live block
  (the environment may cast integers to pointers too), the blocks of
  pointers passed to it, and the blocks of pointers stored whole in shared
  memory. The environment may access shared blocks only.
* **Bytes** are abstract: indeterminate, an integer byte, or the `i`-th
  byte of a pointer's representation. Pointers copied with `memcpy` keep
  their fragments, hence their provenance; pointers copied byte by byte
  through `unsigned char` are exposed by the reads, and regain provenance
  when the bytes are read back as a pointer.
* **Uninitialised reads.** Reading an indeterminate byte through a
  character type yields an indeterminate value; a word read that includes
  an indeterminate byte yields a partly indeterminate value carrying its
  bytes (`Val.mixed`). Such values may only be stored, which writes their
  bytes back unchanged (so byte-wise and word-wise copies of partly
  uninitialised objects are defined and preserve the initialised bytes).
  Every other use of them is undefined.

The model is relational: operations that may reveal addresses are
relations from a memory to a memory.
-/

namespace VerifiedCC.Spike

/-- Block identifiers. Fresh identifiers are never reused. -/
abbrev BlockId := Nat

/-- Pointer values. -/
inductive Ptr where
  /-- Provenance `b`, byte offset `off`, with `off ≤ size b`. -/
  | blk (b : BlockId) (off : Nat)
  /-- Empty provenance, address `a`. The null pointer is `addr 0`. -/
  | addr (a : BitVec 64)
  /-- TS 6010 user disambiguation: an integer-to-pointer conversion of an
  address that is one past the end of exposed block `b₁` and the start of
  exposed block `b₂`. The first use that tells them apart picks one, and
  memory records the pick under the ambiguity identifier `i` (one per
  conversion; copies of the value share it), so every later use, of this
  value or of any copy, agrees (`Mem.norm`). -/
  | amb (b₁ b₂ : BlockId) (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Abstract bytes. -/
inductive AByte where
  /-- An indeterminate byte. -/
  | undef
  | int (v : BitVec 8)
  /-- Byte `i` (`i < 8`, little-endian) of the representation of `p`. -/
  | frag (p : Ptr) (i : Nat)
  deriving DecidableEq, Repr, Inhabited

/-- Values of the spike language. -/
inductive Val where
  /-- An indeterminate value: only the result of a character-type read
  of an indeterminate byte, or of an uninitialised variable. -/
  | undef
  | int (v : BitVec 64)
  | ptr (p : Ptr)
  /-- A partly indeterminate value: the result of a non-character read of
  bytes some of which are indeterminate. It carries its bytes (integer or
  indeterminate, `bytes.length = 8`), so that storing it writes them back
  unchanged (word-wise copies of partly uninitialised objects preserve the
  initialised bytes). Any use other than storing it is undefined, as for
  `undef`. -/
  | mixed (bytes : List AByte)
  deriving DecidableEq, Repr, Inhabited

/-- Block alignment. All blocks are aligned to 8 bytes. -/
def blockAlign : Nat := 8

structure Block where
  size : Nat
  contents : Nat → AByte
  alive : Bool
  /-- The revealed address, if any. -/
  addr : Option Nat
  /-- TS 6010 exposure. Only blocks with a revealed address are exposed. -/
  exposed : Bool
  /-- Logical time of allocation and (if dead) of deallocation. -/
  born : Nat
  died : Option Nat
  /-- Shared with the environment: reachable by it through exported
  symbols, pointers passed to it, exposure, or memory reachable from any of
  these (PLAN.md, *Open semantics*). Only shared blocks may be read or
  written by the environment. Set when control passes to the environment
  (and after an environment read that exposes a block): a block the unit
  exposes while it runs is shared from its next transfer of control on.
  Shared blocks are exposed (the environment can cast too). -/
  shared : Bool := false

/-- A recorded pointer comparison whose result was unspecified: `p == q`
returned `eq` (`Mem.observe`). Every later placement must agree with it. -/
structure PlaceCon where
  p : Ptr
  q : Ptr
  eq : Bool

structure Mem where
  blocks : BlockId → Option Block
  /-- The next fresh block identifier. -/
  next : BlockId
  /-- Logical clock, advanced by every allocation and deallocation. -/
  clock : Nat
  /-- The provenance picked for the ambiguous pointers of each ambiguity
  identifier: `some false` for the first block, `some true` for the second,
  `none` while no use has told them apart. -/
  ambChoice : Nat → Option Bool := fun _ => none
  /-- The next fresh ambiguity identifier. -/
  ambNext : Nat := 0
  /-- The outcomes of the pointer comparisons made so far, as constraints
  on the placement of blocks. They are kept when blocks die: the placement
  covers every block ever allocated, and a block allocated later never has
  a lifetime overlapping a dead one, so constraints about dead blocks
  never restrict it. -/
  constraints : List PlaceCon := []

namespace Mem

def empty : Mem := { blocks := fun _ => none, next := 0, clock := 0 }

def update (m : Mem) (b : BlockId) (blk : Block) : Mem :=
  { m with blocks := fun b' => if b' = b then some blk else m.blocks b' }

/-- Allocate a fresh block of `size` bytes with indeterminate contents. -/
def alloc (m : Mem) (size : Nat) : Mem × BlockId :=
  let blk : Block := { size, contents := fun _ => .undef, alive := true, addr := none,
                       exposed := false, born := m.clock, died := none }
  ({ (m.update m.next blk) with next := m.next + 1, clock := m.clock + 1 }, m.next)

/-- End the lifetime of a block. -/
def free (m : Mem) (b : BlockId) (blk : Block) : Mem :=
  { (m.update b { blk with alive := false, died := some m.clock }) with clock := m.clock + 1 }

def isAlive (m : Mem) (b : BlockId) : Prop := ∃ blk, m.blocks b = some blk ∧ blk.alive

/-- The size of block `b` (`0` if it does not exist). -/
def blockSize (m : Mem) (b : BlockId) : Nat :=
  match m.blocks b with
  | some blk => blk.size
  | none => 0

/-- Block `b` exists and is alive, as a `Bool`. -/
def aliveB (m : Mem) (b : BlockId) : Bool :=
  match m.blocks b with
  | some blk => blk.alive
  | none => false

/-- A pointer value as memory currently interprets it: an ambiguous pointer
whose ambiguity has been resolved is the pointer it was resolved to (one
past the end of `b₁`, or the start of `b₂`). An unresolved one whose
candidates are not both alive is the pointer to the candidate that is
alive: one past the end of `b₁` if `b₂` has died (or both have, and the
pointer is dangling), the start of `b₂` if only `b₁` has died. Lifetimes
never restart, so this reading is permanent, as if the use had recorded the
pick. Every operation on pointer values goes through `norm`; the operations
below on an `amb` pointer are those of an unresolved one whose two
candidates are both alive. -/
def norm (m : Mem) : Ptr → Ptr
  | .amb b₁ b₂ i => match m.ambChoice i with
    | some false => .blk b₁ (m.blockSize b₁)
    | some true => .blk b₂ 0
    | none => if m.aliveB b₂ then (if m.aliveB b₁ then .amb b₁ b₂ i else .blk b₂ 0)
      else .blk b₁ (m.blockSize b₁)
  | p => p

/-- Record that a use of `p` told its ambiguity apart, picking the second
block (`second = true`) or the first. Nothing changes if `p` is not
ambiguous or its ambiguity is already resolved. -/
def commit (m : Mem) (p : Ptr) (second : Bool) : Mem :=
  match p with
  | .amb _ _ i => if m.ambChoice i = none then
      { m with ambChoice := fun j => if j = i then some second else m.ambChoice j } else m
  | _ => m

/-- Pointer arithmetic by `k` on an ambiguous pointer picks the second block
if `k > 0` and the first if `k < 0`; adding `0` picks nothing. -/
def commitAdd (m : Mem) (p : Ptr) (k : Int) : Mem :=
  if k = 0 then m else m.commit p (decide (0 < k))

/-- Allocate a fresh ambiguity identifier (`ambNext`). -/
def bumpAmb (m : Mem) : Mem := { m with ambNext := m.ambNext + 1 }

/-- The lifetimes of two blocks overlap (`b₁` alive now, `b₂` alive at
some point while `b₁` has been). -/
def lifetimesOverlap (b₁ b₂ : Block) : Prop :=
  match b₂.died with
  | none => True
  | some d => b₁.born < d

/-- The address of pointer `p` when every block `b` is at `pl b`. -/
def locOf (pl : BlockId → Nat) : Ptr → Nat
  | .blk b off => pl b + off
  | .addr a => a.toNat
  | .amb _ b₂ _ => pl b₂

/-- `pl` is a placement of all the blocks of `m`, dead or alive, that one
execution of a real machine could have used and that agrees with
everything observed so far: each block aligned, nonzero, not wrapping, and
at its revealed address if it has one; blocks whose lifetimes overlap
disjoint; and every recorded comparison (`constraints`) with the outcome
it had. -/
def Consistent (m : Mem) (pl : BlockId → Nat) : Prop :=
  (∀ b blk, m.blocks b = some blk → pl b % blockAlign = 0 ∧ 0 < pl b ∧ pl b + blk.size < 2 ^ 64 ∧
    ∀ a, blk.addr = some a → pl b = a) ∧
  (∀ b b' blk blk', b ≠ b' → m.blocks b = some blk → m.blocks b' = some blk' →
    lifetimesOverlap blk blk' → lifetimesOverlap blk' blk →
    pl b + blk.size ≤ pl b' ∨ pl b' + blk'.size ≤ pl b) ∧
  ∀ c ∈ m.constraints, decide (locOf pl c.p = locOf pl c.q) = c.eq

/-- `a` is a valid address for block `b` of `m`: aligned, nonzero, no wrap
(one past the end fits in 64 bits), disjoint from every other revealed
block whose lifetime overlaps `b`'s, and the address of `b` in some
consistent placement (so that it respects the comparisons made so far). -/
def ValidAddr (m : Mem) (b : BlockId) (blk : Block) (a : Nat) : Prop :=
  a % blockAlign = 0 ∧ 0 < a ∧ a + blk.size < 2 ^ 64 ∧
  (∀ b' blk' a', b' ≠ b → m.blocks b' = some blk' → blk'.addr = some a' →
    lifetimesOverlap blk blk' → a + blk.size ≤ a' ∨ a' + blk'.size ≤ a) ∧
  ∃ pl, Consistent m pl ∧ pl b = a

/-- Reveal the address of a live block: the existing one, or a
nondeterministically chosen valid one. -/
inductive Reveal (m : Mem) (b : BlockId) : Mem → Nat → Prop
  | known {blk a} : m.blocks b = some blk → blk.alive → blk.addr = some a → Reveal m b m a
  | fresh {blk a} : m.blocks b = some blk → blk.alive → blk.addr = none →
      ValidAddr m b blk a → Reveal m b (m.update b { blk with addr := some a }) a

/-- While some placement is consistent, revealing a live block always
succeeds (at its address in that placement). Allocation keeps a consistent
placement (`Step.scope` requires one), so revelation, hence
pointer-to-integer conversion of a live pointer, never fails for lack of
room: an object that cannot be placed is rejected when it is allocated. -/
theorem reveal_of_consistent {m : Mem} {pl : BlockId → Nat} (hc : Consistent m pl) {b : BlockId} {blk : Block}
    (hb : m.blocks b = some blk) (hal : blk.alive) (hd : blk.died = none) : ∃ m' a, Reveal m b m' a := by
  cases ha : blk.addr with
  | some a => exact ⟨m, a, .known hb hal ha⟩
  | none =>
    obtain ⟨h8, hpos, hlt, -⟩ := hc.1 b blk hb
    refine ⟨_, pl b, .fresh hb hal ha ⟨h8, hpos, hlt, fun b' blk' a' hne hb' ha' hov => ?_, pl, hc, rfl⟩⟩
    have := hc.2.1 b b' blk blk' (Ne.symm hne) hb hb' hov (by simp [lifetimesOverlap, hd])
    rwa [(hc.1 b' blk' hb').2.2.2 a' ha'] at this

/-- Reveal and expose a live block. -/
inductive Expose (m : Mem) (b : BlockId) : Mem → Nat → Prop
  | mk {m' blk a} : Reveal m b m' a → m'.blocks b = some blk →
      Expose m b (m'.update b { blk with exposed := true }) a

/-- Reveal, expose and share a live block with the environment. -/
inductive Share (m : Mem) (b : BlockId) : Mem → Nat → Prop
  | mk {m' blk a} : Reveal m b m' a → m'.blocks b = some blk →
      Share m b (m'.update b { blk with exposed := true, shared := true }) a

/-- The address of a pointer whose block is alive and revealed. -/
def ptrAddr (m : Mem) : Ptr → Option Nat
  | .blk b off => match m.blocks b with
    | some blk => if blk.alive then blk.addr.map (· + off) else none
    | none => none
  | .addr a => some a.toNat
  | .amb _ b₂ _ => match m.blocks b₂ with
    | some blk => if blk.alive then blk.addr else none
    | none => none

/-- A pointer that may be used: its block (if any) is alive. Using a
pointer to an object whose lifetime has ended is undefined: its value is
indeterminate (C11 6.2.4p2). For an unresolved ambiguous pointer, as
interpreted by `norm`, both candidates are alive. -/
def LivePtr (m : Mem) : Ptr → Prop
  | .blk b _ => m.isAlive b
  | .addr _ => True
  | .amb _ b₂ _ => m.isAlive b₂

/-- Pointer-to-integer conversion (C11 6.3.2.3p6; TS 6010: exposes the
provenance). -/
inductive PtrToInt (m : Mem) : Ptr → Mem → BitVec 64 → Prop
  | blk {b off m' a blk} : m.blocks b = some blk → off ≤ blk.size → Expose m b m' a →
      PtrToInt m (.blk b off) m' (BitVec.ofNat 64 (a + off))
  | addr {a} : PtrToInt m (.addr a) m a
  | amb {b₁ b₂ i m' a} : Expose m b₂ m' a → PtrToInt m (.amb b₁ b₂ i) m' (BitVec.ofNat 64 a)

/-- `b` is an exposed live block whose range, including one past the end,
contains address `v`. -/
def Cand (m : Mem) (v : Nat) (b : BlockId) (blk : Block) (a : Nat) : Prop :=
  m.blocks b = some blk ∧ blk.alive ∧ blk.exposed ∧ blk.addr = some a ∧ a ≤ v ∧ v ≤ a + blk.size

/-- Integer-to-pointer conversion (TS 6010, PNVI-ae-udi): the result has
the provenance of the unique exposed live block containing the address,
or is ambiguous between two distinct adjacent ones (with the fresh
ambiguity identifier `m.ambNext`; the conversion then advances it,
`bumpAmb`), or has empty provenance. The two candidates of an ambiguous
result are distinct blocks (twenty-first review): a zero-size block ends
where it starts, so without `b₁ ≠ b₂` the one exposed zero-size block at
an address was both the unique candidate (`one`) and an ambiguity with
itself (`two`). Well-formed memories have no live zero-size block
(`Mem.WF.pos` in `Spike/Progress.lean`). -/
inductive IntToPtr (m : Mem) (v : BitVec 64) : Ptr → Prop
  | none : (∀ b blk a, ¬ Cand m v.toNat b blk a) → IntToPtr m v (.addr v)
  | one {b blk a} : Cand m v.toNat b blk a → (∀ b' blk' a', Cand m v.toNat b' blk' a' → b' = b) →
      IntToPtr m v (.blk b (v.toNat - a))
  | two {b₁ blk₁ a₁ b₂ blk₂ a₂} : b₁ ≠ b₂ → Cand m v.toNat b₁ blk₁ a₁ → Cand m v.toNat b₂ blk₂ a₂ →
      v.toNat = a₁ + blk₁.size → v.toNat = a₂ → IntToPtr m v (.amb b₁ b₂ m.ambNext)

/-- Pointer arithmetic `p + k` (C11 6.5.6p8: the result must stay within
the object or one past its end; otherwise undefined). A pointer with
empty provenance, null included, points into no object, so there is no
rule for it: adding anything to it, zero included, is undefined. On an unresolved
ambiguous pointer a nonzero `k` tells the blocks apart (`commitAdd`
records the pick). -/
inductive PtrAdd (m : Mem) : Ptr → Int → Ptr → Prop
  | blk {b : BlockId} {off : Nat} {k : Int} {blk} : m.blocks b = some blk → blk.alive → 0 ≤ (off : Int) + k →
      (off : Int) + k ≤ blk.size → PtrAdd m (.blk b off) k (.blk b ((off : Int) + k).toNat)
  | ambZero {b₁ b₂ i} : m.isAlive b₂ → PtrAdd m (.amb b₁ b₂ i) 0 (.amb b₁ b₂ i)
  | ambUp {b₁ b₂ i} {k : Int} {blk} : m.blocks b₂ = some blk → blk.alive → 0 < k → k ≤ blk.size →
      PtrAdd m (.amb b₁ b₂ i) k (.blk b₂ k.toNat)
  | ambDown {b₁ b₂ i} {k : Int} {blk} : m.blocks b₁ = some blk → blk.alive → k < 0 → 0 ≤ (blk.size : Int) + k →
      PtrAdd m (.amb b₁ b₂ i) k (.blk b₁ ((blk.size : Int) + k).toNat)

/-- The block and offset of a pointer, as far as equality is concerned. -/
def ptrBlock : Ptr → Option (BlockId × Nat)
  | .blk b off => some (b, off)
  | _ => none

/-- Some consistent placement gives `p == q` the outcome `r`. -/
def PlaceWith (m : Mem) (p q : Ptr) (r : Bool) : Prop :=
  ∃ pl, Consistent m pl ∧ decide (locOf pl p = locOf pl q) = r

/-- Two pointers may share an address: some consistent placement (aligned,
nonzero, not wrapping, revealed blocks where they are, blocks with
overlapping lifetimes disjoint, the comparisons made so far with their
outcomes) makes their addresses equal. For two `blk` pointers into
unrevealed blocks with no recorded comparisons this is, in effect, "one
points one past the end of its block, the other to the start of its block,
and the first block's size is a multiple of `blockAlign`" (plus room in the
address space). -/
def MayAlias (m : Mem) (p q : Ptr) : Prop := PlaceWith m p q true

/-- Record the outcome `r` of comparing `p` and `q`. -/
def observe (m : Mem) (p q : Ptr) (r : Bool) : Mem :=
  { m with constraints := ⟨p, q, r⟩ :: m.constraints }

/-- Pointer equality (C11 6.5.9p6). Pointers into the same block compare
by offset; otherwise by address when both are known. When an address is
not revealed, equality is possible only if some consistent placement makes
the addresses equal (`MayAlias`); then the result is unspecified, but must
be the outcome of some consistent placement (`PlaceWith`), otherwise it is
`false`. The step records the outcome (`observe`), so that later
comparisons and revelations agree with one placement. Comparison never
reveals an address, so that an object whose address is only compared can
still be moved or removed. -/
inductive PtrEq (m : Mem) : Ptr → Ptr → Bool → Prop
  | sameBlock {b o₁ o₂} : m.isAlive b → PtrEq m (.blk b o₁) (.blk b o₂) (o₁ == o₂)
  | known {p q a₁ a₂} : LivePtr m p → LivePtr m q →
      (∀ b o₁ o₂, ¬ (p = .blk b o₁ ∧ q = .blk b o₂)) →
      ptrAddr m p = some a₁ → ptrAddr m q = some a₂ → PtrEq m p q (a₁ == a₂)
  /-- Some address is unrevealed, and the pointers cannot be equal. -/
  | unknownNe {p q} : LivePtr m p → LivePtr m q →
      (∀ b o₁ o₂, ¬ (p = .blk b o₁ ∧ q = .blk b o₂)) →
      (ptrAddr m p = none ∨ ptrAddr m q = none) → ¬ MayAlias m p q → PtrEq m p q false
  /-- Some address is unrevealed, and the pointers may be equal: unspecified. -/
  | unknownMay {p q r} : LivePtr m p → LivePtr m q →
      (∀ b o₁ o₂, ¬ (p = .blk b o₁ ∧ q = .blk b o₂)) →
      (ptrAddr m p = none ∨ ptrAddr m q = none) → MayAlias m p q → PlaceWith m p q r → PtrEq m p q r

/-- Resolve a pointer for an access of `n` bytes: a live block, in bounds,
aligned to `n` (blocks are aligned to `blockAlign`). An access through any
other pointer is undefined (C11 6.5.3.2p4, 6.2.4p2, 6.3.2.3p7; TS 6010:
empty provenance). -/
inductive Resolve (m : Mem) : Ptr → Nat → BlockId → Nat → Prop
  | blk {b off n blk} : m.blocks b = some blk → blk.alive → off + n ≤ blk.size → off % n = 0 →
      Resolve m (.blk b off) n b off
  /-- An access through an unresolved ambiguous pointer can only be to
  `b₂` (it picks `b₂`, recorded by `Load` and `Store`). -/
  | amb {b₁ b₂ i n blk} : m.blocks b₂ = some blk → blk.alive → n ≤ blk.size →
      Resolve m (.amb b₁ b₂ i) n b₂ 0

/-! ### Bytes, loads and stores -/

/-- Little-endian bytes of a 64-bit value. -/
def bytesOf (v : BitVec 64) : List (BitVec 8) := (List.range 8).map fun i => v.extractLsb' (8 * i) 8

/-- The 64-bit value of little-endian bytes. -/
def ofBytes (bs : List (BitVec 8)) : BitVec 64 :=
  (bs.zipIdx.map fun (b, i) => b.zeroExtend 64 <<< (8 * i)).foldl (· ||| ·) 0

/-- Memory chunks: an `unsigned char`, a 64-bit integer, a pointer. -/
inductive Chunk where
  | u8 | i64 | ptr
  deriving DecidableEq, Repr

def Chunk.size : Chunk → Nat
  | .u8 => 1 | .i64 => 8 | .ptr => 8

def getBytes (blk : Block) (off n : Nat) : List AByte := (List.range n).map fun i => blk.contents (off + i)

def setBytes (blk : Block) (off : Nat) (bs : List AByte) : Block :=
  { blk with contents := fun j =>
      if off ≤ j ∧ j < off + bs.length then bs.getD (j - off) .undef else blk.contents j }

/-- Expose the block of every pointer fragment in `bs` that is still alive:
reading a pointer's representation as integers exposes it (TS 6010). -/
inductive ExposeFrags : Mem → List AByte → Mem → Prop
  | nil {m} : ExposeFrags m [] m
  | fragLive {m m₁ m₂ p i bs v} : LivePtr m (m.norm p) → PtrToInt m (m.norm p) m₁ v → ExposeFrags m₁ bs m₂ →
      ExposeFrags m (.frag p i :: bs) m₂
  | fragDead {m m' p i bs} : ¬ LivePtr m (m.norm p) → ExposeFrags m bs m' → ExposeFrags m (.frag p i :: bs) m'
  | other {m m' b bs} : (∀ p i, b ≠ .frag p i) → ExposeFrags m bs m' → ExposeFrags m (b :: bs) m'

/-- Reveal the address of a pointer's block (for an unresolved ambiguous
pointer, of its second block), without exposing it. -/
inductive RevealPtr (m : Mem) : Ptr → Mem → Prop
  | blk {b off m' a} : Reveal m b m' a → RevealPtr m (.blk b off) m'
  | addr {a} : RevealPtr m (.addr a) m
  | amb {b₁ b₂ i m' a} : Reveal m b₂ m' a → RevealPtr m (.amb b₁ b₂ i) m'

/-- Reveal the address of the block of every pointer fragment in `bs` that
is still alive, without exposing it: the bytes then have integer values
(`intByte`), but no block becomes a candidate for an integer-to-pointer
conversion. This is how a pointer-typed load of bytes that are not one
pointer's fragments in order reads them (`Decode.ptrInts`,
`Decode.ptrIndet`): such a load is not a read of the representation as
integers, so it exposes nothing (TS 6010: only a pointer-to-integer
conversion or a read of the representation bytes as integers, before the
load, exposes). -/
inductive RevealFrags : Mem → List AByte → Mem → Prop
  | nil {m} : RevealFrags m [] m
  | fragLive {m m₁ m₂ p i bs} : LivePtr m (m.norm p) → RevealPtr m (m.norm p) m₁ → RevealFrags m₁ bs m₂ →
      RevealFrags m (.frag p i :: bs) m₂
  | fragDead {m m' p i bs} : ¬ LivePtr m (m.norm p) → RevealFrags m bs m' → RevealFrags m (.frag p i :: bs) m'
  | other {m m' b bs} : (∀ p i, b ≠ .frag p i) → RevealFrags m bs m' → RevealFrags m (b :: bs) m'

/-- The integer value of an abstract byte, once its fragments are exposed.
The fragment of a pointer to a dead object is indeterminate. -/
def intByte (m : Mem) : AByte → Option (BitVec 8)
  | .int v => some v
  | .frag p i => (m.ptrAddr (m.norm p)).map fun a => (bytesOf (BitVec.ofNat 64 a)).getD i 0
  | .undef => none

/-- An abstract byte read as an integer byte: its integer value
(`intByte`), or indeterminate. -/
def intAByte (m : Mem) (x : AByte) : AByte :=
  match intByte m x with
  | some v => .int v
  | none => .undef

/-- The bytes of `bs` as integers, if none is indeterminate. -/
def intBytes (m : Mem) (bs : List AByte) : Option (List (BitVec 8)) := bs.mapM (intByte m)

/-- The pointer stored whole in `bs`, if `bs` is its eight fragments in order. -/
def wholePtr (bs : List AByte) : Option Ptr :=
  match bs with
  | .frag p 0 :: _ => if bs = (List.range 8).map (AByte.frag p) then some p else none
  | _ => none

/-- Decode bytes read as `chunk`, exposing pointer fragments read as
integers (`int`, `indet`). A pointer-typed load exposes nothing. -/
inductive Decode (m : Mem) : Chunk → List AByte → Mem → Val → Prop
  /-- A pointer copied whole keeps its provenance. -/
  | ptrWhole {bs p} : wholePtr bs = some p → Decode m .ptr bs m (.ptr p)
  /-- Bytes that are not one pointer's fragments in order, read as a
  pointer: their integer value, with provenance as for an
  integer-to-pointer cast of it. The fragments' blocks are revealed but not
  exposed (`RevealFrags`), so the cast finds only blocks exposed before
  the load: overwriting part of a pointer to an unexposed object and
  reloading it gives no access to the object, while a byte-wise copy
  through character reads (which expose) does. -/
  | ptrInts {bs m' ints p} : wholePtr bs = none → RevealFrags m bs m' → intBytes m' bs = some ints →
      IntToPtr m' (ofBytes ints) p → Decode m .ptr bs m'.bumpAmb (.ptr p)
  | int {c bs m' ints} : c ≠ .ptr → ExposeFrags m bs m' → intBytes m' bs = some ints →
      Decode m c bs m' (.int (ofBytes ints))
  /-- Any indeterminate byte makes the value read indeterminate. A
  character read yields `undef`; a word read yields the partly
  indeterminate value of its bytes read as integers (`mixed`, `intAByte`:
  integer bytes, and the bytes of exposed live pointer fragments, are kept;
  the others are indeterminate), so that storing it back preserves the
  initialised bytes. This includes the eight intact fragments of a pointer
  whose object has died, read as an integer: every byte is indeterminate
  (so the load and copies of its result are defined, and any other use of
  it is undefined). A pointer read whole keeps its provenance instead
  (`ptrWhole`); bytes that are not a whole pointer read as a pointer are
  `ptrIndet`. -/
  | indet {c bs m'} : c ≠ .ptr → ExposeFrags m bs m' → intBytes m' bs = none →
      Decode m c bs m' (if c = .u8 then .undef else .mixed (bs.map m'.intAByte))
  /-- Bytes that are not a whole pointer, some indeterminate, read as a
  pointer: the partly indeterminate value of their integer bytes, as for
  `indet`, but exposing nothing (`RevealFrags`, as for `ptrInts`). -/
  | ptrIndet {bs m'} : wholePtr bs = none → RevealFrags m bs m' → intBytes m' bs = none →
      Decode m .ptr bs m' (.mixed (bs.map m'.intAByte))

/-- Encode a value stored as `chunk`. `none` if the value does not fit the
chunk (a type error in the spike language). -/
def encode : Chunk → Val → Option (List AByte)
  | .u8, .int v => some [.int (v.truncate 8)]
  | .i64, .int v => some ((bytesOf v).map .int)
  | .ptr, .ptr p => some ((List.range 8).map (AByte.frag p))
  | c, .undef => some (List.replicate c.size .undef)
  /- A partly indeterminate word is stored byte for byte; stored as a
  character, its low byte. -/
  | .u8, .mixed bs => some [bs.headD .undef]
  | .i64, .mixed bs | .ptr, .mixed bs => if bs.length = 8 then some bs else none
  | _, _ => none

/-- Load (C11 6.5.3.2p4). An access through an unresolved ambiguous pointer
picks its second block. -/
inductive Load (m : Mem) (c : Chunk) (p : Ptr) : Mem → Val → Prop
  | mk {b off blk m' v} : Resolve m (m.norm p) c.size b off → m.blocks b = some blk →
      Decode (m.commit p true) c (getBytes blk off c.size) m' v → Load m c p m' v

/-- Store. -/
inductive Store (m : Mem) (c : Chunk) (p : Ptr) (v : Val) : Mem → Prop
  | mk {b off blk bs} : Resolve m (m.norm p) c.size b off → m.blocks b = some blk → encode c v = some bs →
      Store m c p v ((m.commit p true).update b (setBytes blk off bs))

end Mem

end VerifiedCC.Spike
