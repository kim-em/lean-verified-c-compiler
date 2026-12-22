/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Bridge.Basic
import VerifiedCC.C.MemRep

/-!
# The memory bridge: relating block memory to flat memory

The relations of the memory bridge (`docs/design/COMPILER-ARCH.md`,
*The memory bridge*), generalising `Spike/Bridge/Invariant.lean` to the C
semantics' memory (`C.Mem`). Block memory is related to flat memory
through `ta : TA`, the target address of every block: where the flat
machine keeps it (globals at their symbol's address, a slot instance at
its frame offset, an environment object where the environment put it, a
function at its code address). The address is fixed when the block is
created; the source reveals it only when the program observes it, and
then chooses exactly the target's address.

* Pointers (`PtrTgt`): a pointer's target address, which also says the
  pointer is well formed (its block exists, the offset is in bounds or
  one past the end; an ambiguous pointer names two adjacent exposed
  blocks).
* Bytes (`ByteRel`): an indeterminate byte is related to anything, an
  integer byte to itself, the fragment `frag p j` to byte `j` of `p`'s
  target address.
* Values (`ValRel n`, at `n` bits): `undef` to anything, `int v` to
  `BitVec.ofInt n v`, a pointer to its target address, a partly
  indeterminate value to a vector whose bytes are related to its bytes.
* Memory (`MemInv`): every block placed (aligned to its own alignment,
  positive, not wrapping, of positive size), revealed addresses are
  target addresses, exposed blocks are revealed, blocks whose lifetimes
  overlap are disjoint, the bytes of live objects are mapped and related,
  timestamps are consistent, every recorded comparison holds of the
  target addresses (`cons`: flat comparisons are real).

The facts about the stack and the frames (no live block in reserved or
free stack bytes) are not part of `MemInv`: the memory lemmas take what
they need of them as hypotheses (`Clear`), and the bridge's state
relation supplies them.
-/

namespace VerifiedCC.Bridge

open C Flat

/-- Target addresses of blocks. -/
abbrev TA := BlockId → Option Nat

/-- The lifetimes of two blocks overlap (both directions of
`Mem.lifetimesOverlap`). -/
def Overlap (b₁ b₂ : Block) : Prop := Mem.lifetimesOverlap b₁ b₂ ∧ Mem.lifetimesOverlap b₂ b₁

section Rel
variable (ta : TA) (m : Mem)

/-- `t` is the target address of the pointer `p`, and `p` is well formed. -/
def PtrTgt : Ptr → Nat → Prop
  | .blk b off _, t => ∃ blk a, m.blocks b = some blk ∧ ta b = some a ∧ off ≤ blk.size ∧ t = a + off
  | .addr a, t => t = a.toNat
  | .amb b₁ b₂ _ _, t => ∃ blk₁ blk₂ a₁, m.blocks b₁ = some blk₁ ∧ m.blocks b₂ = some blk₂ ∧
      ta b₁ = some a₁ ∧ ta b₂ = some t ∧ t = a₁ + blk₁.size ∧ blk₁.exposed = true ∧ blk₂.exposed = true

/-- A location as a pointer with sub `PtrSub.whole`. `PtrTgt` does not
read the sub, so a recorded comparison's locations (`PlaceCon`) are
related through this. -/
def _root_.VerifiedCC.C.Loc.toPtr : Loc → Ptr
  | .blk b off => .blk b off .whole
  | .addr a => .addr a
  | .amb b₁ b₂ i => .amb b₁ b₂ i .whole

@[simp] theorem _root_.VerifiedCC.C.Loc.toPtr_loc (l : Loc) : l.toPtr.loc = l := by cases l <;> rfl

theorem ptrTgt_loc_toPtr {p : Ptr} {t : Nat} : PtrTgt ta m p.loc.toPtr t ↔ PtrTgt ta m p t := by
  cases p <;> exact Iff.rfl

/-- Byte `j` of the 64-bit address `t`. -/
def addrByte (t : Nat) (j : Nat) : Option (BitVec 8) := (bytesOf (BitVec.ofNat 64 t) 8)[j]?

def ByteRel : AByte → BitVec 8 → Prop
  | .undef, _ => True
  | .int v, w => w = v
  | .frag p j, w => j < 8 ∧ ∃ t, PtrTgt ta m p t ∧ addrByte t j = some w

/-- Values at `n` bits. -/
def ValRel (n : Nat) : Val → BitVec n → Prop
  | .undef, _ => True
  | .int v, w => w = BitVec.ofInt n v
  | .ptr p, w => ∃ t, PtrTgt ta m p t ∧ w = BitVec.ofNat n t
  | .mixed bs, w => bs.length * 8 = n ∧ ∀ i (hi : i < bs.length),
      ByteRel ta m bs[i] ((bytesOf w bs.length)[i]'(by simp [bytesOf]; exact hi))
  | .void, _ => True
  | .f32 b, w => w = BitVec.ofNat n b.toNat
  | .f64 b, w => w = BitVec.ofNat n b.toNat
  | .c32 a b, w => w = ofBytes n (C.bytesOfInt 4 a.toNat ++ C.bytesOfInt 4 b.toNat)
  | .c64 a b, w => w = ofBytes n (C.bytesOfInt 8 a.toNat ++ C.bytesOfInt 8 b.toNat)
  -- No structure or union value is held in a register (the intake has none).
  | .agg _, _ => False

end Rel

/-- No live block meets `[lo, hi)`. -/
def Clear (ta : TA) (m : Mem) (lo hi : Nat) : Prop :=
  ∀ b blk a, m.blocks b = some blk → blk.alive = true → ta b = some a → a + blk.size ≤ lo ∨ hi ≤ a

/-- The memory invariant. -/
structure MemInv (ta : TA) (m : Mem) (f : FMem) : Prop where
  alloc : ∀ b, (m.blocks b).isSome ↔ b < m.next
  placed : ∀ b blk, m.blocks b = some blk →
    ∃ a, ta b = some a ∧ a % blk.align = 0 ∧ 0 < a ∧ a + blk.size ≤ Mem.addrBound
  pos : ∀ b blk, m.blocks b = some blk → 0 < blk.size
  revealed : ∀ b blk a, m.blocks b = some blk → blk.addr = some a → ta b = some a
  exposed : ∀ b blk, m.blocks b = some blk → blk.exposed = true → blk.addr.isSome
  disjoint : ∀ b b' blk blk' a a', b ≠ b' → m.blocks b = some blk → m.blocks b' = some blk' →
    ta b = some a → ta b' = some a' → Overlap blk blk' → a + blk.size ≤ a' ∨ a' + blk'.size ≤ a
  contents : ∀ b blk a i, m.blocks b = some blk → blk.alive = true → blk.isObject = true → ta b = some a →
    i < blk.size → ∃ w, f (a + i) = some w ∧ ByteRel ta m (blk.contents i) w
  born : ∀ b blk, m.blocks b = some blk → blk.born < m.clock
  died : ∀ b blk d, m.blocks b = some blk → blk.died = some d → d < m.clock
  aliveIff : ∀ b blk, m.blocks b = some blk → (blk.alive = true ↔ blk.died = none)
  /-- The recorded comparisons hold of the target addresses. -/
  cons : ∀ c ∈ m.constraints, ∃ t₁ t₂, PtrTgt ta m c.p.toPtr t₁ ∧ PtrTgt ta m c.q.toPtr t₂ ∧ decide (t₁ = t₂) = c.eq

/-- Recording a return's mask (`Mem.recordRet`, #699) keeps `MemInv`. -/
theorem MemInv.recordRet {ta : TA} {m : Mem} {f : FMem} (h : MemInv ta m f) : MemInv ta m.recordRet f := by
  cases h; constructor <;> assumption

/-- Pushing or popping a view at a handoff (#699) keeps `MemInv`. -/
theorem MemInv.pushView {ta : TA} {m : Mem} {f : FMem} (h : MemInv ta m f) : MemInv ta m.pushView f := by
  cases h; constructor <;> assumption

theorem MemInv.popView {ta : TA} {m : Mem} {f : FMem} (h : MemInv ta m f) : MemInv ta m.popView f := by
  cases h; constructor <;> assumption

/-! ### Extending the memory -/

/-- `m'` extends `m`, with target addresses `ta'` extending `ta`: existing
blocks keep their target address, size and exposure. The relations are
monotone in it. -/
structure MemExt (ta ta' : TA) (m m' : Mem) : Prop where
  ta_eq : ∀ b, (m.blocks b).isSome → ta' b = ta b
  blk : ∀ b blk, m.blocks b = some blk → ∃ blk', m'.blocks b = some blk' ∧ blk'.size = blk.size ∧
    (blk.exposed = true → blk'.exposed = true)

namespace MemExt
variable {ta ta' ta'' : TA} {m m' m'' : Mem}

theorem refl (ta : TA) (m : Mem) : MemExt ta ta m m :=
  ⟨fun _ _ => rfl, fun _ blk h => ⟨blk, h, rfl, id⟩⟩

theorem trans (h₁ : MemExt ta ta' m m') (h₂ : MemExt ta' ta'' m' m'') : MemExt ta ta'' m m'' where
  ta_eq b hb := by
    obtain ⟨blk, hblk⟩ := Option.isSome_iff_exists.1 hb
    obtain ⟨blk', h', -, -⟩ := h₁.blk b blk hblk
    rw [h₂.ta_eq b (by simp [h']), h₁.ta_eq b hb]
  blk b blk h := by
    obtain ⟨blk', h', hs', he'⟩ := h₁.blk b blk h
    obtain ⟨blk'', h'', hs'', he''⟩ := h₂.blk b blk' h'
    exact ⟨blk'', h'', by rw [hs'', hs'], fun h => he'' (he' h)⟩

theorem ptrTgt (h : MemExt ta ta' m m') {p : Ptr} {t : Nat} (hp : PtrTgt ta m p t) : PtrTgt ta' m' p t := by
  cases p with
  | blk b off =>
    obtain ⟨blk, a, hb, hta, hoff, rfl⟩ := hp
    obtain ⟨blk', hb', hs, -⟩ := h.blk b blk hb
    exact ⟨blk', a, hb', by rw [h.ta_eq b (by simp [hb]), hta], by omega, rfl⟩
  | addr a => exact hp
  | amb b₁ b₂ _ =>
    obtain ⟨blk₁, blk₂, a₁, h₁, h₂, hta₁, hta₂, rfl, he₁, he₂⟩ := hp
    obtain ⟨blk₁', h₁', hs₁, he₁'⟩ := h.blk b₁ blk₁ h₁
    obtain ⟨blk₂', h₂', -, he₂'⟩ := h.blk b₂ blk₂ h₂
    exact ⟨blk₁', blk₂', a₁, h₁', h₂', by rw [h.ta_eq b₁ (by simp [h₁]), hta₁],
      by rw [h.ta_eq b₂ (by simp [h₂]), hta₂], by rw [hs₁], he₁' he₁, he₂' he₂⟩

theorem byteRel (h : MemExt ta ta' m m') {v : AByte} {w : BitVec 8} (hv : ByteRel ta m v w) :
    ByteRel ta' m' v w := by
  cases v with
  | undef => trivial
  | int => exact hv
  | frag p j => obtain ⟨hj, t, ht, hw⟩ := hv; exact ⟨hj, t, h.ptrTgt ht, hw⟩

theorem valRel (h : MemExt ta ta' m m') {n : Nat} {v : Val} {w : BitVec n} (hv : ValRel ta m n v w) :
    ValRel ta' m' n v w := by
  cases v with
  | undef | void => trivial
  | int | f32 | f64 | c32 | c64 => exact hv
  | ptr p => obtain ⟨t, ht, rfl⟩ := hv; exact ⟨t, h.ptrTgt ht, rfl⟩
  | mixed bs => exact ⟨hv.1, fun i hi => h.byteRel (hv.2 i hi)⟩
  | agg _ => exact hv

theorem cons (h : MemExt ta ta' m m') (hcs : m'.constraints = m.constraints)
    (hc : ∀ c ∈ m.constraints, ∃ t₁ t₂, PtrTgt ta m c.p.toPtr t₁ ∧ PtrTgt ta m c.q.toPtr t₂ ∧ decide (t₁ = t₂) = c.eq) :
    ∀ c ∈ m'.constraints, ∃ t₁ t₂, PtrTgt ta' m' c.p.toPtr t₁ ∧ PtrTgt ta' m' c.q.toPtr t₂ ∧ decide (t₁ = t₂) = c.eq := by
  intro c hmem
  rw [hcs] at hmem
  obtain ⟨t₁, t₂, h₁, h₂, h₃⟩ := hc c hmem
  exact ⟨t₁, t₂, h.ptrTgt h₁, h.ptrTgt h₂, h₃⟩

/-- Memories with the same blocks (they differ only in the bookkeeping of
ambiguous pointers). -/
theorem ofBlocks {ta : TA} {m m' : Mem} (h : m'.blocks = m.blocks) : MemExt ta ta m m' :=
  ⟨fun _ _ => rfl, fun b blk hb => ⟨blk, by rw [h]; exact hb, rfl, id⟩⟩

end MemExt

/-! ### Bookkeeping that changes no block -/

@[simp] theorem Mem.commit_blocks (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).blocks = m.blocks := by
  unfold Mem.commit; split <;> (try split) <;> rfl
@[simp] theorem Mem.commit_next (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).next = m.next := by
  unfold Mem.commit; split <;> (try split) <;> rfl
@[simp] theorem Mem.commit_clock (m : Mem) (p : Ptr) (c : Bool) : (m.commit p c).clock = m.clock := by
  unfold Mem.commit; split <;> (try split) <;> rfl
@[simp] theorem Mem.commit_constraints (m : Mem) (p : Ptr) (c : Bool) :
    (m.commit p c).constraints = m.constraints := by
  unfold Mem.commit; split <;> (try split) <;> rfl
@[simp] theorem Mem.commitAdd_blocks (m : Mem) (p : Ptr) (k : Int) : (m.commitAdd p k).blocks = m.blocks := by
  unfold Mem.commitAdd; split <;> simp
@[simp] theorem Mem.commitAdd_next (m : Mem) (p : Ptr) (k : Int) : (m.commitAdd p k).next = m.next := by
  unfold Mem.commitAdd; split <;> simp
@[simp] theorem Mem.commitAdd_clock (m : Mem) (p : Ptr) (k : Int) : (m.commitAdd p k).clock = m.clock := by
  unfold Mem.commitAdd; split <;> simp
@[simp] theorem Mem.commitAdd_constraints (m : Mem) (p : Ptr) (k : Int) :
    (m.commitAdd p k).constraints = m.constraints := by
  unfold Mem.commitAdd; split <;> simp
@[simp] theorem Mem.bumpAmb_constraints (m : Mem) : m.bumpAmb.constraints = m.constraints := rfl
@[simp] theorem Mem.bumpAmb_blocks (m : Mem) : m.bumpAmb.blocks = m.blocks := rfl
@[simp] theorem Mem.bumpAmb_next (m : Mem) : m.bumpAmb.next = m.next := rfl
@[simp] theorem Mem.bumpAmb_clock (m : Mem) : m.bumpAmb.clock = m.clock := rfl
@[simp] theorem Mem.update_constraints (m : Mem) (b : BlockId) (blk : Block) :
    (m.update b blk).constraints = m.constraints := rfl
@[simp] theorem Mem.update_next (m : Mem) (b : BlockId) (blk : Block) : (m.update b blk).next = m.next := rfl
@[simp] theorem Mem.update_clock (m : Mem) (b : BlockId) (blk : Block) : (m.update b blk).clock = m.clock := rfl
@[simp] theorem Mem.update_self (m : Mem) (b : BlockId) (blk : Block) : (m.update b blk).blocks b = some blk := by
  simp [Mem.update]
@[simp] theorem Mem.update_ne (m : Mem) {b b' : BlockId} (blk : Block) (h : b' ≠ b) :
    (m.update b blk).blocks b' = m.blocks b' := by
  simp [Mem.update, h]
theorem Mem.update_blocks (m : Mem) (b b' : BlockId) (blk : Block) :
    (m.update b blk).blocks b' = if b' = b then some blk else m.blocks b' := rfl
theorem Mem.update_update (m : Mem) (b : BlockId) (x y : Block) : (m.update b x).update b y = m.update b y := by
  simp only [Mem.update]
  congr 1
  funext b'
  split <;> rfl

/-- The relations depend on the memory only through its blocks. -/
theorem PtrTgt.congr {ta : TA} {m m' : Mem} (h : m'.blocks = m.blocks) {p : Ptr} {t : Nat}
    (hp : PtrTgt ta m p t) : PtrTgt ta m' p t := (MemExt.ofBlocks h).ptrTgt hp

/-- The invariant depends on the memory only through its blocks, `next`,
`clock` and `constraints`. -/
theorem MemInv.congr {ta : TA} {m m' : Mem} {f : FMem} (hI : MemInv ta m f)
    (hb : m'.blocks = m.blocks) (hn : m'.next = m.next) (hc : m'.clock = m.clock)
    (hcs : m'.constraints = m.constraints) : MemInv ta m' f := by
  obtain ⟨B, N, C, A, X, K⟩ := m
  obtain ⟨B', N', C', A', X', K'⟩ := m'
  simp only at hb hn hc hcs; subst hb hn hc hcs
  exact ⟨hI.1, hI.2, hI.3, hI.4, hI.5, hI.6, hI.7, hI.8, hI.9, hI.10, hI.11⟩

theorem MemInv.commit {ta : TA} {m : Mem} {f : FMem} (hI : MemInv ta m f) (p : Ptr) (c : Bool) :
    MemInv ta (m.commit p c) f := hI.congr (by simp) (by simp) (by simp) (by simp)

theorem MemInv.zeroPick {ta : TA} {m m' : Mem} {f : FMem} (hI : MemInv ta m f) {ok p b}
    (h : Mem.ZeroPick m ok p b m') : MemInv ta m' f := by
  rcases h.memEq with rfl | ⟨q, c, rfl⟩
  · exact hI
  · exact hI.commit q c

theorem MemInv.commitAdd {ta : TA} {m : Mem} {f : FMem} (hI : MemInv ta m f) (p : Ptr) (k : Int) :
    MemInv ta (m.commitAdd p k) f := hI.congr (by simp) (by simp) (by simp) (by simp)

theorem MemInv.bumpAmb {ta : TA} {m : Mem} {f : FMem} (hI : MemInv ta m f) : MemInv ta m.bumpAmb f :=
  hI.congr rfl rfl rfl rfl

/-! ### Target placements -/

/-- The target placement as a total function (`0` for identifiers with no block). -/
def taTot (ta : TA) : BlockId → Nat := fun b => (ta b).getD 0

/-- The target address of a pointer is its address under the target placement. -/
theorem PtrTgt.locOf {ta : TA} {m : Mem} {p : Ptr} {t : Nat} (h : PtrTgt ta m p t) :
    Mem.locOf (taTot ta) p.loc = t := by
  cases p with
  | blk b off =>
    obtain ⟨blk, a, -, hta, -, rfl⟩ := h
    simp [Mem.locOf, taTot, hta]
  | addr a => exact h.symm
  | amb b₁ b₂ i =>
    obtain ⟨-, -, -, -, -, -, hta, -⟩ := h
    simp [Mem.locOf, taTot, hta]

/-- A resolved ambiguous pointer has the target address of the unresolved one. -/
theorem PtrTgt.norm {ta : TA} {m : Mem} {p : Ptr} {t : Nat} (h : PtrTgt ta m p t) : PtrTgt ta m (m.norm p) t := by
  cases p with
  | amb b₁ b₂ i =>
    obtain ⟨blk₁, blk₂, a₁, h₁, h₂, hta₁, hta₂, rfl, -, -⟩ := id h
    simp only [Mem.norm]
    split
    · exact ⟨blk₁, a₁, h₁, hta₁, by simp [Mem.blockSize, h₁], by simp [Mem.blockSize, h₁]⟩
    · exact ⟨blk₂, a₁ + blk₁.size, h₂, hta₂, Nat.zero_le _, rfl⟩
    · split
      · split
        · exact h
        · exact ⟨blk₂, a₁ + blk₁.size, h₂, hta₂, Nat.zero_le _, rfl⟩
      · exact ⟨blk₁, a₁, h₁, hta₁, by simp [Mem.blockSize, h₁], by simp [Mem.blockSize, h₁]⟩
  | _ => exact h

theorem PtrTgt.unique {ta : TA} {m : Mem} {p : Ptr} {t t' : Nat} (h : PtrTgt ta m p t) (h' : PtrTgt ta m p t') :
    t = t' := by
  cases p with
  | blk b off =>
    obtain ⟨blk, a, hb, hta, -, rfl⟩ := h
    obtain ⟨blk', a', hb', hta', -, rfl⟩ := h'
    rw [hta] at hta'; cases hta'; rfl
  | addr => rw [h, h']
  | amb b₁ b₂ =>
    obtain ⟨-, -, -, -, -, -, hta, -⟩ := h
    obtain ⟨-, -, -, -, -, -, hta', -⟩ := h'
    rw [hta] at hta'; cases hta'; rfl

theorem overlap_of_alive {blk blk' : Block} (h : blk.died = none) (h' : blk'.died = none) :
    Overlap blk blk' := by
  simp [Overlap, Mem.lifetimesOverlap, h, h']

namespace MemInv
variable {ta : TA} {m : Mem} {f : FMem}

theorem lt_of_ptrTgt (hI : MemInv ta m f) {p : Ptr} {t : Nat} (h : PtrTgt ta m p t) : t < 2 ^ 64 := by
  cases p with
  | blk b off =>
    obtain ⟨blk, a, hb, hta, hoff, rfl⟩ := h
    obtain ⟨a', hta', -, -, hlt⟩ := hI.placed b blk hb
    rw [hta] at hta'; cases hta'; unfold Mem.addrBound at hlt; omega
  | addr a => rw [h]; exact a.isLt
  | amb b₁ b₂ =>
    obtain ⟨blk₁, blk₂, a₁, h₁, -, hta₁, -, rfl, -⟩ := h
    obtain ⟨a', hta', -, -, hlt⟩ := hI.placed b₁ blk₁ h₁
    rw [hta₁] at hta'; cases hta'; unfold Mem.addrBound at hlt; omega

theorem disjoint_alive (hI : MemInv ta m f) {b b' : BlockId} {blk blk' : Block} {a a' : Nat}
    (hne : b ≠ b') (hb : m.blocks b = some blk) (hb' : m.blocks b' = some blk')
    (ha : blk.alive = true) (ha' : blk'.alive = true) (hta : ta b = some a) (hta' : ta b' = some a') :
    a + blk.size ≤ a' ∨ a' + blk'.size ≤ a :=
  hI.disjoint b b' blk blk' a a' hne hb hb' hta hta'
    (overlap_of_alive ((hI.aliveIff b blk hb).1 ha) ((hI.aliveIff b' blk' hb').1 ha'))

theorem ta_of_blocks (hI : MemInv ta m f) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) :
    ∃ a, ta b = some a := by
  obtain ⟨a, h, -⟩ := hI.placed b blk hb; exact ⟨a, h⟩

theorem next_fresh (hI : MemInv ta m f) : m.blocks m.next = none := by
  cases h : m.blocks m.next with
  | none => rfl
  | some _ => exact absurd ((hI.alloc m.next).1 (by simp [h])) (Nat.lt_irrefl _)

theorem ne_next (hI : MemInv ta m f) {b : BlockId} {blk : Block} (hb : m.blocks b = some blk) : b ≠ m.next := by
  intro h; subst h; rw [hI.next_fresh] at hb; cases hb

/-- Every block at its target address: a placement consistent with the
source memory. -/
theorem consistent (hI : MemInv ta m f) : Mem.Consistent m (taTot ta) := by
  refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' h1 h2 => ?_, fun c hc => ?_⟩
  · obtain ⟨a, ha, h8, hpos, hlt⟩ := hI.placed b blk hb
    simp only [taTot, ha, Option.getD_some]
    have hrev : ∀ a', blk.addr = some a' → a = a' := fun a' hadd => by
      have := hI.revealed b blk a' hb hadd; rw [ha] at this; cases this; rfl
    exact ⟨h8, hpos, Block.fits_of_le h8 hpos hlt hrev, hrev⟩
  · obtain ⟨a, ha, -⟩ := hI.placed b blk hb
    obtain ⟨a', ha', -⟩ := hI.placed b' blk' hb'
    simp only [taTot, ha, ha', Option.getD_some]
    exact hI.disjoint b b' blk blk' a a' hne hb hb' ha ha' ⟨h1, h2⟩
  · obtain ⟨t₁, t₂, h₁, h₂, h₃⟩ := hI.cons c hc
    have e₁ := h₁.locOf; have e₂ := h₂.locOf; rw [Loc.toPtr_loc] at e₁ e₂
    rw [e₁, e₂]; exact h₃

/-- The target addresses are a consistent placement (`hI.consistent`)
and bounded (`hI.placed`), so they are a placement that counts
(`Mem.Placement`). -/
theorem placement (hI : MemInv ta m f) : Mem.Placement m (taTot ta) :=
  Mem.placement_of_bounded hI.consistent fun b blk hb => by
    obtain ⟨a, ha, -, -, hlt⟩ := hI.placed b blk hb
    simp only [taTot, ha, Option.getD_some]; exact hlt

/-- The target addresses are a bounded consistent placement of a memory
related to a target memory. That is enough for `Mem.KeepsBound` from
any predecessor `m₀`. -/
theorem keepsBound (hI : MemInv ta m f) {m₀ : Mem} : Mem.KeepsBound m₀ m :=
  Mem.keepsBound_of_bounded ⟨taTot ta, hI.consistent, fun b blk hb => by
    obtain ⟨a, ha, -, -, hlt⟩ := hI.placed b blk hb
    simp only [taTot, ha, Option.getD_some]; exact hlt⟩

/-- The source can reveal a live block at its target address. -/
theorem validAddr (hI : MemInv ta m f) {b : BlockId} {blk : Block} {a : Nat}
    (hb : m.blocks b = some blk) (hal : blk.alive = true) (ha : ta b = some a) : Mem.ValidAddr m b blk a := by
  obtain ⟨a', ha', h8, hpos, hlt⟩ := hI.placed b blk hb
  rw [ha] at ha'; cases ha'
  refine ⟨h8, hpos, hlt, fun b' blk' a' hne hb' hadd hov => ?_, taTot ta, hI.placement, by simp [taTot, ha]⟩
  have hta' := hI.revealed b' blk' a' hb' hadd
  have hd := (hI.aliveIff b blk hb).1 hal
  exact hI.disjoint b b' blk blk' a a' (Ne.symm hne) hb hb' ha hta' (by
    refine ⟨hov, ?_⟩; simp only [Mem.lifetimesOverlap, hd])

/-- A revealed address is the target address. -/
theorem ptrAddr_eq (hI : MemInv ta m f) {p : Ptr} {t x : Nat} (hp : PtrTgt ta m p t)
    (hx : m.ptrAddr p = some x) : x = t := by
  cases p with
  | blk b off =>
    obtain ⟨blk, a, hb, hta, -, rfl⟩ := hp
    simp only [Mem.ptrAddr, hb] at hx
    split at hx
    · cases hadd : blk.addr with
      | none => rw [hadd] at hx; cases hx
      | some a' =>
        rw [hadd] at hx; simp at hx
        have := hI.revealed b blk a' hb hadd
        rw [hta] at this; cases this; omega
    · cases hx
  | addr => simp [Mem.ptrAddr] at hx; rw [hp, hx]
  | amb b₁ b₂ _ =>
    obtain ⟨-, blk₂, -, -, hb₂, -, hta, -⟩ := hp
    simp only [Mem.ptrAddr, hb₂] at hx
    split at hx
    · have := hI.revealed b₂ blk₂ x hb₂ hx
      rw [hta] at this; cases this; rfl
    · cases hx

end MemInv

end VerifiedCC.Bridge
