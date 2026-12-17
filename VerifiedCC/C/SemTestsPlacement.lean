/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Env
import VerifiedCCSpec.C.Args

/-!
# Tests: only bounded placements count while any exists (issue #309)

An unrevealed block may be placed above `Mem.addrBound`, but while the
blocks of a memory fit below it together, only the bounded placements
count (`Mem.Placement`), so these memories behave as before #309:

* `two_holes_reveal`: a reveal of `x` does not take the hole `y` needs:
  it is at 4, and `y` can still be revealed (`ValidAddr`);
* `cmp_high_false`, `cmp_high_made`, `cmp_high_then_reveal`:
  `&x == (char *)((1UL << 47) + 1UL)` is false, and `(long)&x` is defined
  afterwards (`PlaceWith`);
* `env_alloc_hole_invalid`: an environment allocation cannot take the
  hole an unrevealed local needs (`ValidAddr`);
* `env_alloc_keeps_bound`, `argv_keeps_bound`: nor can one at an address
  outside every revealed block, nor `argv` (`Mem.KeepsBound`, in
  `EnvOps.alloc` and `ArgsMem`); where no bounded placement is left,
  `KeepsBound` asks nothing (`env_alloc_unbounded_ok`);
* `unbounded_reveal`, `unbounded_cmp_true`, `unbounded_misaligned`: in a
  memory with no bounded placement, any consistent placement counts;
* `forced_aligned`: an access the bounded placements align is aligned
  (`Aligned`);
* `fits_exact`: a block fits at the least nonzero multiple of its
  alignment, one past its end at the bound included (`Block.Fits`).

The module imports the memory model, the environment's operations and
the arguments only, so that a mutant of these definitions reaches the
tests (docs/design/MUTATIONS.md).
-/

namespace VerifiedCC.C.SemTestsPlacement

open VerifiedCC.C.Mem

/-! ### The conservative extension (`Mem.Placement`)

While a memory's blocks still fit below the bound together, only the
bounded placements count, so every observation means what it meant
before issue #309. Each test below fails if the implication in
`Mem.Placement` is dropped at the site it names (mutants
`rf-validaddr-placement`, `rf-validaddr-placement-env`,
`rf-placewith-placement` and `rf-aligned-placement`), or `KeepsBound` at
an environment allocation or `argv` (`rf-envalloc-keepsbound`,
`rf-envalloc-bounded`, `rf-argsmem-keepsbound`; docs/design/MUTATIONS.md). -/

/-- A revealed block at `a`, of `size` bytes. -/
def rblk (a size : Nat) : Block :=
  { size, align := 1, contents := fun _ => .undef, alive := true, addr := some a, exposed := true,
    born := 0, died := none, volatile := [] }

/-- A live unrevealed block. -/
def ublk (size align : Nat) : Block :=
  { size, align, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 0, died := none, volatile := [] }

def memOf (bs : List Block) : Mem :=
  { blocks := fun b => bs[b]?, next := bs.length, clock := 1, vaSlots := fun _ _ => none,
    vaLive := fun _ _ => false }

/-- Consistency and boundedness of a memory of `memOf` by cases on its
blocks. -/
macro "mem_cases" : tactic => `(tactic|
  first
  | (refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [memOf] at hc⟩
     · rcases b with _ | _ | _ | _ | b <;> simp [memOf] at hb <;> subst hb <;>
         simp [rblk, ublk, Block.Fits, Mem.addrBound]
     · rcases b with _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | b' <;>
         simp [memOf] at hb hb' hne <;> subst hb hb' <;> simp [rblk, ublk, Mem.addrBound])
  | (intro b blk hb
     rcases b with _ | _ | _ | _ | b <;> simp [memOf] at hb <;> subst hb <;> simp [rblk, ublk, Mem.addrBound]))

/-! #### Two holes: a reveal cannot take the hole another block needs -/

/-- Revealed blocks fill `[9, 2 ^ 32)` and `[2 ^ 32 + 8, 2 ^ 47)`. `x`
(block 2, four bytes aligned to 4) fits at 4, and `y` (block 3, eight
bytes aligned to 8) only at `2 ^ 32`. -/
def mTwo : Mem :=
  memOf [rblk 9 (2 ^ 32 - 9), rblk (2 ^ 32 + 8) (2 ^ 47 - (2 ^ 32 + 8)), ublk 4 4, ublk 8 8]

def plTwo (b : BlockId) : Nat := if b = 0 then 9 else if b = 1 then 2 ^ 32 + 8 else if b = 2 then 4 else 2 ^ 32

theorem mTwo_consistent : Mem.Consistent mTwo plTwo := by unfold mTwo plTwo; mem_cases
theorem mTwo_bounded : Mem.Bounded mTwo plTwo := by unfold mTwo plTwo; mem_cases

/-- **Two holes** (issue #309): `x` can be revealed (`(long)&x`), and
however it is, it is revealed at 4, and `y` can still be revealed
afterwards (`(long)&y` stays defined). Without the conservative extension
(`ValidAddr` asking a consistent placement only) `x` could be revealed at
`2 ^ 32`, leaving `y` only above the bound. -/
theorem two_holes_reveal : (∃ m', mTwo.Reveal 2 m' 4) ∧
    ∀ m' a, mTwo.Reveal 2 m' a → a = 4 ∧ ∃ m'' a', m'.Reveal 3 m'' a' := by
  refine ⟨⟨_, .fresh (blk := ublk 4 4) rfl rfl rfl ⟨by decide, by decide, by decide,
    fun b' blk' a' hne hb' ha' _ => ?_, plTwo, Mem.placement_of_bounded mTwo_consistent mTwo_bounded, rfl⟩⟩,
    fun m' a h => ?_⟩
  · rcases b' with _ | _ | _ | _ | b' <;> simp [mTwo, memOf] at hb' hne <;> subst hb' <;>
      simp [rblk, ublk] at ha' <;> subst ha' <;> simp [rblk, ublk]
  cases h with
  | known hb _ ha => cases hb; cases ha
  | @fresh blk _ hb _ _ hv =>
    cases hb
    obtain ⟨hal, h0, h1, hd, pl, hP, hpl⟩ := hv
    have hbd := hP.2 ⟨plTwo, mTwo_consistent, mTwo_bounded⟩
    have p0 := (hP.1.1 0 _ rfl).2.2.2 9 rfl
    have p1 := (hP.1.1 1 _ rfl).2.2.2 (2 ^ 32 + 8) rfl
    have a3 := (hP.1.1 3 _ rfl).1
    have q3 := (hP.1.1 3 _ rfl).2.1
    have d32 := hP.1.2.1 3 2 _ _ (by decide) rfl rfl trivial trivial
    have d30 := hP.1.2.1 3 0 _ _ (by decide) rfl rfl trivial trivial
    have d31 := hP.1.2.1 3 1 _ _ (by decide) rfl rfl trivial trivial
    have b3 := hbd 3 _ rfl
    have e0 := hd 0 _ 9 (by decide) rfl rfl trivial
    have e1 := hd 1 _ (2 ^ 32 + 8) (by decide) rfl rfl trivial
    simp only [ublk, rblk, Mem.addrBound] at hal h1 e0 e1 a3 q3 d32 d30 d31 b3 p0 p1
    have ha : a = 4 := by subst hpl; omega
    subst ha
    refine ⟨rfl, _, 2 ^ 32, .fresh (blk := ublk 8 8) rfl rfl rfl ⟨by decide, by decide, by decide, fun b' blk' a' hne hb' ha' _ => ?_,
      plTwo, ⟨⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by simp [Mem.update, mTwo, memOf] at hc⟩,
        fun _ => ?_⟩, rfl⟩⟩
    · rcases b' with _ | _ | _ | _ | b' <;> simp [Mem.update, mTwo, memOf] at hb' hne <;> subst hb' <;>
        simp [rblk, ublk] at ha' <;> subst ha' <;> simp [rblk, ublk]
    · rcases b with _ | _ | _ | _ | b <;> simp [Mem.update, mTwo, memOf] at hb <;> subst hb <;>
        simp [plTwo, rblk, ublk, Block.Fits, Mem.addrBound]
    · rcases b with _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | b' <;>
        simp [Mem.update, mTwo, memOf] at hb hb' hne <;> subst hb hb' <;> simp [plTwo, rblk, ublk, Mem.addrBound]
    · intro b blk hb
      rcases b with _ | _ | _ | _ | b <;> simp [Mem.update, mTwo, memOf] at hb <;> subst hb <;>
        simp [plTwo, rblk, ublk, Mem.addrBound]

/-! #### A comparison with an address above the bound -/

/-- An unrevealed `char x` (block 0). -/
def mCmp : Mem := memOf [ublk 1 1]

/-- The address `2 ^ 47 + 1`, above the bound. -/
def high : Ptr := .addr (BitVec.ofNat 64 (2 ^ 47 + 1))

theorem mCmp_consistent : Mem.Consistent mCmp (fun _ => 1) := by unfold mCmp; mem_cases
theorem mCmp_bounded : Mem.Bounded mCmp (fun _ => 1) := by unfold mCmp; mem_cases

/-- **`&x == (char *)((1UL << 47) + 1UL)` is false** (issue #309): no placement
that counts puts `x` above the bound while one below it exists. -/
theorem cmp_high_false (r : Bool) (h : mCmp.PtrEq (.blk 0 0) high r) : r = false := by
  cases h with
  | known _ _ _ h1 _ => simp [Mem.ptrAddr, mCmp, memOf, ublk] at h1
  | unknownNe => rfl
  | unknownMay _ _ _ _ hma _ =>
    obtain ⟨pl, hP, hd⟩ := hma
    have hb := hP.2 ⟨_, mCmp_consistent, mCmp_bounded⟩ 0 (ublk 1 1) rfl
    simp [Mem.locOf, high, ublk] at hd hb
    simp only [Mem.addrBound] at hb
    omega

/-- **The comparison is made, and is false** (`PtrEq.unknownNe`): no
placement that counts makes `x` alias the address. -/
theorem cmp_high_made : mCmp.PtrEq (.blk 0 0) high false :=
  .unknownNe ⟨_, rfl, rfl⟩ trivial (fun _ _ _ h => by cases h.2) (.inl (by simp [Mem.ptrAddr, mCmp, memOf, ublk]))
    fun ⟨pl, hP, hd⟩ => by
      have hb := hP.2 ⟨_, mCmp_consistent, mCmp_bounded⟩ 0 (ublk 1 1) rfl
      simp [Mem.locOf, high, ublk] at hd hb
      simp only [Mem.addrBound] at hb
      omega

/-- **And `(long)&x` is then defined**: the comparison is made
(`cmp_high_made`), its result `false` is recorded (`observe`), and `x`
can still be revealed, at 1. -/
theorem cmp_high_then_reveal : mCmp.PtrEq (.blk 0 0) high false ∧
    ∃ m', (mCmp.observe (.blk 0 0) high false).Reveal 0 m' 1 := by
  refine ⟨cmp_high_made, ?_⟩
  have hc : Mem.Consistent (mCmp.observe (.blk 0 0) high false) (fun _ => 1) := by
    refine ⟨mCmp_consistent.1, mCmp_consistent.2.1, fun c hc => ?_⟩
    simp only [Mem.observe, List.mem_cons] at hc
    rcases hc with rfl | hc
    · simp [Mem.locOf, high]
    · simp [mCmp, memOf] at hc
  exact ⟨_, .fresh (blk := ublk 1 1) rfl rfl rfl ⟨by decide, by decide, by decide,
    fun b' blk' a' hne hb' _ _ => by rcases b' with _ | b' <;> simp [Mem.observe, mCmp, memOf] at hb' hne,
    _, Mem.placement_of_bounded hc mCmp_bounded, rfl⟩⟩

/-! #### An environment allocation into the hole a local needs -/

/-- Revealed blocks fill `[1, 8)` and `[24, 2 ^ 47)`; `x` (block 2, eight
bytes aligned to 8) needs 8 or 16. -/
def mEnv : Mem := memOf [rblk 1 7, rblk 24 (2 ^ 47 - 24), ublk 8 8]

/-- The memory with an environment block of 8 bytes (block 3). -/
def mEnvA : Mem := (mEnv.alloc 8 1 [] (.object true) .envHeap).1

/-- The environment block. -/
def envBlk : Block :=
  { size := 8, align := 1, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 1, died := none, kind := .object true, owner := .envHeap, volatile := [] }

theorem mEnvA_blocks : mEnvA.blocks = (memOf [rblk 1 7, rblk 24 (2 ^ 47 - 24), ublk 8 8, envBlk]).blocks := by
  funext b; rcases b with _ | _ | _ | _ | b <;> simp [mEnvA, mEnv, memOf, Mem.alloc, Mem.update, envBlk]

/-- **An environment allocation cannot take the hole a local needs**
(issue #309): at 12, the new block leaves `x` no room below the bound,
while other addresses do, so 12 is not a valid address for it
(`EnvOps.alloc` asks `ValidAddr`; the allocation is `EnvBadOps.allocBad`,
an environment violation, as before). -/
theorem env_alloc_hole_invalid (blk : Block) : ¬ mEnvA.ValidAddr mEnv.next blk 12 := by
  rintro ⟨-, -, -, -, pl, hP, hpl⟩
  have hb := mEnvA_blocks
  let pl0 : BlockId → Nat := fun b => if b = 0 then 1 else if b = 1 then 24 else if b = 2 then 16 else 8
  have hc0 : Mem.Consistent mEnvA pl0 := by
    refine ⟨fun b blk hb' => ?_, fun b b' blk blk' hne hb' hb'' _ _ => ?_, fun c hc => by
      simp [mEnvA, mEnv, memOf, Mem.alloc, Mem.update] at hc⟩
    · rw [hb] at hb'
      rcases b with _ | _ | _ | _ | b <;> simp [memOf] at hb' <;> subst hb' <;>
        simp [pl0, rblk, ublk, envBlk, Block.Fits, Mem.addrBound]
    · rw [hb] at hb' hb''
      rcases b with _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | b' <;>
        simp [memOf] at hb' hb'' hne <;> subst hb' hb'' <;> simp [pl0, rblk, ublk, envBlk, Mem.addrBound]
  have hb0 : Mem.Bounded mEnvA pl0 := by
    intro b blk hb'
    rw [hb] at hb'
    rcases b with _ | _ | _ | _ | b <;> simp [memOf] at hb' <;> subst hb' <;> simp [pl0, rblk, ublk, envBlk, Mem.addrBound]
  have hbd := hP.2 ⟨pl0, hc0, hb0⟩
  have h2 : mEnvA.blocks 2 = some (ublk 8 8) := by rw [hb]; rfl
  have h0 : mEnvA.blocks 0 = some (rblk 1 7) := by rw [hb]; rfl
  have h1 : mEnvA.blocks 1 = some (rblk 24 (2 ^ 47 - 24)) := by rw [hb]; rfl
  have h3 : mEnvA.blocks 3 = some envBlk := by rw [hb]; rfl
  have hn : mEnv.next = 3 := rfl
  rw [hn] at hpl
  have a2 := (hP.1.1 2 _ h2).1
  have p0 := (hP.1.1 0 _ h0).2.2.2 1 rfl
  have p1 := (hP.1.1 1 _ h1).2.2.2 24 rfl
  have d0 := hP.1.2.1 2 0 _ _ (by decide) h2 h0 trivial trivial
  have d1 := hP.1.2.1 2 1 _ _ (by decide) h2 h1 trivial trivial
  have d3 := hP.1.2.1 2 3 _ _ (by decide) h2 h3 (by simp [Mem.lifetimesOverlap, envBlk, ublk]) trivial
  have bd := hbd 2 _ h2
  simp only [ublk, rblk, envBlk, Mem.addrBound] at a2 d0 d1 d3 bd
  omega

/-! #### Allocations that are not the units' own keep the bound (`Mem.KeepsBound`)

An environment allocation and the placement of `argv` ask that a memory
with a bounded placement keep one (`EnvOps.alloc`, `EnvBadOps.allocBad`,
`ArgsMem`): they cannot take the only bounded room an unrevealed object
of the units needs. -/

/-- **One hole**: revealed blocks at `[1, 8)` and `[16, 2 ^ 47)` leave one
eight-byte hole, so two live eight-byte blocks have no bounded consistent
placement. -/
theorem one_hole {m : Mem} {i j : BlockId} {bi bj : Block} (h0 : m.blocks 0 = some (rblk 1 7))
    (h1 : m.blocks 1 = some (rblk 16 (2 ^ 47 - 16))) (hi : m.blocks i = some bi) (hj : m.blocks j = some bj)
    (hij : i ≠ j) (hi0 : i ≠ 0) (hi1 : i ≠ 1) (hj0 : j ≠ 0) (hj1 : j ≠ 1)
    (si : bi.size = 8) (sj : bj.size = 8) (di : bi.died = none) (dj : bj.died = none) :
    ¬ ∃ pl, Mem.Consistent m pl ∧ Mem.Bounded m pl := by
  rintro ⟨pl, hc, hb⟩
  have p0 := (hc.1 0 _ h0).2.2.2 1 rfl
  have p1 := (hc.1 1 _ h1).2.2.2 16 rfl
  have di0 := hc.2.1 i 0 _ _ hi0 hi h0 trivial (by simp [Mem.lifetimesOverlap, di])
  have di1 := hc.2.1 i 1 _ _ hi1 hi h1 trivial (by simp [Mem.lifetimesOverlap, di])
  have dj0 := hc.2.1 j 0 _ _ hj0 hj h0 trivial (by simp [Mem.lifetimesOverlap, dj])
  have dj1 := hc.2.1 j 1 _ _ hj1 hj h1 trivial (by simp [Mem.lifetimesOverlap, dj])
  have dij := hc.2.1 i j _ _ hij hi hj (by simp [Mem.lifetimesOverlap, dj]) (by simp [Mem.lifetimesOverlap, di])
  have bi' := hb i _ hi
  have bj' := hb j _ hj
  rw [si] at di0 di1 dij bi'
  rw [sj] at dj0 dj1 dij bj'
  simp only [rblk, Mem.addrBound] at di0 di1 dj0 dj1 bi' bj'
  omega

/-- The hole `[8, 16)` and a live eight-byte local `x` (block 2) that
needs it. -/
def mF : Mem := memOf [rblk 1 7, rblk 16 (2 ^ 47 - 16), ublk 8 8]

def plF (b : BlockId) : Nat := if b = 0 then 1 else if b = 1 then 16 else 8

theorem mF_consistent : Mem.Consistent mF plF := by unfold mF plF; mem_cases
theorem mF_bounded : Mem.Bounded mF plF := by unfold mF plF; mem_cases

/-- The environment's allocation of eight bytes at 8 in `mF` does not keep
the bound: it would leave `x` no room below it. -/
theorem mF_alloc_not_keeps (blk : Block)
    (hb : (mF.alloc 8 1 [] (.object true) .envHeap).1.blocks mF.next = some blk) :
    ¬ mF.KeepsBound ((mF.alloc 8 1 [] (.object true) .envHeap).1.update mF.next
      { blk with addr := some 8, exposed := true, shared := true }) := by
  intro hk
  have hn : mF.next = 3 := rfl
  rw [hn] at hb hk
  simp only [Mem.alloc, Mem.update, mF, memOf, ↓reduceIte] at hb
  cases hb
  exact one_hole (i := 2) (j := 3) (by rfl) (by rfl) (by rfl) (by rfl) (by decide) (by decide) (by decide)
    (by decide) (by decide) rfl rfl rfl rfl (hk ⟨plF, mF_consistent, mF_bounded⟩)

/-- **An environment allocation cannot push a local above the bound**
(`EnvOps.alloc`'s `KeepsBound`, issue #309): in `mF`, eight bytes at 8,
outside the image's area, would take the hole `x` needs, so `x` could
only go above the bound. It is not permitted, and it is the environment's
violation (`EnvBadOps.allocBad`), as before #309. -/
theorem env_alloc_keeps_bound :
    (¬ ∃ m', Mem.EnvOps (fun _ => False) mF [.alloc 8 8] m') ∧ Mem.EnvBadOps (fun _ => False) mF [.alloc 8 8] := by
  refine ⟨fun ⟨m', h⟩ => ?_, .allocBad (.inr (.inr fun blk hb hv => mF_alloc_not_keeps blk hb hv.2))⟩
  cases h with
  | alloc _ _ hb _ hk _ => exact mF_alloc_not_keeps _ hb hk

/-- `mF` with a second live eight-byte local (block 3): the two cannot
both have the hole, so the memory has no bounded placement. -/
def mU : Mem := memOf [rblk 1 7, rblk 16 (2 ^ 47 - 16), ublk 8 8, ublk 8 8]

/-- The environment's eight-byte block, as `Mem.alloc` makes it in `mU`. -/
def envB8 : Block :=
  { size := 8, align := 1, contents := fun _ => .undef, alive := true, addr := none, exposed := false,
    born := 1, died := none, kind := .object true, owner := .envHeap, volatile := [] }

/-- `argv` for no arguments, at `a`, as `Mem.allocArg` makes it in `mF`. -/
def argvB (a : Nat) : Block :=
  { size := 8, align := 8, contents := argvBytes [], alive := true, addr := some a, exposed := true,
    born := 1, died := none, volatile := [], shared := true, kind := .object true, owner := .env }

/-- **Where no bounded placement is left, an environment allocation may
take the units' hole** (`EnvOps.alloc`, issue #309): `mU` has none, so
`KeepsBound` asks nothing, and eight bytes at 8 are permitted, because
both locals may be placed above the bound. -/
theorem env_alloc_unbounded_ok : ∃ m', Mem.EnvOps (fun _ => False) mU [.alloc 8 8] m' := by
  have hn : mU.next = 4 := rfl
  let pl : BlockId → Nat := fun b =>
    if b = 0 then 1 else if b = 1 then 16 else if b = 2 then 2 ^ 47 else if b = 3 then 2 ^ 47 + 8 else 8
  have hbl : ∀ b, (mU.alloc 8 1 [] (.object true) .envHeap).1.blocks b =
      (memOf [rblk 1 7, rblk 16 (2 ^ 47 - 16), ublk 8 8, ublk 8 8, envB8]).blocks b := by
    intro b; rcases b with _ | _ | _ | _ | _ | b <;> simp [mU, memOf, Mem.alloc, Mem.update, envB8]
  have hc : Mem.Consistent (mU.alloc 8 1 [] (.object true) .envHeap).1 pl := by
    refine ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_, fun c hc => by
      simp [mU, memOf, Mem.alloc, Mem.update] at hc⟩
    · rw [hbl] at hb
      rcases b with _ | _ | _ | _ | _ | b <;> simp [memOf] at hb <;> subst hb <;>
        simp [pl, rblk, ublk, envB8, Block.Fits, Mem.addrBound]
    · rw [hbl] at hb hb'
      rcases b with _ | _ | _ | _ | _ | b <;> rcases b' with _ | _ | _ | _ | _ | b' <;>
        simp [memOf] at hb hb' hne <;> subst hb hb' <;> simp [pl, rblk, ublk, envB8, Mem.addrBound]
  have hno : ¬ ∃ pl, Mem.Consistent (mU.alloc 8 1 [] (.object true) .envHeap).1 pl ∧
      Mem.Bounded (mU.alloc 8 1 [] (.object true) .envHeap).1 pl := by
    exact one_hole (i := 2) (j := 3) (by rw [hbl]; rfl) (by rw [hbl]; rfl) (by rw [hbl]; rfl) (by rw [hbl]; rfl)
      (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl
  refine ⟨_, .alloc (blk := envB8) (by decide) (fun _ _ h => h) (by rw [hn, hbl]; rfl)
    ⟨Nat.mod_one _, by decide, by simp [envB8, Mem.addrBound], fun b' blk' a' hne hb' ha' _ => ?_,
      pl, ⟨hc, fun h => absurd h hno⟩, by simp [pl, hn]⟩
    (fun h => absurd h (one_hole (i := 2) (j := 3) rfl rfl rfl rfl (by decide) (by decide) (by decide)
      (by decide) (by decide) rfl rfl rfl rfl)) .nil⟩
  rw [hbl] at hb'
  rcases b' with _ | _ | _ | _ | _ | b' <;> simp [memOf] at hb' hne <;> subst hb' <;>
    simp [rblk, ublk, envB8] at ha' <;> subst ha' <;> simp [rblk, envB8]

/-- **`argv` cannot push a static above the bound** (`ArgsMem`'s
`KeepsBound`, issue #309): with no arguments, `argv` is eight bytes
aligned to 8, revealed below the bound, so it must take the hole the
private object `x` of `mF` needs, which would push `x` above the bound.
So there is no such memory, as before #309. -/
theorem argv_keeps_bound : ¬ ∃ m' b, ArgsMem mF [] m' b := by
  rintro ⟨m', b, ⟨hs, ⟨pl, hc⟩, hk⟩⟩
  cases hs
  rename_i a
  obtain ⟨pl', hc', hb'⟩ := hk ⟨plF, mF_consistent, mF_bounded⟩
  have h3 : (mF.allocArg 8 8 (argvBytes []) a).1.blocks 3 = some (argvB a) := by
    simp [Mem.allocArg, Mem.update, mF, memOf, argvB]
  exact one_hole (i := 2) (j := 3) (bi := ublk 8 8) (by simp [Mem.allocArg, Mem.update, mF, memOf])
    (by simp [Mem.allocArg, Mem.update, mF, memOf]) (by simp [Mem.allocArg, Mem.update, mF, memOf]) h3
    (by decide) (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl ⟨pl', hc', hb'⟩

/-! #### Beyond a bounded memory, every consistent placement counts

In `mU`, which has no bounded placement, `Placement` is `Consistent`: a
reveal, a comparison and an alignment check range over placements above
the bound too. -/

def plU (b : BlockId) : Nat := if b = 0 then 1 else if b = 1 then 16 else if b = 2 then 8 else 2 ^ 47 + 8

theorem mU_consistent : Mem.Consistent mU plU := by unfold mU plU; mem_cases

theorem mU_unbounded : ¬ ∃ pl, Mem.Consistent mU pl ∧ Mem.Bounded mU pl := by
  exact one_hole (i := 2) (j := 3) rfl rfl rfl rfl (by decide) (by decide) (by decide) (by decide) (by decide)
    rfl rfl rfl rfl

/-- **A reveal in a memory with no bounded placement** (`ValidAddr`, issue
#309): `x` is revealed at 8, the other local going above the bound. -/
theorem unbounded_reveal : ∃ m', mU.Reveal 2 m' 8 :=
  ⟨_, .fresh (blk := ublk 8 8) rfl rfl rfl ⟨by decide, by decide, by decide, fun b' blk' a' hne hb' ha' _ => by
    rcases b' with _ | _ | _ | _ | b' <;> simp [mU, memOf] at hb' hne <;> subst hb' <;>
      simp [rblk, ublk] at ha' <;> subst ha' <;> simp [rblk, ublk],
    plU, ⟨mU_consistent, fun h => absurd h mU_unbounded⟩, rfl⟩⟩

/-- **A comparison true only above the bound** (`PlaceWith`, issue #309):
the second local (block 3) may be at `2 ^ 47 + 8`, so `(char *)&y ==
(char *)((1UL << 47) + 8UL)` may be true. -/
theorem unbounded_cmp_true : mU.PtrEq (.blk 3 0) (.addr (BitVec.ofNat 64 (2 ^ 47 + 8))) true :=
  .unknownMay ⟨_, rfl, rfl⟩ trivial (fun _ _ _ h => by cases h.2) (.inl (by simp [Mem.ptrAddr, mU, memOf, ublk]))
    ⟨plU, ⟨mU_consistent, fun h => absurd h mU_unbounded⟩, by simp [Mem.locOf, plU]⟩
    ⟨plU, ⟨mU_consistent, fun h => absurd h mU_unbounded⟩, by simp [Mem.locOf, plU]⟩

/-- `mU` with `x` aligned to 4 only. -/
def mU4 : Mem := memOf [rblk 1 7, rblk 16 (2 ^ 47 - 16), ublk 8 4, ublk 8 8]

def plU4 (b : BlockId) : Nat := if b = 0 then 1 else if b = 1 then 16 else if b = 2 then 2 ^ 47 + 4 else 2 ^ 47 + 16

theorem mU4_consistent : Mem.Consistent mU4 plU4 := by unfold mU4 plU4; mem_cases

/-- **An alignment check refuted above the bound** (`Aligned`, issue #309):
with no bounded placement, `x` may be at `2 ^ 47 + 4`, so an
eight-byte-aligned access to it is not aligned in every placement that
counts. -/
theorem unbounded_misaligned : ¬ mU4.Aligned (.blk 2 0) 8 := by
  intro h
  have := h plU4 ⟨mU4_consistent, fun hb => absurd hb (one_hole (i := 2) (j := 3) rfl rfl rfl rfl (by decide)
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl)⟩
  simp [Mem.locOf, plU4] at this

/-! #### An over-aligned access that the bound forces -/

/-- Revealed blocks fill `[1, 8)` and `[16, 2 ^ 47)`; `x` (block 2, eight
bytes aligned to 4) fits only at 8. -/
def mAl : Mem := memOf [rblk 1 7, rblk 16 (2 ^ 47 - 16), ublk 8 4]

def plAl (b : BlockId) : Nat := if b = 0 then 1 else if b = 1 then 16 else 8

theorem mAl_consistent : Mem.Consistent mAl plAl := by unfold mAl plAl; mem_cases
theorem mAl_bounded : Mem.Bounded mAl plAl := by unfold mAl plAl; mem_cases

/-- **An eight-byte access to `x` passes the alignment check**
(`Aligned`), as before issue #309: every placement that counts puts `x`
at 8. -/
theorem forced_aligned : mAl.Aligned (.blk 2 0) 8 := by
  intro pl hP
  have hbd := hP.2 ⟨plAl, mAl_consistent, mAl_bounded⟩
  have h0 : mAl.blocks 0 = some (rblk 1 7) := rfl
  have h1 : mAl.blocks 1 = some (rblk 16 (2 ^ 47 - 16)) := rfl
  have h2 : mAl.blocks 2 = some (ublk 8 4) := rfl
  have a2 := (hP.1.1 2 _ h2).1
  have p0 := (hP.1.1 0 _ h0).2.2.2 1 rfl
  have p1 := (hP.1.1 1 _ h1).2.2.2 16 rfl
  have d0 := hP.1.2.1 2 0 _ _ (by decide) h2 h0 trivial trivial
  have d1 := hP.1.2.1 2 1 _ _ (by decide) h2 h1 trivial trivial
  have bd := hbd 2 _ h2
  simp only [ublk, rblk, Mem.addrBound] at a2 d0 d1 bd
  simp only [Mem.locOf]
  omega

/-! ### The bound is exact (`Block.Fits`) -/

/-- **A block fits at the least nonzero multiple of its alignment**
(`Block.Fits`, issue #309): aligned to 16, `2 ^ 47 - 16` bytes fit, at
16, one past the end at the bound, and `2 ^ 47 - 15` do not (mutant
`rf-fits-align`; through `alloca`, `SemTestsVla.alloca_fits_exactly`). -/
theorem fits_exact : (ublk (2 ^ 47 - 16) 16).Fits ∧ ¬ (ublk (2 ^ 47 - 15) 16).Fits := by
  simp [Block.Fits, ublk, Mem.addrBound]

end VerifiedCC.C.SemTestsPlacement
