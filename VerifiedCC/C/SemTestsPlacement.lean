/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCCSpec.C.Mem

/-!
# Tests: only bounded placements count while any exists (issue #309)

An unrevealed block may be placed above `Mem.addrBound`, but while the
blocks of a memory fit below it together, only the bounded placements
count (`Mem.Placement`), so these memories behave as before #309:

* `two_holes_reveal`: a reveal of `x` does not take the hole `y` needs
  (`ValidAddr`);
* `cmp_high_false`, `cmp_high_then_reveal`: `&x == (char *)(2 ^ 47 + 1)`
  is false, and `(long)&x` is defined afterwards (`PlaceWith`);
* `env_alloc_hole_invalid`: an environment allocation cannot take the
  hole an unrevealed local needs (`ValidAddr`);
* `forced_aligned`: an access the bounded placements align is aligned
  (`Aligned`).

The module imports the memory model only, so that a mutant of these
definitions reaches the tests (docs/design/MUTATIONS.md).
-/

namespace VerifiedCC.C.SemTestsPlacement

open VerifiedCC.C.Mem

/-! ### The conservative extension (`Mem.Placement`)

While a memory's blocks still fit below the bound together, only the
bounded placements count, so every observation means what it meant
before issue #309. Each test below fails if the implication in
`Mem.Placement` is dropped at the site it names (mutants
`rf-placement-*`, docs/design/MUTATIONS.md). -/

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

/-- **Two holes** (issue #309): however `x` is revealed (`(long)&x`), it
is revealed at 4, and `y` can still be revealed afterwards (`(long)&y`
stays defined). Without the conservative extension (`ValidAddr` asking a
consistent placement only) `x` could be revealed at `2 ^ 32`, leaving `y`
only above the bound. -/
theorem two_holes_reveal (m' : Mem) (a : Nat) (h : mTwo.Reveal 2 m' a) : ∃ m'' a', m'.Reveal 3 m'' a' := by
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
    refine ⟨_, 2 ^ 32, .fresh (blk := ublk 8 8) rfl rfl rfl ⟨by decide, by decide, by decide, fun b' blk' a' hne hb' ha' _ => ?_,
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

/-- **`&x == (char *)(2 ^ 47 + 1)` is false** (issue #309): no placement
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

/-- **And `(long)&x` is then defined**: after the comparison is recorded,
`x` can still be revealed, at 1. -/
theorem cmp_high_then_reveal : ∃ m', (mCmp.observe (.blk 0 0) high false).Reveal 0 m' 1 := by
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

/-! #### An over-aligned access that the bound forces -/

/-- Revealed blocks fill `[1, 8)` and `[16, 2 ^ 47)`; `x` (block 2, eight
bytes aligned to 4) fits only at 8. -/
def mAl : Mem := memOf [rblk 1 7, rblk 16 (2 ^ 47 - 16), ublk 8 4]

def plAl (b : BlockId) : Nat := if b = 0 then 1 else if b = 1 then 16 else 8

theorem mAl_consistent : Mem.Consistent mAl plAl := by unfold mAl plAl; mem_cases
theorem mAl_bounded : Mem.Bounded mAl plAl := by unfold mAl plAl; mem_cases

/-- **An eight-byte-aligned access to `x` is defined**, as before issue
#309: every placement that counts puts `x` at 8. -/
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

end VerifiedCC.C.SemTestsPlacement
