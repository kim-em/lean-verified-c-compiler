/-
Copyright (c) 2026 Lean FRO, LLC.
Released under the Apache License 2.0; see LICENSE and NOTICE.
-/
import VerifiedCC.Proof.CStep.Mem
import VerifiedCC.C.SemTestsMainArgv

/-!
# Tests: running out of address space (issue #309)

An unrevealed block may be placed at any address, above `Mem.addrBound`
too, provided it fits the address space on its own (`Block.Fits`); only a
revealed block must lie below the bound (`Mem.Consistent`,
docs/C-SEMANTICS.md, *Lazy addresses* and *Restrictions*, 1).

* allocation never runs out: `Proof.CStep.alloc_consistent` (any memory
  with a placement, and any block that fits alone); `deep_places`, a stack
  of `2 ^ 50` four-byte objects, `2 ^ 52` bytes, has a placement
  (`deep_recursion_places`), so the allocations of a recursion that deep
  are defined;
* `main`'s parameters are placed beside arguments that fill the space
  below the bound (`params_place_beyond`);
* a revealed address stays below the bound: `reveal_below_bound`, and so
  the value of `(long)&x` (`ptrToInt_below_bound`);
* what is left undefined (restriction 1 (b), issue #313): a reveal with no
  address left below the bound (`reveal_full_none`).
-/

namespace VerifiedCC.C.SemTestsDeep

open VerifiedCC.C.Mem

/-! ### Allocation at any depth -/

/-- `n` four-byte objects, aligned to 4, as the `int x;` of `n` frames of
a recursion. -/
def stack : Nat → Mem
  | 0 => Mem.empty
  | n + 1 => ((stack n).alloc 4 4 [] (.object true) .unit).1

theorem stack_next : ∀ n, (stack n).next = n
  | 0 => rfl
  | n + 1 => by simp [stack, Mem.alloc, stack_next n]

theorem stack_constraints : ∀ n, (stack n).constraints = []
  | 0 => rfl
  | n + 1 => by simp [stack, Mem.alloc, Mem.update, stack_constraints n]

theorem stack_bounded : ∀ n b, (stack n).next ≤ b → (stack n).blocks b = none
  | 0, _, _ => rfl
  | n + 1, b, h => by
    have h' : (stack n).next + 1 ≤ b := h
    have hne : b ≠ (stack n).next := Nat.ne_of_gt h'
    simp only [stack, Mem.alloc, Mem.update, hne, ↓reduceIte]
    exact stack_bounded n b (Nat.le_of_succ_le h')

/-- **Every depth has a placement**: each allocation of a block that fits
alone keeps one (`Proof.CStep.alloc_consistent`). -/
theorem deep_places : ∀ n, ∃ pl, Mem.Consistent (stack n) pl
  | 0 => by
    refine ⟨fun _ => 0, fun _ _ h => ?_, fun _ _ _ _ _ h => ?_, fun _ h => ?_⟩ <;> simp [stack, Mem.empty] at h
  | n + 1 => by
    obtain ⟨pl, hc⟩ := deep_places n
    obtain ⟨pl', hc', -⟩ := Proof.CStep.alloc_consistent (size := 4) (align := 4) (vr := []) (k := .object true) (o := .unit)
      hc (stack_bounded n) (by decide) (by decide)
      (fun c hc => by rw [stack_constraints n] at hc; cases hc)
    exact ⟨pl', hc'⟩

/-- **A recursion `2 ^ 50` deep** (the issue's second example): its
`2 ^ 50` live four-byte objects, `2 ^ 52` bytes, more than the `2 ^ 47`
below the bound, still have a placement, so no allocation on the way is
undefined (`AllocLocals`' premise holds at every depth). -/
theorem deep_recursion_places : (∃ pl, Mem.Consistent (stack (2 ^ 50)) pl) ∧
    Mem.addrBound < 4 * (stack (2 ^ 50)).next := by
  refine ⟨deep_places _, ?_⟩
  rw [stack_next]; decide

/-- **`main`'s parameters are placed even when the arguments fill the
address space** (issue #309): the argument string and `argv` take every
address below `Mem.addrBound` beside `main`'s block
(`SemTestsMainArgv.mFill`), yet `argc`'s block (any 4-byte object,
aligned to 4) still has a placement, above the bound. So the allocation
premise of `BindParams` holds there, and `CStep.bootParamsUB` does not
apply for want of room. -/
theorem params_place_beyond (s : List (BitVec 8)) (hs : s.length = 2 ^ 47 - 19)
    (vr : List (Nat × Nat)) (k : BlockKind) (o : Owner) :
    ∃ pl, Mem.Consistent ((SemTestsMainArgv.mFill s).alloc 4 4 vr k o).1 pl ∧
      Mem.addrBound ≤ pl (SemTestsMainArgv.mFill s).next := by
  open SemTestsMainArgv in
  have hb : ∀ b, (mFill s).next ≤ b → (mFill s).blocks b = none := fun b hb => by
    have h3 : 3 ≤ b := hb
    rcases b with _ | _ | _ | b
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h3 (by decide)
    · simp [mFill, Mem.allocArg, Mem.update, mF0]
  open SemTestsMainArgv in
  obtain ⟨pl, hc, hx, -⟩ := Proof.CStep.alloc_consistent (o := o) (vr := vr) (k := k) (size := 4) (align := 4)
    (mFill_consistent s hs) hb (by decide) (by decide)
    (fun c hc => by simp [mFill, Mem.allocArg, Mem.update, mF0] at hc)
  refine ⟨pl, hc, ?_⟩
  have h2 : ∃ blk, (SemTestsMainArgv.mFill s).blocks 2 = some blk ∧ blk.size = 16 := by
    simp [SemTestsMainArgv.mFill, Mem.allocArg, Mem.update, SemTestsMainArgv.mF0]
  obtain ⟨blk, h2, hsz⟩ := h2
  have hx' : pl 3 = 4 * (Proof.CStep.placedEnd (SemTestsMainArgv.mFill s) SemTestsMainArgv.plFill 3 + 1) := hx
  have := Proof.CStep.le_placedEnd (pl := SemTestsMainArgv.plFill) h2 (n := 3) (by decide)
  show Mem.addrBound ≤ pl 3
  rw [hx']
  simp [SemTestsMainArgv.plFill, hsz] at this
  simp only [Mem.addrBound]
  omega

/-! ### Revealed addresses keep the bound -/

/-- **A revealed address lies below the bound**, with the whole block:
the known address of a consistent memory (`Block.Fits`) and a fresh one
(`ValidAddr`) alike. -/
theorem reveal_below_bound {m m' : Mem} {pl : BlockId → Nat} {b : BlockId} {blk : Block} {a : Nat}
    (hc : Mem.Consistent m pl) (hb : m.blocks b = some blk) (h : m.Reveal b m' a) :
    a + blk.size ≤ Mem.addrBound := by
  cases h with
  | known hb' _ ha =>
    rw [hb] at hb'; cases hb'
    exact Proof.CStep.fit_of_consistent hc hb ha
  | fresh hb' _ _ hv =>
    rw [hb] at hb'; cases hb'
    exact hv.2.2.1

/-- **`(long)&x` is below the bound**: converting a pointer into a block
to an integer reveals the block's address (`Mem.PtrToInt`, `Expose`),
which lies below `Mem.addrBound` with the whole block, as before issue
#309; only unrevealed blocks may be placed above it. -/
theorem ptrToInt_below_bound {m m' : Mem} {pl : BlockId → Nat} {b : BlockId} {blk : Block} {off : Nat}
    {v : BitVec 64} (hc : Mem.Consistent m pl) (hb : m.blocks b = some blk) (h : m.PtrToInt (.blk b off) m' v) :
    ∃ a, v = BitVec.ofNat 64 (a + off) ∧ a + blk.size ≤ Mem.addrBound := by
  cases h with
  | blk hb' _ he =>
    rw [hb] at hb'; cases hb'
    cases he with
    | mk hr _ => exact ⟨_, rfl, reveal_below_bound hc hb hr⟩

/-! ### No address left: restriction 1 (b) -/

/-- A revealed block filling `[1, 2 ^ 47)`. -/
def fullBlk : Block :=
  { size := Mem.addrBound - 1, align := 1, contents := fun _ => .undef, alive := true, addr := some 1,
    exposed := true, born := 0, died := none, volatile := [] }

/-- A live one-byte object, not revealed. -/
def oneBlk : Block :=
  { size := 1, align := 1, contents := fun _ => .undef, alive := true, addr := none,
    exposed := false, born := 0, died := none, volatile := [] }

def mFullR : Mem :=
  { blocks := fun b => if b = 0 then some fullBlk else if b = 1 then some oneBlk else none, next := 2, clock := 1,
    vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- **A reveal with no address left is not a step** (restriction 1 (b),
issue #313): the memory has a placement, `oneBlk` above the bound, but
its address cannot be revealed, as every address below the bound but 0
is `fullBlk`'s. The step that needs it is undefined (`exprUB`,
`callUB`, `retOutShareUB`, `asmPlaceUB`). -/
theorem reveal_full_none : (∃ pl, Mem.Consistent mFullR pl) ∧ ¬ ∃ m' a, mFullR.Reveal 1 m' a := by
  refine ⟨⟨fun b => if b = 0 then 1 else Mem.addrBound, ⟨fun b blk hb => ?_, fun b b' blk blk' hne hb hb' _ _ => ?_,
    fun c hc => by simp [mFullR] at hc⟩⟩, ?_⟩
  · rcases b with _ | _ | b <;> simp [mFullR] at hb <;> subst hb <;>
      simp [fullBlk, oneBlk, Block.Fits, Mem.addrBound]
  · rcases b with _ | _ | b <;> rcases b' with _ | _ | b' <;> simp [mFullR] at hb hb' hne <;> subst hb hb' <;>
      simp [fullBlk, oneBlk, Mem.addrBound]
  · rintro ⟨m', a, h⟩
    cases h with
    | known hb _ ha => simp [mFullR] at hb; subst hb; cases ha
    | fresh hb _ _ hv =>
      simp [mFullR] at hb; subst hb
      obtain ⟨-, h0, h1, hd, -⟩ := hv
      have := hd 0 fullBlk 1 (by decide) rfl rfl trivial
      simp [fullBlk, oneBlk, Mem.addrBound] at h1 this
      omega

/-- A live `volatile int` (block 1), not revealed, beside `fullBlk`. -/
def mFullV : Mem :=
  { blocks := fun b => if b = 0 then some fullBlk else if b = 1 then some { oneBlk with size := 4, align := 4 } else none,
    next := 2, clock := 1, vaSlots := fun _ _ => none, vaLive := fun _ _ => false }

/-- **The zero initialisation of a volatile object with no address left
is undefined** (`Step.initZeroVolUB`, restriction 1 (b)): its write
needs the object's address, and every address below the bound but 0 is
`fullBlk`'s. -/
theorem init_zero_vol_full_ub (E : EnvSpec) (log : List Event) (rest : List CFrontend.Ast.InitStep) (k : Cont) (a : Act)
    (stk : List Frame) :
    Step (SemTestsMainArgv.LAV) E log (.stmt .null (.initRest 1 SemTestsMainArgv.volIntTy (.zero #[] :: rest) k) a stk mFullV)
      none .wrong := by
  refine .initZeroVolUB rfl rfl (fun h => (h : False)) rfl rfl rfl (by decide) rfl
    (fun h => by cases h) ?_
  rintro ⟨m₁, base, h⟩
  cases h with
  | known hb _ ha => simp [mFullV, Mem.update] at hb; subst hb; cases ha
  | fresh hb _ _ hv =>
    simp [mFullV, Mem.update] at hb; subst hb
    obtain ⟨-, h0, h1, hd, -⟩ := hv
    have := hd 0 fullBlk 1 (by decide) (by simp [mFullV, Mem.update]) rfl trivial
    simp [fullBlk, Mem.setBytes, Mem.addrBound] at h1 this
    omega

end VerifiedCC.C.SemTestsDeep
